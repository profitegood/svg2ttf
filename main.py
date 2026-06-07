from __future__ import annotations

import json
import math
import re
import shutil
import subprocess
import sys
import tkinter as tk
from dataclasses import dataclass, asdict
from pathlib import Path
from tkinter import filedialog, font as tkfont, messagebox, simpledialog, ttk
from xml.etree import ElementTree as ET

from fontTools.fontBuilder import FontBuilder
from fontTools.pens.areaPen import AreaPen
from fontTools.pens.boundsPen import BoundsPen
from fontTools.pens.cu2quPen import Cu2QuPen
from fontTools.pens.recordingPen import RecordingPen
from fontTools.pens.reverseContourPen import ReverseContourPen
from fontTools.pens.transformPen import TransformPen
from fontTools.pens.ttGlyphPen import TTGlyphPen
from fontTools.svgLib.path import parse_path
from PIL import Image, ImageChops, ImageDraw, ImageFont, ImageTk

try:
    from tkinterdnd2 import DND_FILES, TkinterDnD
    HAS_DND = True
except ImportError:
    HAS_DND = False

if HAS_DND:
    try:
        class TestDnD(TkinterDnD.Tk):
            pass
        BaseClass = TkinterDnD.Tk
    except Exception:
        HAS_DND = False
        BaseClass = tk.Tk
else:
    BaseClass = tk.Tk


DEFAULT_CHARS = (
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    "abcdefghijklmnopqrstuvwxyz"
    "0123456789"
    "АБВГДЕЁЖЗИЙКЛМНОПРСТУФХЦЧШЩЪЫЬЭЮЯ"
    "абвгдеёжзийклмнопрстуфхцчшщъыьэюя"
    ".,:;!?+-*/=_()[]{}<>@#$%&"
    "\"'`~^\\|№§©®™°…•"
)

UPM = 1000
ASCENT = 850
DESCENT = -150

BG = "#1e1e1e"
TOPBAR = "#2c2c2c"
PANEL = "#252525"
PANEL_2 = "#2c2c2c"
INPUT = "#303030"
BORDER = "#3a3a3a"
TEXT = "#f5f5f5"
MUTED = "#b3b3b3"
ACCENT = "#0d99ff"
ACCENT_HOVER = "#2aa7ff"
BUTTON = "#303030"
BUTTON_HOVER = "#3a3a3a"
ERROR = "#ff6b6b"
PREVIEW_ICON = "#f5f5f5"


@dataclass
class GlyphItem:
    char: str
    svg_path: str = ""


def safe_glyph_name(char: str, used: set[str]) -> str:
    code = ord(char)
    base = f"uni{code:04X}" if code > 0xFF else f"glyph_{code:02X}"
    name = base
    index = 2
    while name in used:
        name = f"{base}_{index}"
        index += 1
    used.add(name)
    return name


def safe_file_stem(text: str, fallback: str = "file") -> str:
    cleaned = re.sub(r'[<>:"/\\|?*\x00-\x1F]', "_", text).strip().strip(".")
    return cleaned or fallback


def assigned_items(items: list[GlyphItem]) -> list[GlyphItem]:
    return [item for item in items if item.char and item.svg_path]


def parse_float_list(value: str) -> list[float]:
    return [float(x) for x in re.findall(r"[-+]?(?:\d*\.\d+|\d+)(?:[eE][-+]?\d+)?", value or "")]


def local_name(tag: str) -> str:
    return tag.rsplit("}", 1)[-1].lower()


def parse_transform(value: str) -> tuple[float, float, float, float, float, float]:
    matrix = (1.0, 0.0, 0.0, 1.0, 0.0, 0.0)
    if not value:
        return matrix

    def multiply(left, right):
        a1, b1, c1, d1, e1, f1 = left
        a2, b2, c2, d2, e2, f2 = right
        return (
            a1 * a2 + c1 * b2,
            b1 * a2 + d1 * b2,
            a1 * c2 + c1 * d2,
            b1 * c2 + d1 * d2,
            a1 * e2 + c1 * f2 + e1,
            b1 * e2 + d1 * f2 + f1,
        )

    for command, args in re.findall(r"([a-zA-Z]+)\(([^)]*)\)", value):
        nums = parse_float_list(args)
        command = command.lower()
        next_matrix = (1.0, 0.0, 0.0, 1.0, 0.0, 0.0)
        if command == "matrix" and len(nums) >= 6:
            next_matrix = tuple(nums[:6])
        elif command == "translate":
            tx = nums[0] if nums else 0.0
            ty = nums[1] if len(nums) > 1 else 0.0
            next_matrix = (1.0, 0.0, 0.0, 1.0, tx, ty)
        elif command == "scale":
            sx = nums[0] if nums else 1.0
            sy = nums[1] if len(nums) > 1 else sx
            next_matrix = (sx, 0.0, 0.0, sy, 0.0, 0.0)
        elif command == "rotate" and nums:
            angle = math.radians(nums[0])
            cos_a = math.cos(angle)
            sin_a = math.sin(angle)
            rot = (cos_a, sin_a, -sin_a, cos_a, 0.0, 0.0)
            if len(nums) >= 3:
                cx, cy = nums[1], nums[2]
                next_matrix = multiply(
                    multiply((1.0, 0.0, 0.0, 1.0, cx, cy), rot),
                    (1.0, 0.0, 0.0, 1.0, -cx, -cy),
                )
            else:
                next_matrix = rot
        elif command == "skewx" and nums:
            next_matrix = (1.0, 0.0, math.tan(math.radians(nums[0])), 1.0, 0.0, 0.0)
        elif command == "skewy" and nums:
            next_matrix = (1.0, math.tan(math.radians(nums[0])), 0.0, 1.0, 0.0, 0.0)
        matrix = multiply(matrix, next_matrix)
    return matrix


def path_from_shape(element: ET.Element) -> str:
    tag = local_name(element.tag)
    attr = element.attrib
    if tag == "path":
        return attr.get("d", "")
    if tag == "rect":
        x = float(attr.get("x", 0) or 0)
        y = float(attr.get("y", 0) or 0)
        w = float(attr.get("width", 0) or 0)
        h = float(attr.get("height", 0) or 0)
        return f"M{x} {y}H{x + w}V{y + h}H{x}Z"
    if tag == "line":
        x1 = float(attr.get("x1", 0) or 0)
        y1 = float(attr.get("y1", 0) or 0)
        x2 = float(attr.get("x2", 0) or 0)
        y2 = float(attr.get("y2", 0) or 0)
        return f"M{x1} {y1}L{x2} {y2}"
    if tag in {"polygon", "polyline"}:
        pts = parse_float_list(attr.get("points", ""))
        pairs = list(zip(pts[::2], pts[1::2]))
        if not pairs:
            return ""
        commands = [f"M{pairs[0][0]} {pairs[0][1]}"]
        commands.extend(f"L{x} {y}" for x, y in pairs[1:])
        if tag == "polygon":
            commands.append("Z")
        return "".join(commands)
    if tag in {"circle", "ellipse"}:
        cx = float(attr.get("cx", 0) or 0)
        cy = float(attr.get("cy", 0) or 0)
        rx = float(attr.get("rx", attr.get("r", 0)) or 0)
        ry = float(attr.get("ry", attr.get("r", 0)) or 0)
        k = 0.5522847498307936
        return (
            f"M{cx + rx} {cy}"
            f"C{cx + rx} {cy + k * ry} {cx + k * rx} {cy + ry} {cx} {cy + ry}"
            f"C{cx - k * rx} {cy + ry} {cx - rx} {cy + k * ry} {cx - rx} {cy}"
            f"C{cx - rx} {cy - k * ry} {cx - k * rx} {cy - ry} {cx} {cy - ry}"
            f"C{cx + k * rx} {cy - ry} {cx + rx} {cy - k * ry} {cx + rx} {cy}Z"
        )
    return ""


def svg_viewbox(root: ET.Element) -> tuple[float, float, float, float]:
    view_box = root.attrib.get("viewBox")
    nums = parse_float_list(view_box or "")
    if len(nums) == 4 and nums[2] > 0 and nums[3] > 0:
        return nums[0], nums[1], nums[2], nums[3]
    width = parse_float_list(root.attrib.get("width", ""))
    height = parse_float_list(root.attrib.get("height", ""))
    return 0.0, 0.0, width[0] if width else 100.0, height[0] if height else 100.0


def read_svg(svg_file: str) -> tuple[tuple[float, float, float, float], list[tuple[str, tuple[float, ...]]]]:
    root = ET.parse(svg_file).getroot()
    view_box = svg_viewbox(root)
    paths: list[tuple[str, tuple[float, ...]]] = []

    def walk(element: ET.Element, inherited_transform):
        transform = parse_transform(element.attrib.get("transform", ""))
        current_transform = multiply_transform(inherited_transform, transform)
        d = path_from_shape(element)
        if d:
            paths.append((d, current_transform))
        for child in list(element):
            walk(child, current_transform)

    walk(root, (1.0, 0.0, 0.0, 1.0, 0.0, 0.0))
    return view_box, paths


def multiply_transform(left, right):
    a1, b1, c1, d1, e1, f1 = left
    a2, b2, c2, d2, e2, f2 = right
    return (
        a1 * a2 + c1 * b2,
        b1 * a2 + d1 * b2,
        a1 * c2 + c1 * d2,
        b1 * c2 + d1 * d2,
        a1 * e2 + c1 * f2 + e1,
        b1 * e2 + d1 * f2 + f1,
    )


def replay_commands(commands, pen) -> None:
    for command, points in commands:
        getattr(pen, command)(*points)


def split_contours(recording: RecordingPen) -> list[list[tuple[str, tuple]]]:
    contours = []
    current = []
    for command, points in recording.value:
        if command == "moveTo" and current:
            contours.append(current)
            current = []
        current.append((command, points))
        if command in {"closePath", "endPath"}:
            contours.append(current)
            current = []
    if current:
        contours.append(current)
    return contours


def contour_area(contour) -> float:
    area_pen = AreaPen()
    replay_commands(contour, area_pen)
    return area_pen.value


def flatten_contour(contour, steps: int = 24) -> list[tuple[float, float]]:
    points = []
    current = (0.0, 0.0)
    start = (0.0, 0.0)
    for command, args in contour:
        if command == "moveTo":
            current = args[0]
            start = current
            points.append(current)
        elif command == "lineTo":
            current = args[0]
            points.append(current)
        elif command == "curveTo":
            p1, p2, p3 = args
            for step in range(1, steps + 1):
                points.append(cubic_point(current, p1, p2, p3, step / steps))
            current = p3
        elif command == "qCurveTo":
            args_list = list(args)
            if len(args_list) == 2:
                control, end = args_list
                for step in range(1, steps + 1):
                    points.append(quadratic_point(current, control, end, step / steps))
                current = end
            elif args_list:
                points.extend(args_list)
                current = args_list[-1]
        elif command == "closePath":
            points.append(start)
            current = start
    return points


def point_in_polygon(point, polygon) -> bool:
    x, y = point
    inside = False
    if len(polygon) < 3:
        return False
    j = len(polygon) - 1
    for i in range(len(polygon)):
        xi, yi = polygon[i]
        xj, yj = polygon[j]
        crosses = (yi > y) != (yj > y)
        if crosses:
            at_x = (xj - xi) * (y - yi) / ((yj - yi) or 1e-12) + xi
            if x < at_x:
                inside = not inside
        j = i
    return inside


def reverse_contour(contour):
    recording = RecordingPen()
    reverse_pen = ReverseContourPen(recording)
    replay_commands(contour, reverse_pen)
    return recording.value


def correct_glyph_contours(contours):
    flattened = [flatten_contour(contour) for contour in contours]
    areas = [contour_area(contour) for contour in contours]
    corrected = []

    for index, contour in enumerate(contours):
        if not flattened[index] or abs(areas[index]) < 0.01:
            corrected.append(contour)
            continue

        probe = flattened[index][0]
        depth = 0
        for other_index, polygon in enumerate(flattened):
            if other_index == index or abs(areas[other_index]) <= abs(areas[index]):
                continue
            if point_in_polygon(probe, polygon):
                depth += 1

        target_positive = depth % 2 == 0
        has_positive_area = areas[index] > 0
        corrected.append(reverse_contour(contour) if has_positive_area != target_positive else contour)
    return corrected


def recording_bounds(recording: RecordingPen) -> tuple[float, float, float, float] | None:
    bounds_pen = BoundsPen(None)
    for command, points in recording.value:
        getattr(bounds_pen, command)(*points)
    return bounds_pen.bounds


def read_svg_recording(svg_file: str) -> RecordingPen:
    _view_box, paths = read_svg(svg_file)
    recording = RecordingPen()
    for d, transform in paths:
        parse_path(d, TransformPen(recording, transform))
    return recording


def replay_svg(svg_file: str, pen, glyph_mode: bool) -> int:
    recording = read_svg_recording(svg_file)
    bounds = recording_bounds(recording)
    if not bounds:
        return UPM

    min_x, min_y, max_x, max_y = bounds
    width = max_x - min_x
    height = max_y - min_y
    if width <= 0 or height <= 0:
        return UPM

    target_size = UPM * 0.82
    scale = min(target_size / width, target_size / height)
    advance_width = max(1, round(width * scale))
    x_offset = -min_x * scale
    y_offset = DESCENT + (UPM - height * scale) / 2 + max_y * scale
    base_transform = (scale, 0.0, 0.0, -scale, x_offset, y_offset) if glyph_mode else (1, 0, 0, 1, 0, 0)

    scaled_recording = RecordingPen()
    replay_commands(recording.value, TransformPen(scaled_recording, base_transform))

    contours = split_contours(scaled_recording)
    if glyph_mode:
        contours = correct_glyph_contours(contours)
    for contour in contours:
        replay_commands(contour, pen)
    return advance_width


def cubic_point(p0, p1, p2, p3, t: float) -> tuple[float, float]:
    return (
        (1 - t) ** 3 * p0[0] + 3 * (1 - t) ** 2 * t * p1[0] + 3 * (1 - t) * t**2 * p2[0] + t**3 * p3[0],
        (1 - t) ** 3 * p0[1] + 3 * (1 - t) ** 2 * t * p1[1] + 3 * (1 - t) * t**2 * p2[1] + t**3 * p3[1],
    )


def quadratic_point(p0, p1, p2, t: float) -> tuple[float, float]:
    return (
        (1 - t) ** 2 * p0[0] + 2 * (1 - t) * t * p1[0] + t**2 * p2[0],
        (1 - t) ** 2 * p0[1] + 2 * (1 - t) * t * p1[1] + t**2 * p2[1],
    )


def svg_to_image(svg_path: str, size: int = 512, icon_color: str = "#ffffff") -> Image.Image:
    recording = read_svg_recording(svg_path)
    bounds = recording_bounds(recording)
    if not bounds:
        return Image.new("RGBA", (size, size), (0, 0, 0, 0))

    min_x, min_y, max_x, max_y = bounds
    width = max_x - min_x
    height = max_y - min_y
    if width <= 0 or height <= 0:
        return Image.new("RGBA", (size, size), (0, 0, 0, 0))

    render_scale = 4
    image = Image.new("RGBA", (size * render_scale, size * render_scale), (0, 0, 0, 0))
    mask = Image.new("1", image.size, 0)
    padding = size * 0.14
    scale = min((size - padding * 2) / width, (size - padding * 2) / height)
    offset_x = size / 2 - width * scale / 2 - min_x * scale
    offset_y = size / 2 - height * scale / 2 - min_y * scale

    current = (0, 0)
    start = (0, 0)
    contour: list[tuple[float, float]] = []
    contours: list[list[tuple[float, float]]] = []

    def image_point(point):
        return (
            (point[0] * scale + offset_x) * render_scale,
            (point[1] * scale + offset_y) * render_scale,
        )

    def finish_contour():
        if len(contour) >= 3:
            contours.append(contour.copy())
        contour.clear()

    for command, points in recording.value:
        if command == "moveTo":
            finish_contour()
            current = points[0]
            start = current
            contour.append(image_point(current))
        elif command == "lineTo":
            current = points[0]
            contour.append(image_point(current))
        elif command == "curveTo":
            p1, p2, p3 = points
            for step in range(1, 33):
                contour.append(image_point(cubic_point(current, p1, p2, p3, step / 32)))
            current = p3
        elif command == "qCurveTo":
            points_list = list(points)
            if len(points_list) == 2:
                control, end = points_list
                for step in range(1, 25):
                    contour.append(image_point(quadratic_point(current, control, end, step / 24)))
                current = end
            elif points_list:
                for point in points_list:
                    contour.append(image_point(point))
                current = points_list[-1]
        elif command == "closePath":
            contour.append(image_point(start))
            current = start
            finish_contour()

    finish_contour()
    for poly in contours:
        contour_mask = Image.new("1", image.size, 0)
        ImageDraw.Draw(contour_mask).polygon(poly, fill=1)
        mask = ImageChops.logical_xor(mask, contour_mask)

    rgb = tuple(int(icon_color[index:index + 2], 16) for index in (1, 3, 5))
    fill = Image.new("RGBA", image.size, (*rgb, 255))
    fill.putalpha(mask.convert("L").point(lambda value: 255 if value else 0))
    return fill.resize((size, size), Image.Resampling.LANCZOS)


def build_font(items: list[GlyphItem], output_path: str, family_name: str = "IconBuilder") -> None:
    glyph_order = [".notdef"]
    glyphs = {}
    metrics = {}
    cmap = {}
    used_names = {".notdef"}

    empty_pen = TTGlyphPen(None)
    glyphs[".notdef"] = empty_pen.glyph()
    metrics[".notdef"] = (UPM, 0)

    for item in items:
        if not item.char or not item.svg_path:
            continue
        name = safe_glyph_name(item.char[0], used_names)
        glyph_order.append(name)
        pen = TTGlyphPen(None)
        quad_pen = Cu2QuPen(pen, max_err=1.0)
        advance_width = replay_svg(item.svg_path, quad_pen, glyph_mode=True)
        glyphs[name] = pen.glyph()
        metrics[name] = (advance_width, 0)
        cmap[ord(item.char[0])] = name

    if not cmap:
        raise ValueError("Не назначено ни одной SVG-иконки для символов.")

    fb = FontBuilder(UPM, isTTF=True)
    fb.setupGlyphOrder(glyph_order)
    fb.setupCharacterMap(cmap)
    fb.setupGlyf(glyphs)
    fb.setupHorizontalMetrics(metrics)
    fb.setupHorizontalHeader(ascent=ASCENT, descent=DESCENT)
    fb.setupNameTable({
        "familyName": family_name,
        "styleName": "Regular",
        "uniqueFontIdentifier": f"{family_name} Regular",
        "fullName": f"{family_name} Regular",
        "psName": re.sub(r"[^A-Za-z0-9-]", "", f"{family_name}-Regular") or "IconBuilder-Regular",
        "version": "Version 1.000",
    })
    fb.setupOS2(sTypoAscender=ASCENT, sTypoDescender=DESCENT, usWinAscent=ASCENT, usWinDescent=abs(DESCENT))
    fb.setupPost()
    fb.save(output_path)


def find_msdf_atlas_gen() -> str | None:
    found = shutil.which("msdf-atlas-gen")
    if found:
        return found
    local_names = ("msdf-atlas-gen.exe", "msdf-atlas-gen")
    for name in local_names:
        candidate = Path(__file__).resolve().parent / name
        if candidate.exists():
            return str(candidate)
    return None


def write_charset_file(items: list[GlyphItem], output_path: Path) -> None:
    chars = list(dict.fromkeys(item.char[0] for item in assigned_items(items)))
    spec = ",".join(f"0x{ord(char):X}" for char in chars)
    output_path.write_text(spec, encoding="ascii")


def load_label_font(size: int) -> ImageFont.ImageFont:
    for font_name in ("SF-Pro-Display-Regular.otf", "SF Pro Display Regular.otf", "arial.ttf", "seguiemj.ttf", "seguisym.ttf"):
        try:
            return ImageFont.truetype(font_name, size)
        except OSError:
            continue
    return ImageFont.load_default()


def char_image_filename(char: str) -> str:
    code = f"U+{ord(char):04X}"
    readable = safe_file_stem(char, "")
    if readable and readable not in {".", "..", "_"} and len(readable) <= 12:
        return f"{code}_{readable}.png"
    return f"{code}.png"


def create_char_instruction(items: list[GlyphItem], output_dir: str) -> int:
    target = Path(output_dir)
    target.mkdir(parents=True, exist_ok=True)
    label_font = load_label_font(52)
    small_font = load_label_font(22)
    entries = []

    for item in assigned_items(items):
        char = item.char[0]
        filename = char_image_filename(char)
        icon = svg_to_image(item.svg_path, size=420, icon_color="#111111")
        card = Image.new("RGBA", (512, 620), (255, 255, 255, 255))
        card.alpha_composite(icon, (46, 34))
        draw = ImageDraw.Draw(card)
        code = f"U+{ord(char):04X}"
        label = f"{char}"
        bbox = draw.textbbox((0, 0), label, font=label_font)
        draw.text(((512 - (bbox[2] - bbox[0])) / 2, 480), label, fill="#111111", font=label_font)
        code_bbox = draw.textbbox((0, 0), code, font=small_font)
        draw.text(((512 - (code_bbox[2] - code_bbox[0])) / 2, 552), code, fill="#666666", font=small_font)
        card.save(target / filename)
        entries.append({"char": char, "unicode": code, "image": filename, "svg": item.svg_path})

    if entries:
        create_all_symbols_sheet(entries, target)

    (target / "chars.json").write_text(json.dumps(entries, ensure_ascii=False, indent=2), encoding="utf-8")
    lines = [f"{entry['char']}\t{entry['unicode']}\t{entry['image']}" for entry in entries]
    (target / "chars.txt").write_text("\n".join(lines), encoding="utf-8")
    return len(entries)


def create_all_symbols_sheet(entries: list[dict], target: Path) -> None:
    cols = 6
    cell_w = 220
    cell_h = 250
    pad = 28
    rows = math.ceil(len(entries) / cols)
    sheet = Image.new("RGBA", (cols * cell_w + pad * 2, rows * cell_h + pad * 2), (18, 18, 18, 255))
    label_font = load_label_font(34)
    code_font = load_label_font(16)

    for index, entry in enumerate(entries):
        col = index % cols
        row = index // cols
        x = pad + col * cell_w
        y = pad + row * cell_h
        icon = Image.open(target / entry["image"]).convert("RGBA").crop((46, 34, 466, 454)).resize((128, 128), Image.Resampling.LANCZOS)
        card = Image.new("RGBA", (cell_w - 14, cell_h - 14), (38, 38, 38, 255))
        card.alpha_composite(icon, ((cell_w - 14 - 128) // 2, 24))
        draw = ImageDraw.Draw(card)
        char = entry["char"]
        unicode_text = entry["unicode"]
        char_box = draw.textbbox((0, 0), char, font=label_font)
        draw.text(((cell_w - 14 - (char_box[2] - char_box[0])) / 2, 164), char, fill="#ffffff", font=label_font)
        code_box = draw.textbbox((0, 0), unicode_text, font=code_font)
        draw.text(((cell_w - 14 - (code_box[2] - code_box[0])) / 2, 210), unicode_text, fill="#a8a8a8", font=code_font)
        sheet.alpha_composite(card, (x, y))

    sheet.save(target / "all_symbols.png")


def colorref(hex_color: str) -> int:
    hex_color = hex_color.lstrip("#")
    red = int(hex_color[0:2], 16)
    green = int(hex_color[2:4], 16)
    blue = int(hex_color[4:6], 16)
    return red | (green << 8) | (blue << 16)


# Вспомогательный метод для естественной сортировки названий файлов (например, 2.svg перед 10.svg)
def natural_sort_key(path: Path) -> list:
    return [int(text) if text.isdigit() else text.lower() for text in re.split(r"(\d+)", path.name)]


class FontBuilderApp(BaseClass):
    def __init__(self):
        super().__init__()
        self.title("Сборщик шрифтов из SVG")
        self.geometry("1100x720")
        self.minsize(900, 580)

        self.project_path: Path | None = None
        self.items = [GlyphItem(char=c) for c in DEFAULT_CHARS]
        self.family_name = tk.StringVar(value="MoyIconFont")
        self.selected_index: int | None = None
        self.preview_image = None

        self.configure(bg=BG)
        self.setup_style()
        self.create_widgets()

        # Регистрация Drag-and-Drop событий, если модуль подключен
        if HAS_DND:
            try:
                self.drop_target_register(DND_FILES)
                self.dnd_bind("<<Drop>>", self.on_file_drop)
                self.table.drop_target_register(DND_FILES)
                self.table.dnd_bind("<<Drop>>", self.on_file_drop)
            except Exception:
                pass

        self.refresh_table()
        self.after(10, self.enable_dark_title_bar)
        self.after(250, self.enable_dark_title_bar)

    def enable_dark_title_bar(self):
        if sys.platform != "win32":
            return
        try:
            import ctypes

            self.update_idletasks()
            hwnd = ctypes.windll.user32.GetParent(self.winfo_id())
            if not hwnd:
                hwnd = self.winfo_id()

            value = ctypes.c_int(1)
            for attribute in (20, 19):
                ctypes.windll.dwmapi.DwmSetWindowAttribute(
                    hwnd,
                    attribute,
                    ctypes.byref(value),
                    ctypes.sizeof(value),
                )

            for attribute, color in ((35, BG), (34, BG), (36, TEXT)):
                color_value = ctypes.c_uint(colorref(color))
                ctypes.windll.dwmapi.DwmSetWindowAttribute(
                    hwnd,
                    attribute,
                    ctypes.byref(color_value),
                    ctypes.sizeof(color_value),
                )
            ctypes.windll.user32.SetWindowPos(hwnd, 0, 0, 0, 0, 0, 0x0027)
        except Exception:
            pass

    def ui_font(self, size: int, weight: str = "normal") -> tuple[str, int, str]:
        families = set(tkfont.families(self))
        family = "SF Pro Display" if "SF Pro Display" in families else "Segoe UI"
        return family, size, weight

    def setup_style(self):
        style = ttk.Style(self)
        style.theme_use("clam")

        self.option_add("*Font", self.ui_font(10))
        self.option_add("*TCombobox*Listbox.background", PANEL_2)
        self.option_add("*TCombobox*Listbox.foreground", TEXT)

        style.configure(".", background=BG, foreground=TEXT, font=self.ui_font(10))
        style.configure("App.TFrame", background=BG)
        style.configure("Panel.TFrame", background=PANEL)
        style.configure("Toolbar.TFrame", background=TOPBAR)
        style.configure("Title.TLabel", background=TOPBAR, foreground=TEXT, font=self.ui_font(14))
        style.configure("Subtle.TLabel", background=TOPBAR, foreground=MUTED, font=self.ui_font(10))
        style.configure("PanelTitle.TLabel", background=PANEL, foreground=TEXT, font=self.ui_font(11))
        style.configure("PanelText.TLabel", background=PANEL, foreground=MUTED, font=self.ui_font(10))
        style.configure("TSeparator", background=BORDER)

        style.configure(
            "TButton",
            background=BUTTON,
            foreground=TEXT,
            bordercolor=BORDER,
            focusthickness=0,
            focuscolor=BUTTON,
            padding=(12, 7),
            font=self.ui_font(10),
        )
        style.map(
            "TButton",
            background=[("active", BUTTON_HOVER), ("pressed", PANEL_2)],
            foreground=[("disabled", MUTED)],
            bordercolor=[("active", "#3b4250")],
        )
        style.configure(
            "Accent.TButton",
            background=ACCENT,
            foreground="#ffffff",
            bordercolor=ACCENT,
            focusthickness=0,
            focuscolor=ACCENT,
            padding=(14, 8),
            font=self.ui_font(10),
        )
        style.map("Accent.TButton", background=[("active", ACCENT_HOVER), ("pressed", "#6748e8")])

        style.configure(
            "TEntry",
            fieldbackground=PANEL_2,
            background=PANEL_2,
            foreground=TEXT,
            bordercolor=BORDER,
            insertcolor=TEXT,
            padding=(9, 7),
        )
        style.map("TEntry", bordercolor=[("focus", ACCENT)])

        style.configure(
            "Treeview",
            background=PANEL,
            fieldbackground=PANEL,
            foreground=TEXT,
            bordercolor=BORDER,
            lightcolor=PANEL,
            darkcolor=PANEL,
            borderwidth=0,
            relief=tk.FLAT,
            rowheight=34,
            font=self.ui_font(10),
        )
        style.configure(
            "Treeview.Heading",
            background=PANEL_2,
            foreground=MUTED,
            bordercolor=BORDER,
            lightcolor=PANEL_2,
            darkcolor=PANEL_2,
            borderwidth=0,
            relief=tk.FLAT,
            padding=(10, 8),
            font=self.ui_font(10),
        )
        style.map(
            "Treeview",
            background=[("selected", "#0d99ff")],
            foreground=[("selected", TEXT)],
        )
        style.map("Treeview.Heading", background=[("active", "#333333")])
        style.configure(
            "Vertical.TScrollbar",
            background=PANEL_2,
            troughcolor=PANEL,
            bordercolor=PANEL,
            lightcolor=PANEL,
            darkcolor=PANEL,
            arrowcolor=MUTED,
            relief=tk.FLAT,
            borderwidth=0,
        )

    def make_button(self, parent, text: str, command, accent: bool = False):
        bg = ACCENT if accent else BUTTON
        active_bg = ACCENT_HOVER if accent else BUTTON_HOVER
        button = tk.Button(
            parent,
            text=text,
            command=command,
            bg=bg,
            fg="#ffffff" if accent else TEXT,
            activebackground=active_bg,
            activeforeground="#ffffff" if accent else TEXT,
            relief=tk.FLAT,
            bd=0,
            highlightthickness=0,
            padx=14,
            pady=8,
            cursor="hand2",
            font=self.ui_font(10),
        )
        return button

    def create_widgets(self):
        shell = tk.Frame(self, bg=BG, padx=16, pady=14)
        shell.pack(side=tk.TOP, fill=tk.BOTH, expand=True)

        header = tk.Frame(shell, bg=TOPBAR, padx=12, pady=10)
        header.pack(side=tk.TOP, fill=tk.X)

        title_block = tk.Frame(header, bg=TOPBAR)
        title_block.pack(side=tk.LEFT)
        tk.Label(title_block, text="Сборщик шрифтов", bg=TOPBAR, fg=TEXT, font=self.ui_font(14)).pack(anchor=tk.W)

        self.make_button(header, "Собрать шрифт", self.build_font_clicked, accent=True).pack(side=tk.RIGHT)

        top = tk.Frame(shell, bg=TOPBAR, padx=12, pady=10)
        top.pack(side=tk.TOP, fill=tk.X, pady=(1, 0))

        self.make_button(top, "Новый", self.new_project).pack(side=tk.LEFT)
        self.make_button(top, "Открыть проект", self.open_project).pack(side=tk.LEFT, padx=(8, 0))
        self.make_button(top, "Сохранить", self.save_project).pack(side=tk.LEFT, padx=(8, 0))
        self.make_button(top, "Сохранить как", self.save_project_as).pack(side=tk.LEFT, padx=(8, 0))
        tk.Frame(top, bg=BORDER, width=1, height=28).pack(side=tk.LEFT, padx=14)
        tk.Label(top, text="Название шрифта", bg=TOPBAR, fg=MUTED, font=self.ui_font(10)).pack(side=tk.LEFT)
        tk.Entry(
            top,
            textvariable=self.family_name,
            width=26,
            bg=INPUT,
            fg=TEXT,
            insertbackground=TEXT,
            relief=tk.FLAT,
            bd=0,
            highlightthickness=1,
            highlightbackground=BORDER,
            highlightcolor=ACCENT,
            font=self.ui_font(10),
        ).pack(side=tk.LEFT, padx=(8, 0), ipady=7, ipadx=8)

        body = tk.Frame(shell, bg=BG)
        body.pack(side=tk.TOP, fill=tk.BOTH, expand=True, pady=(12, 0))

        left = tk.Frame(body, bg=PANEL, highlightthickness=1, highlightbackground="#303030")
        left.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        columns = ("char", "code", "svg")
        self.table = ttk.Treeview(left, columns=columns, show="headings", selectmode="browse")
        self.table.heading("char", text="Символ")
        self.table.heading("code", text="Unicode")
        self.table.heading("svg", text="SVG-иконка")
        self.table.column("char", width=90, stretch=False, anchor=tk.CENTER)
        self.table.column("code", width=120, stretch=False)
        self.table.column("svg", width=520, stretch=True)
        self.table.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.table.bind("<<TreeviewSelect>>", self.on_select)
        self.table.bind("<Double-1>", lambda _event: self.assign_svg())

        scrollbar = ttk.Scrollbar(left, orient=tk.VERTICAL, command=self.table.yview)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        self.table.configure(yscrollcommand=scrollbar.set)

        right = tk.Frame(body, bg=PANEL, padx=16, pady=16, highlightthickness=1, highlightbackground=BORDER)
        right.pack(side=tk.RIGHT, fill=tk.Y, padx=(12, 0))

        actions = tk.Frame(right, bg=PANEL)
        actions.pack(fill=tk.X)
        self.make_button(actions, "Выбрать SVG", self.assign_svg).pack(fill=tk.X)
        self.make_button(actions, "Убрать SVG", self.clear_svg).pack(fill=tk.X, pady=(8, 0))
        self.make_button(actions, "Добавить символы", self.add_symbols).pack(fill=tk.X, pady=(8, 0))
        self.make_button(actions, "Удалить символ", self.remove_symbol).pack(fill=tk.X, pady=(8, 0))
        self.make_button(actions, "Создать MTSDF шрифт", self.create_mtsdf_clicked, accent=True).pack(fill=tk.X, pady=(14, 0))
        self.make_button(actions, "Создать char инструкцию", self.create_char_instruction_clicked).pack(fill=tk.X, pady=(8, 0))

        self.preview_title = tk.Label(right, text="Предпросмотр", bg=PANEL, fg=TEXT, font=self.ui_font(11))
        self.preview_title.pack(anchor=tk.W, pady=(18, 8))
        self.canvas = tk.Canvas(right, width=320, height=320, bg=PANEL_2, highlightthickness=1, highlightbackground=BORDER)
        self.canvas.pack()
        self.details = tk.Label(right, text="Выбери символ", bg=PANEL, fg=MUTED, font=self.ui_font(10), wraplength=320, justify=tk.LEFT)
        self.details.pack(anchor=tk.W, pady=(10, 0))

        # Информационная подсказка о необходимости установки tkinterdnd2, если библиотека не найдена
        if not HAS_DND:
            lbl = tk.Label(
                right,
                text="⚠️ Для Drag-and-Drop установите:\npip install tkinterdnd2",
                bg=PANEL,
                fg=ERROR,
                font=self.ui_font(9),
                wraplength=320,
                justify=tk.LEFT
            )
            lbl.pack(fill=tk.X, pady=(10, 0))

    def on_file_drop(self, event):
        if not event.data:
            return

        try:
            # Получение сырых путей к файлам (учитывая пробелы и фигурные скобки)
            raw_paths = self.tk.splitlist(event.data)
            svg_paths = [Path(p) for p in raw_paths if p.lower().endswith(".svg")]

            if not svg_paths:
                return

            # Сортировка по имени файлов в естественном алфавитно-цифровом порядке
            svg_paths.sort(key=natural_sort_key)

            # Выбор начального индекса для заполнения
            start_idx = self.selected_index if self.selected_index is not None else 0

            updated_count = 0
            for i, svg_path in enumerate(svg_paths):
                target_idx = start_idx + i
                if target_idx < len(self.items):
                    self.items[target_idx].svg_path = str(svg_path)
                    updated_count += 1
                else:
                    break

            if updated_count > 0:
                self.selected_index = start_idx
                self.refresh_table()
                self.table.selection_set(str(start_idx))
                self.on_select()

        except Exception as exc:
            messagebox.showerror("Ошибка импорта", f"Не удалось распределить файлы:\n{exc}")

    def refresh_table(self):
        selected_char = self.items[self.selected_index].char if self.selected_index is not None and self.selected_index < len(self.items) else None
        self.table.delete(*self.table.get_children())
        for index, item in enumerate(self.items):
            svg_name = Path(item.svg_path).name if item.svg_path else ""
            row_id = str(index)
            self.table.insert("", tk.END, iid=row_id, values=(item.char, f"U+{ord(item.char):04X}", svg_name))
            if selected_char == item.char:
                self.table.selection_set(row_id)
        self.draw_preview()

    def on_select(self, _event=None):
        selection = self.table.selection()
        self.selected_index = int(selection[0]) if selection else None
        self.draw_preview()

    def selected_item(self) -> GlyphItem | None:
        if self.selected_index is None or self.selected_index >= len(self.items):
            return None
        return self.items[self.selected_index]

    def assign_svg(self):
        item = self.selected_item()
        if not item:
            messagebox.showinfo("Выбери символ", "Сначала выбери символ в таблице.")
            return
        filename = filedialog.askopenfilename(filetypes=[("SVG-иконки", "*.svg"), ("Все файлы", "*.*")])
        if filename:
            item.svg_path = filename
            self.refresh_table()

    def clear_svg(self):
        item = self.selected_item()
        if item:
            item.svg_path = ""
            self.refresh_table()

    def add_symbols(self):
        chars = simpledialog.askstring("Добавить символы", "Введи символы, которые нужно добавить:")
        if not chars:
            return
        existing = {item.char for item in self.items}
        for char in chars:
            if char not in existing and not char.isspace():
                self.items.append(GlyphItem(char=char))
                existing.add(char)
        self.refresh_table()

    def remove_symbol(self):
        if self.selected_index is None:
            return
        del self.items[self.selected_index]
        self.selected_index = None
        self.refresh_table()

    def draw_preview(self):
        self.canvas.delete("all")
        item = self.selected_item()
        if not item:
            self.canvas.create_text(160, 160, text="Символ не выбран", fill=MUTED, font=self.ui_font(13))
            self.details.configure(text="Выбери символ")
            return

        self.canvas.create_text(24, 24, text=item.char, fill=TEXT, font=self.ui_font(22), anchor=tk.W)
        self.details.configure(text=f"{item.char}  U+{ord(item.char):04X}\n{item.svg_path or 'SVG не назначен'}")
        if not item.svg_path:
            self.canvas.create_text(160, 170, text="SVG не назначен", fill=MUTED, font=self.ui_font(13))
            return
        try:
            self.draw_svg_on_canvas(item.svg_path)
        except Exception as exc:
            self.canvas.create_text(160, 170, text=f"Не получилось показать SVG\n{exc}", fill=ERROR, font=self.ui_font(10), width=260)

    def draw_svg_on_canvas(self, svg_path: str):
        recording = read_svg_recording(svg_path)
        bounds = recording_bounds(recording)
        if not bounds:
            self.canvas.create_text(160, 170, text="В SVG нет контуров", fill=MUTED, font=self.ui_font(13))
            return

        min_x, min_y, max_x, max_y = bounds
        width = max_x - min_x
        height = max_y - min_y
        if width <= 0 or height <= 0:
            self.canvas.create_text(160, 170, text="Не получилось построить контур", fill=MUTED, font=self.ui_font(13))
            return

        scale = min(240 / width, 240 / height)
        offset_x = 160 - width * scale / 2 - min_x * scale
        offset_y = 175 - height * scale / 2 - min_y * scale

        preview_size = 320
        render_scale = 4
        image = Image.new("RGBA", (preview_size * render_scale, preview_size * render_scale), (255, 255, 255, 0))
        mask = Image.new("1", image.size, 0)

        current = (0, 0)
        start = (0, 0)
        contour: list[tuple[float, float]] = []
        contours: list[list[tuple[float, float]]] = []

        def canvas_point(point):
            return (
                (point[0] * scale + offset_x) * render_scale,
                (point[1] * scale + offset_y) * render_scale,
            )

        def finish_contour():
            if len(contour) >= 3:
                contours.append(contour.copy())
            contour.clear()

        for command, points in recording.value:
            if command == "moveTo":
                finish_contour()
                current = points[0]
                start = current
                contour.append(canvas_point(current))
            elif command == "lineTo":
                point = points[0]
                contour.append(canvas_point(point))
                current = point
            elif command == "curveTo":
                p1, p2, p3 = points
                for step in range(1, 33):
                    contour.append(canvas_point(cubic_point(current, p1, p2, p3, step / 32)))
                current = p3
            elif command == "qCurveTo":
                points_list = list(points)
                if len(points_list) == 2:
                    control, end = points_list
                    for step in range(1, 25):
                        contour.append(canvas_point(quadratic_point(current, control, end, step / 24)))
                    current = end
                else:
                    for point in points_list:
                        contour.append(canvas_point(point))
                    current = points_list[-1]
            elif command == "closePath":
                contour.append(canvas_point(start))
                current = start
                finish_contour()

        finish_contour()
        if not contours:
            self.canvas.create_text(160, 170, text="Не получилось построить контур", fill=MUTED, font=self.ui_font(13))
            return

        for poly in contours:
            contour_mask = Image.new("1", image.size, 0)
            ImageDraw.Draw(contour_mask).polygon(poly, fill=1)
            mask = ImageChops.logical_xor(mask, contour_mask)

        image.putalpha(mask.convert("L").point(lambda value: 255 if value else 0))
        icon_rgb = tuple(int(PREVIEW_ICON[index:index + 2], 16) for index in (1, 3, 5))
        fill = Image.new("RGBA", image.size, (*icon_rgb, 255))
        fill.putalpha(image.getchannel("A"))
        image = fill

        image = image.resize((preview_size, preview_size), Image.Resampling.LANCZOS)
        self.preview_image = ImageTk.PhotoImage(image)
        self.canvas.create_image(0, 0, image=self.preview_image, anchor=tk.NW)

    def new_project(self):
        self.project_path = None
        self.family_name.set("MoyIconFont")
        self.items = [GlyphItem(char=c) for c in DEFAULT_CHARS]
        self.selected_index = None
        self.refresh_table()

    def open_project(self):
        filename = filedialog.askopenfilename(filetypes=[("Проект сборщика шрифтов", "*.fontproj"), ("JSON", "*.json"), ("Все файлы", "*.*")])
        if not filename:
            return
        with open(filename, "r", encoding="utf-8") as file:
            data = json.load(file)
        self.project_path = Path(filename)
        self.family_name.set(data.get("family_name", "MoyIconFont"))
        self.items = [GlyphItem(**item) for item in data.get("items", []) if item.get("char")]
        self.selected_index = None
        self.refresh_table()

    def project_data(self) -> dict:
        return {
            "family_name": self.family_name.get().strip() or "MoyIconFont",
            "items": [asdict(item) for item in self.items],
        }

    def save_project(self):
        if not self.project_path:
            self.save_project_as()
            return
        with open(self.project_path, "w", encoding="utf-8") as file:
            json.dump(self.project_data(), file, ensure_ascii=False, indent=2)
        messagebox.showinfo("Сохранено", f"Проект сохранен:\n{self.project_path}")

    def save_project_as(self):
        filename = filedialog.asksaveasfilename(defaultextension=".fontproj", filetypes=[("Проект сборщика шрифтов", "*.fontproj"), ("JSON", "*.json")])
        if not filename:
            return
        self.project_path = Path(filename)
        self.save_project()

    def build_font_clicked(self):
        filename = filedialog.asksaveasfilename(defaultextension=".ttf", filetypes=[("Шрифт TrueType", "*.ttf")])
        if not filename:
            return
        try:
            build_font(self.items, filename, self.family_name.get().strip() or "MoyIconFont")
        except Exception as exc:
            messagebox.showerror("Сборка не удалась", str(exc))
            return
        messagebox.showinfo("Готово", f"Шрифт создан:\n{filename}")

    def create_mtsdf_clicked(self):
        items = assigned_items(self.items)
        if not items:
            messagebox.showinfo("Нет иконок", "Сначала назначь SVG хотя бы одному символу.")
            return

        output_dir = filedialog.askdirectory(title="Выбери папку для MTSDF")
        if not output_dir:
            return

        tool = find_msdf_atlas_gen()
        if not tool:
            messagebox.showerror(
                "msdf-atlas-gen не найден",
                "Положи msdf-atlas-gen.exe рядом с fontbuilder.py или добавь его в PATH.\n"
                "После этого кнопка сама создаст TTF, PNG atlas и JSON.",
            )
            return

        family = self.family_name.get().strip() or "MoyIconFont"
        stem = safe_file_stem(family, "MoyIconFont")
        target = Path(output_dir)
        ttf_path = target / f"{stem}.ttf"
        charset_path = target / f"{stem}_charset.txt"
        atlas_path = target / f"{stem}_mtsdf.png"
        json_path = target / f"{stem}_mtsdf.json"

        try:
            build_font(self.items, str(ttf_path), family)
            write_charset_file(self.items, charset_path)
            command = [
                tool,
                "-font",
                str(ttf_path),
                "-type",
                "mtsdf",
                "-format",
                "png",
                "-imageout",
                str(atlas_path),
                "-json",
                str(json_path),
                "-size",
                "64",
                "-pxrange",
                "4",
                "-charset",
                str(charset_path),
            ]
            result = subprocess.run(command, capture_output=True, text=True, check=False)
            if result.returncode != 0:
                details = (result.stderr or result.stdout or "msdf-atlas-gen завершился с ошибкой.").strip()
                raise RuntimeError(details)
        except Exception as exc:
            messagebox.showerror("MTSDF не создан", str(exc))
            return

        messagebox.showinfo(
            "MTSDF готов",
            f"Созданы файлы:\n{ttf_path}\n{atlas_path}\n{json_path}\n{charset_path}",
        )

    def create_char_instruction_clicked(self):
        items = assigned_items(self.items)
        if not items:
            messagebox.showinfo("Нет иконок", "Сначала назначь SVG хотя бы одному символу.")
            return

        output_dir = filedialog.askdirectory(title="Выбери папку для char инструкции")
        if not output_dir:
            return
        try:
            count = create_char_instruction(self.items, output_dir)
        except Exception as exc:
            messagebox.showerror("Инструкция не создана", str(exc))
            return
        messagebox.showinfo("Готово", f"Создано PNG-картинок: {count}\nПапка:\n{output_dir}")


if __name__ == "__main__":
    FontBuilderApp().mainloop()