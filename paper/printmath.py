"""把 Markdown 论文排成 PDF。所有正文、公式和图形均为矢量内容。"""

import argparse
from functools import lru_cache
from pathlib import Path
import re

import matplotlib as mpl
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.lib import colors
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


HERE = Path(__file__).resolve().parent
FONT_DIR = Path(mpl.get_data_path()) / "fonts" / "ttf"
W, H = A4
X = 55.0
Y0, Y1 = 772.0, 64.0
WIDTH = W - 2*X
INK = "#152436"
SEA = "#00665F"
GRAY = "#43586A"
PALE = "#E9F4F1"
LINE = "#C1D3D5"
ACCENT = "#A6432D"
ACCENT_BG = "#F9EAE3"
FONT = "STIXGeneral"
BOLD = "STIXGeneralBol"
ITALIC = "STIXGeneralItalic"
FACE = "DejaVuSans"
HEAVY = "DejaVuSans-Bold"
MONO = "DejaVuSansMono"
SIZE = 12.95
mpl.rcParams["mathtext.fontset"] = "stix"
mpl.rcParams["mathtext.default"] = "it"
PARSER = MathTextParser("path")
TOKEN = re.compile(r"\$[^$]+\$|\*\*[^*]+\*\*|\*[^*$]+\*|\x60[^\x60]+\x60|[^\s$*\x60]+|\s+|\*")
LABEL = re.compile(r"^\[([^\]]+)\]\((https?://\S+)\)$")


@lru_cache(None)
def register(path):
    path = Path(path)
    name = path.stem
    if name not in fonts.getRegisteredFontNames():
        fonts.registerFont(TTFont(name, str(path)))
    return name


for face in (FONT, BOLD, ITALIC, FACE, HEAVY, MONO):
    register(FONT_DIR / (face + ".ttf"))


def color(s):
    return colors.HexColor(s)


def measure(text, font, size):
    return fonts.stringWidth(text, font, size)


@lru_cache(None)
def math(s, size):
    # MathText 使用 STIX 数学字形。保留源文件的标准 LaTeX 写法。
    s = re.sub(r"\\(mathcal|mathbb|mathrm|mathbf) ([A-Za-z])", r"\\\1{\2}", s)
    s = s.replace(r"\bmod", r"\,\mathrm{mod}\,")
    s = s.replace(r"\pmod", r"\,\mathrm{mod}\,")
    s = s.replace(r"\le ", r"\leq ").replace(r"\ge ", r"\geq ")
    s = s.replace(r"\bigl", "").replace(r"\bigr", "")
    return PARSER.parse("$"+s+"$", dpi=72, prop=FontProperties(size=size))


def label(c, x, y, s, font, size, shade=INK, align="left"):
    c.setFillColor(color(shade))
    c.setFont(font, size)
    if align == "center":
        x -= measure(s, font, size) / 2
    elif align == "right":
        x -= measure(s, font, size)
    c.drawString(x, y, s)


def rule(c, x0, y0, x1, y1, shade=LINE, thickness=0.65):
    c.setStrokeColor(color(shade))
    c.setLineWidth(thickness)
    c.line(x0, y0, x1, y1)


def fill(c, x, y, w, h, shade):
    c.setFillColor(color(shade))
    c.rect(x, y, w, h, stroke=0, fill=1)


def formula(c, x, y, p, shade=INK):
    c.setFillColor(color(shade))
    for ft, size, code, dx, dy in p.glyphs:
        face = register(ft.fname)
        if code not in fonts.getFont(face).face.charToGlyph:
            raise ValueError(f"missing glyph {code} in {face}")
        c.setFont(face, size)
        c.drawString(x+dx, y+dy, chr(code))
    for dx, dy, width, height in p.rects:
        c.rect(x+dx, y+dy, width, height, stroke=0, fill=1)


def words(text, size, face, shade):
    tokens = TOKEN.findall(text)
    if "".join(tokens) != text:
        raise ValueError("unrecognized token in " + text)
    word = []
    for token in tokens:
        if token.isspace():
            if word:
                yield word
            word = []
        elif token.startswith("$"):
            p = math(token[1:-1], size)
            word.append((float(p.width), p, None, size, shade))
        else:
            font, fs, col = face, size, shade
            if token.startswith("**"):
                token = token[2:-2]
                font, col = BOLD, SEA
            elif len(token) > 2 and token.startswith("*"):
                token = token[1:-1]
                font = ITALIC
            elif token.startswith(chr(96)):
                token = token[1:-1]
                font, fs = MONO, size*.80
            # 保留斜体长标题内部的换行机会。
            parts = re.findall(r"\S+|\s+", token) if font == ITALIC else [token]
            for part in parts:
                if part.isspace():
                    if word:
                        yield word
                    word = []
                else:
                    word.append((measure(part, font, fs), part, font, fs, col))
    if word:
        yield word


def word_width(w):
    return sum(t[0] for t in w)


def draw_word(c, x, y, w):
    for width, t, f, size, shade in w:
        if f is None:
            formula(c, x, y, t, shade)
        else:
            label(c, x, y, t, f, size, shade)
        x += width


def paragraph(c, y, text, width=WIDTH, x=X, size=SIZE, face=FONT, shade=INK,
              lead=1.37, justify=True):
    space = measure(" ", face, size)
    rows, line, cur = [], [], 0.0
    for w in words(text, size, face, shade):
        dx = word_width(w)
        if dx > width+.1:
            raise ValueError("line too wide " + text)
        if line and cur+space+dx > width:
            rows.append((line, cur))
            line, cur = [], 0.0
        cur += dx + (space if line else 0)
        line.append(w)
    if line:
        rows.append((line, cur))
    for i, (line, dx) in enumerate(rows):
        gap = space
        if justify and i+1 < len(rows) and len(line)>1:
            gap += min(1.75, (width-dx)/(len(line)-1))
        top, bottom = size*.84, size*.32
        for w in line:
            for _, f, fn, _, _ in w:
                if fn is None:
                    top = max(top, f.height-f.depth)
                    bottom = max(bottom, f.depth+.45)
        linegap = max(lead*size-top-bottom, 1.0)
        y -= top + linegap*.55
        a = x
        if c is not None:
            for w in line:
                draw_word(c, a, y, w)
                a += word_width(w)+gap
        y -= bottom + linegap*.45
    return y


def table(c, y, raw):
    rows = [line.strip("|").split("|") for line in raw.splitlines()]
    rows = [[s.strip() for s in row] for row in rows if not re.fullmatch("[-: ]+", row[0])]
    cols = len(rows[0])
    if any(len(row) != cols for row in rows):
        raise ValueError("inconsistent table")
    size = 12.15
    cells = []
    for i, row in enumerate(rows):
        cells.append([list(words(s, size, BOLD if i == 0 else FONT,
                                 SEA if i == 0 else INK)) for s in row])
    sp = measure(" ", FONT, size)
    widths = [[sum(map(word_width, cell)) + sp*(len(cell)-1) for cell in r] for r in cells]
    mx = [max(r[i] for r in widths) for i in range(cols)]
    pad = (WIDTH-sum(mx))/cols
    if pad < 6:
        raise ValueError("wide table " + str(mx))
    for j, row in enumerate(cells):
        height = 20
        y -= height
        if c:
            if j == 0:
                fill(c, X, y, WIDTH, height, PALE)
            x = X
            for i, cell in enumerate(row):
                at = x+(mx[i]+pad-widths[j][i])/2
                for w in cell:
                    draw_word(c, at, y+6.5, w)
                    at += word_width(w)+sp
                x += mx[i]+pad
            rule(c, X, y, X+WIDTH, y, LINE, .4)
    return y


def diagram(c, y, name):
    if name == "mismatch":
        if c:
            original, shifted = "0012121201", "1212120100"
            x = X+112
            label(c, X, y-16, "Position", HEAVY, 9.2, GRAY)
            label(c, X, y-38, "Original", HEAVY, 9.2, INK)
            label(c, X, y-60, "Shift by 2", HEAVY, 9.2, INK)
            for j, (a,b) in enumerate(zip(original, shifted)):
                mid = x + j*36.8
                bad = a != b
                label(c, mid, y-16, str(9-j), FACE, 9, GRAY, "center")
                fill(c, mid-15.2, y-67, 30.4, 44, ACCENT_BG if bad else PALE)
                for v, off in [(a, 39), (b, 60)]:
                    label(c, mid, y-off, v, HEAVY, 13, ACCENT if bad else SEA, "center")
                if bad:
                    rule(c, mid-15.2, y-67, mid+15.2, y-67, ACCENT, 1.7)
        return y-74
    if name == "window":
        if c:
            a, b, d, e = X, X+250, X+367, X+WIDTH
            for i, (l,r,t) in enumerate([(a,b,"lower word"),(b,d,"empty"),(d,e,"unused")]):
                fill(c, l, y-39, r-l-2, 24, [PALE, ACCENT_BG, "#EFF2F4"][i])
                label(c, (l+r)/2, y-30.5, t, HEAVY, 9, [SEA, ACCENT, GRAY][i], "center")
            for i, (u, f) in enumerate([(a,r"0"),(b,r"bh"),(d,r"(b+1)h"),(e,r"L")]):
                p = math(f, 11.5)
                formula(c, u-p.width*(0 if i==0 else 1 if i==3 else .5), y-55, p)
            rule(c, b-38, y-7, d-19, y-7, ACCENT, 1.15)
            rule(c, d-24, y-4, d-19, y-7, ACCENT, 1.15)
            rule(c, d-24, y-10, d-19, y-7, ACCENT, 1.15)
        return y-60
    if name == "distances":
        if c:
            left, step, mid = X+22, 44, y-44
            chosen = {0, 2, 7, 9}
            label(c, X, y-10, "Distances 1 and 3", HEAVY, 9.0, SEA)
            label(c, W-X, y-10, "Occupied positions   0, 2, 7, 9", FACE, 9.0, GRAY, "right")
            for i in range(8):
                a = left+i*step
                c.setLineWidth(.84)
                c.setStrokeColor(color("#83AFAE"))
                c.bezier(a, mid, a+step*.44, mid+30, a+step*2.56, mid+30, a+3*step, mid)
            rule(c, left, mid, left+10*step, mid, INK, .8)
            for i in range(11):
                a = left+i*step
                c.setFillColor(color(SEA if i in chosen else "#F6F9F9"))
                c.setStrokeColor(color(SEA if i in chosen else "#72918B"))
                c.circle(a, mid, 8.7, fill=1, stroke=1)
                label(c, a, mid-3.15, str(i), HEAVY, 8.8,
                      "#FFFFFF" if i in chosen else INK, "center")
        return y-59
    if name == "witness":
        plus = [51, 72, 90, 110, 111, 140, 144, 148, 192]
        minus = [40, 42, 47, 57, 65, 96, 116, 142, 185]
        exp = sum(3**i for i in plus) - sum(3**i for i in minus)
        value = pow(2, exp, 3**204)
        digits = [(value // 3**i) % 3 for i in range(204)]
        if digits.index(2) != 203:
            raise ArithmeticError("incorrect witness")
        if c:
            label(c, X, y-12, "Positions", HEAVY, 8.7, GRAY)
            label(c, X+63, y-12, "Low to high within each row", FACE, 8.8, GRAY)
            for j, digit in enumerate([0, 1, 2]):
                x = X+377+37*j
                fill(c, x, y-13, 8, 8, ["#E0E6EB", SEA, ACCENT][digit])
                label(c, x+12, y-12.5, str(digit), HEAVY, 9, INK)
            for i in range(4):
                yy = y-31-14.5*i
                label(c, X, yy, f"{51*i}–{51*i+50}", FACE, 8.6, GRAY)
                for j in range(51):
                    d = digits[51*i+j]
                    fill(c, X+63+8.29*j, yy-1, 7.25, 10, ["#E0E6EB", SEA, ACCENT][d])
        return y-80
    raise ValueError(name)


def block(c, y, src):
    rows = src.splitlines()
    s = " ".join(line.strip() for line in rows)
    if s.startswith("# "):
        return paragraph(c, y, s[2:], size=24.8, lead=1.13, face=HEAVY, justify=False)
    if s.startswith("## "):
        return paragraph(c, y, s[3:], size=16.6, lead=1.19, face=HEAVY, justify=False)
    if s.startswith("### "):
        return paragraph(c, y, s[4:], size=12, lead=1.25, face=HEAVY, shade=SEA, justify=False)
    if s.startswith("<!-- diagram "):
        return diagram(c, y, s.split()[2])
    if s.startswith("|"):
        return table(c, y, src)
    if s.startswith("> "):
        end = paragraph(None, y-7, s[2:], x=X+14, width=WIDTH-27)
        if c:
            fill(c, X, end-7, WIDTH, y-end+7, PALE)
            fill(c, X, end-7, 2.25, y-end+7, SEA)
            paragraph(c, y-7, s[2:], x=X+14, width=WIDTH-27)
        return end-7
    if s.startswith("$$"):
        assert s.endswith("$$")
        expr = s[2:-2].strip()
        m = re.search(r"\\tag\{([^}]+)\}$", expr)
        if m:
            expr = expr[:m.start()]
        p = math(expr, 14.5)
        if p.width > WIDTH - (48 if m else 2):
            raise ValueError(f"wide equation {p.width} {expr}")
        y -= max(12.0, p.height-p.depth)+1.5
        if c:
            formula(c, X+(WIDTH-p.width)/2, y, p)
            if m:
                label(c, W-X-1, y, "("+m[1]+")", FONT, 11.3, GRAY, "right")
        return y-max(4, p.depth)-1.5
    match = LABEL.fullmatch(s)
    if match:
        txt, url = match.groups()
        size = 9.6
        if measure(txt, FACE, size) > WIDTH:
            raise ValueError("long link")
        if c:
            label(c, X, y-11, txt, FACE, size, SEA)
            w = measure(txt, FACE, size)
            rule(c, X, y-13.5, X+w, y-13.5, LINE)
            c.linkURL(url, (X, y-15, X+w, y+1), relative=0, thickness=0)
        return y-16
    return paragraph(c, y, s)


def run(src, dest, running, accent):
    doc = src.read_text(encoding="utf8").strip()
    title = doc.split("\n\n")[0][2:].replace("\n"," ")
    c = Canvas(str(dest), pagesize=A4, invariant=1, pageCompression=1)
    c.setTitle(title)
    c.setAuthor("OpenAI Codex (GPT-6), AI-generated research note")
    c.setSubject("Partial results on Erdős problem 406. No peer review claimed.")
    pages = re.split(r"\s*<!-- page -->\s*", doc)
    heights = []
    for number, page in enumerate(pages, 1):
        tag = f"page-{number}"
        c.bookmarkPage(tag)
        blocks = re.split(r"\n\s*\n", page.strip())
        c.addOutlineEntry(blocks[0].lstrip("# ").replace("\n", " "), tag)
        ends = [float(-block(None, 0, s)) for s in blocks]
        used = sum(ends)
        gaps = [1.65 if s.startswith("#") else .75 if s.startswith("$$") else 1
                for s in blocks[1:]]
        step = min(12.0, (Y0-Y1-used)/max(1,sum(gaps)))
        heights.append((number, round(used,1), round(step,2)))
        if step < 3.8:
            print("NEEDS EDITING", src.stem, number, heights[-1])
        y = Y0
        for i, s in enumerate(blocks):
            if i:
                y -= step*gaps[i-1]
            y = block(c, y, s)
        if y < Y1-.1:
            raise ValueError(f"overflow {src.stem} page {number}")
        label(c, X, H-41, "ERDŐS 406     /     "+accent, HEAVY, 9.0, SEA)
        label(c, W-X, H-41, "PARTIAL RESULTS     •     UNREFEREED", HEAVY, 8.3, GRAY, "right")
        rule(c, X, H-51, W-X, H-51)
        rule(c, X, 50, W-X, 50)
        label(c, X, 33, running, FACE, 8.6, GRAY)
        label(c, X+WIDTH*.76, 33, "AI-generated   /   2026", FACE, 8.6, GRAY, "right")
        label(c, W-X, 33, f"{number:02d}  /  {len(pages):02d}", HEAVY, 8.8, SEA, "right")
        c.showPage()
    c.save()
    print(src.stem, "page, content height, spacing", heights)
    if min(v[2] for v in heights) < 3.8:
        raise ValueError("insufficient spacing")


if __name__ == "__main__":
    opts = {
        "graph": ("Simultaneous tests and distance graphs", "DISTANCE GRAPHS"),
        "cross": ("Counting powers with a freely chosen shift", "VARIABLE SHIFTS"),
        "shifts": ("Variable shifts and sparse products", "COUNTING"),
        "rectangles": ("Sumsets in exceptional exponents", "SUMSETS"),
        "cyclic": ("Ones in a clean power of two", "CYCLIC CARRIES"),
        "packing": ("Packing and variable ternary shifts", "PACKING"),
        "progressions": ("Ternary digits on progressions", "PROGRESSIONS"),
        "moments": ("Moments and interval counts", "MOMENTS"),
        "blocks": ("Long blocks in powers of two", "DIGIT BLOCKS"),
        "twosided": ("Two ends of a power of two", "TWO ENDS"),
        "intervals": ("Ternary omissions in intervals", "INTERVALS"),
        "weights": ("The balanced weight of the exponent", "EXPONENTS"),
    }
    ap = argparse.ArgumentParser()
    ap.add_argument("titles", nargs="*", default=[k for k in opts if (HERE/(k+".md")).exists()])
    ap.add_argument("--out", type=Path, default=HERE)
    args = ap.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    for key in args.titles:
        run(HERE/(key+".md"), args.out/(key+".pdf"), *opts[key])
