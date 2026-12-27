"""一般斜率的三次矩，以及全部斜率的条件 3/2 次矩。"""
from math import isqrt
import sys

from envelope import require, constants
from grid import K, POT, mesh_grid, quadratic, rotated_sums, upper_rate, schedule


def ratio(row, parent, conditional):
    # 转为 Python int 之后才乘方，避免固定宽度累加。
    q, values = len(row), row.tolist()
    if conditional:
        n = sum(isqrt(x*x*x)+1 for x in values)
        return n*n*POT**3, q*q*(K*parent)**3
    return sum(x*x*x for x in values)*POT**3, q*(K*parent)**3


def groups():
    units = [i for i in range(1, 41) if i % 3]
    three = {2, 26, 28}
    yield "away", 4, [i for i in units if i not in three | {1}]
    yield "above", 8, [i+81*t for i in sorted(three) for t in range(81)]
    yield "near", 8, [1+81*t for t in range(81) if t % 9]
    yield "inner", 4, units[1:]
    yield "outer", 8, [1+81*t for t in range(81)]


def parameters(group, kind):
    if kind == "Z":
        return schedule()[group]
    return quadratic({"away": 128, "above": 24, "near": 40}[group],
                     (201 if kind == "R" else 237)
                     if group == "near" else (203 if kind == "R" else 235))


def run(group, h, slopes, kind):
    knots = parameters(group, kind)
    x, g = mesh_grid(h, knots)
    print("start", group, kind, h, len(slopes), len(knots)-1, flush=True)
    top, bottom, arg = 0, 1, None
    for v in slopes:
        table = rotated_sums(x, h, v, "R" if kind == "Z" else kind)
        for i, row in enumerate(table):
            s, t = ratio(row, int(g[i]), kind == "Z")
            if s*bottom > t*top:
                top, bottom, arg = s, t, (v, i)
    require(arg is not None, "empty")
    rate = upper_rate(top, bottom, 3*h)
    print("regular", group, kind, h, len(slopes), len(knots)-1, *arg, rate,
          top, bottom, flush=True)
    return rate


def main(args):
    constants()
    for name, h, slopes in groups():
        kinds = ("Z",) if name in ("inner", "outer") else ("R", "T")
        for kind in kinds:
            if not args or name+"-"+kind in args:
                run(name, h, slopes, kind)


if __name__ == "__main__":
    main(sys.argv[1:])
