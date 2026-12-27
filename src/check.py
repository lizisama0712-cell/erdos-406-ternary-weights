"""用 Python 大整数核对覆盖范围及每个极值见证，另可运行逐位枚举作对照。"""
import argparse
import csv
from pathlib import Path

CENTERS = {0: 2, 2: 2, 8: 3, -1: 3, -3: 2}


def bw(x):
    """平衡三进制权重，允许负数。"""
    value = 0
    while x:
        x, d = divmod(x + 1, 3)
        value += (d != 1)
    return value


def first_bad(x, precision):
    for i in range(precision):
        x, d = divmod(x, 3)
        if d == 2:
            return i
    return None


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_case(row, width=6):
    a, r, w = (int(row[k]) for k in ('a', 'r', 'weight'))
    f, p, i = (int(row[k]) for k in ('prefix', 'precision', 'last'))
    v = [int(x) for x in row['blocks'].split()]
    require(1 <= f <= width and 0 <= i < p, "precision or last")
    require(f == width - (r+1) % width and p == f + (216-f)//width*width, "block grid")
    require(r >= CENTERS[a] and 2 * abs(a) < 3**r, "center")
    require(2 * abs(v[0]) < 3**f and v[0] % 3 != 0, "first block")
    require(all(2 * abs(z) < 3**width for z in v[1:]), "balanced block")
    require(f + width * (len(v) - 1) <= p, "beyond precision")
    t = v[0] + 3**f * sum(d * 3**(j * width) for j, d in enumerate(v[1:]))
    x = a + 3**r * t
    h = r + 1 + i
    require(bw(x) == bw(a) + sum(map(bw, v)) <= w, "weight")
    require(first_bad(pow(-2, x, 3**(h+1)), h+1) == h, "witness")
    # 通过在位 h 及更高处添加三的幂，得到真正的偶数指数。
    scale = 3**h
    base = (x + scale//2) % scale - scale//2
    pos = x if x > 8 and x % 2 == 0 else base + (1 if base % 2 else 2)*scale
    require(bw(base) <= w and (pos-x) % scale == 0, "lifted prefix")
    require(pos > 8 and pos % 2 == 0, "positive lift")
    require(first_bad(pow(2, pos, 3**(h+1)), h+1) == h, "lifted witness")
    return (a, r), (w, p, i, x, pos)


def brute(a, r, weight, precision):
    """不使用分块表，对每个非零位直接计算模幂。"""
    def dfs(j, x, left):
        if j == precision:
            raise ValueError("surviving branch")
        best = -1
        for d in (-1, 0, 1):
            if abs(d) > left or (d == 0 and j == 0):
                continue
            y = x + d * 3**(r+j)
            q = 3**(r+1+j)
            if pow(-2, y, q*3) // q == 2:
                best = max(best, j)
            else:
                best = max(best, dfs(j+1, y, left-abs(d)))
        return best
    return dfs(0, a, weight-bw(a))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("table", type=Path)
    parser.add_argument("--reps", type=int, default=216)
    parser.add_argument("--width", type=int, default=6)
    parser.add_argument("--brute", action="store_true")
    args = parser.parse_args()
    lookup = {}
    with args.table.open(encoding="ascii") as f:
        for row in csv.DictReader(f):
            key, value = read_case(row, args.width)
            require(key not in lookup, "duplicate case")
            if args.brute:
                require(brute(*key, *value[:2]) == value[2], f"brute failure {key}")
            lookup[key] = value
    require(len({v[0] for v in lookup.values()}) == 1, "weight mismatch")
    expected = set()
    for a, low in CENTERS.items():
        u = args.reps
        cutoff = max(5, lookup[a, u][2], lookup[a, u+1][2])
        require(cutoff <= u, "stability")
        expected.update((a, r) for r in (*range(low, cutoff), u, u+1))
        i, r = max((v[2], j) for (b, j), v in lookup.items() if b == a)
        print("center", a, "stable from", cutoff, "max", i, "r", r,
              "signed exponent", lookup[a, r][3], "lift", lookup[a, r][4])
    require(set(lookup) == expected, "case coverage")
    residues = [n for n in range(27) if first_bad(pow(-2, n, 81), 4) is None]
    require(residues == [0, 2, 8, 15, 18, 20, 24, 26], "four-trit reduction")
    print(len(lookup), "case records checked. Largest I =", max(v[2] for v in lookup.values()))


if __name__ == "__main__":
    main()
