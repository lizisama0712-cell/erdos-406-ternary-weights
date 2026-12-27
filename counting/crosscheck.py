"""抽查快速计算。逐输入分组与直接求和，不使用移位卷积或打包整数。
运行 python -B counting/crosscheck.py。本程序不能替代全面重算。
"""
from collections import defaultdict
from fractions import Fraction as F
from math import prod

from envelope import MODELS, S, cosine, constants, require
import grid
import joint
import regular


def up(a, b):
    return (a+b-1)//b


def root(n, d, k, scale):
    """对非负有理数独立使用二分求取向上舍入的 k 次方根。"""
    value = n*scale**k
    low, high = -1, scale
    while high**k*d < value:
        high *= 2
    while high-low > 1:
        test = (high+low)//2
        if test**k*d >= value:
            high = test
        else:
            low = test
    return high


def digits(alpha):
    # 独立从四个三进制位或对称余弦系数还原带权输入。
    if alpha == "R":
        return {a: F(1) for a in range(81)
                if all((a//3**i) % 3 != 2 for i in range(4))}
    v = MODELS[0]["v"]
    return {a: F(v[abs(a)], 10**12*(1 if a == 0 else 2))
            for a in range(-40, 41) if v[abs(a)]}


def mesh_test(h, knots, table):
    # 直接在非端点处计算上界，核对左右列的线性组合。
    q, mesh = 3**h, len(knots)-1
    for i in (0, 1, mesh//2-1, mesh//2, mesh-1):
        for b in (1, 2, 3):
            for y in (0, 1, 2, 8, 20, q//2, q//2+1, q-1):
                x = F(4*i+b, 4*mesh)
                child = (x+y)/q*mesh
                c = int(child)
                g = ((c+1-child)*knots[c]+(child-c)*knots[c+1])/10**7
                p = g*prod(F(2*(abs(cosine((x+y).numerator,
                                         x.denominator*3**r))+2), S)
                           for r in range(1, h+1))
                interp = (4-b)*int(table[i, y])+b*int(table[i+1, y])
                require(p <= F(interp, 4*10**7), ("interpolation", i, b, y))


def simple(name, alpha, v, h):
    kind = "R" if alpha == "Z" else alpha
    unit = 10**7
    knots = regular.parameters(name, alpha)
    table, _ = grid.mesh_grid(h, knots)
    mesh_test(h, knots, table)
    fast = grid.rotated_sums(table, h, v, kind)
    weights = {a: up(p.numerator*unit, p.denominator)
               for a, p in digits(kind).items()}
    q = 3**h
    for i in (0, len(knots)//2, len(knots)-1):
        row = table[i].tolist()
        for j in (0, 1, 4, 7, 31, q//2, q-1):
            total = 0
            for a, p in weights.items():
                if h == 4:
                    sub = row[(j+v*a) % q]
                else:
                    sub = up(sum(w*row[(j+v*(a+81*b)) % q]
                                 for b, w in weights.items()), unit)
                total += p*sub
            require(up(total, unit) == int(fast[i, (j*pow(v, -1, q)) % q]),
                    ("simple", name, alpha, i, j))
    print("Direct check", name, alpha, v, flush=True)


def one_rotation(j, v, table, weights, d):
    # 固定 j 后遍历所有 (a,b)，经由 y=(j+v*c) mod q 逐级归入整数标签。
    paths = []
    for a, weight in weights.items():
        labels = defaultdict(list)
        for b, w in weights.items():
            c = a+81*b
            y = (j+v*c) % 6561
            labels[y-c].append((y, w))
        paths.append((weight, labels))
    score = defaultdict(int)
    rows = []
    for row in table:
        costs = defaultdict(int)
        for p, labels in paths:
            for label, pairs in labels.items():
                inner = sum(row[y]*w for y, w in pairs)
                costs[label] += p*up(inner, 10**7)
        for key in costs:
            costs[key] = up(costs[key], 10**7)
            score[key] += costs[key]
        rows.append(costs)
    total = sum(score.values())
    factors = {key: root(total**2, a**2, d, 10**6) for key, a in score.items()}
    return [sum(value*factors[key] for key, value in row.items()) for row in rows]


def coupled(v, kind):
    m, group = joint.settings(v, kind)
    d = 9*m+1
    knots = grid.schedule()[kind+str(group)]
    table, _ = grid.mesh_grid(8, knots)
    mesh_test(8, knots, table)
    result = joint.bins(table, kind, m, v)
    weights = {a: root(p.numerator**(d+2), p.denominator**(d+2), d, 10**7)
               for a, p in digits(kind).items()}
    # 独立核验所需的每个幂，避免对全表逐项二分。
    powers = joint.powers(table, 10**7, d+2, d, 10**6).tolist()
    tab = table.tolist()
    denominator, factor = (10**7)**(d+2), (10**6)**d
    seen = set()
    for j in (0, 1, 4, 701, 3280, 6557, 6560):
        for a in weights:
            for b in weights:
                y = (j+v*(a+81*b)) % 6561
                if y in seen:
                    continue
                seen.add(y)
                for x, p in zip(tab, powers):
                    s = p[y]
                    require((s-1)**d*denominator < x[y]**(d+2)*factor
                            <= s**d*denominator, "digit power")
        slow = one_rotation(j, v, powers, weights, d)
        require(slow == result[:, j].tolist(), ("coupled", v, kind, j))
    print("Direct check", v, kind, "verified power columns", len(seen), flush=True)


def main():
    constants()
    simple("away", "T", 8, 4)
    simple("inner", "Z", 26, 4)
    simple("above", "R", 26+81*13, 8)
    simple("near", "T", 6319, 8)
    simple("outer", "Z", 1, 8)
    for v in (1, 4375, 730):
        for kind in ("R", "T"):
            coupled(v, kind)
    print("Selected direct sums and interior samples agree.")


if __name__ == "__main__":
    main()
