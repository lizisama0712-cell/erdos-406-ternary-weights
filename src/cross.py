"""第十一篇的有限核对。主定理是解析证明，不依赖这些算例。"""

from itertools import combinations, product
from math import gcd


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def digits(x):
    """低位在前，允许负整数。"""
    while x:
        x, r = divmod(x + 1, 3)
        yield r - 1


def support(x):
    return {j for j, d in enumerate(digits(x)) if d}


def low(x, k):
    m = 3**k
    return (x + m//2) % m - m//2


def block(x, end, size):
    return (low(x, end) - low(x, end - size)) // 3**(end - size)


def carries():
    tests = eligible = 0
    for z in range(1, (3**7 + 1)//2):
        a = support(z)
        for p, sign in product(range(1, 9), (-1, 1)):
            b = support((3**p - sign) * z)
            check(b <= {i + j for i in a for j in (0, 1, p, p+1)}, z, p, sign)
            tests += 1
            for i in a:
                if a.isdisjoint((i-p, i-p-1, i-p-2)):
                    check(not b.isdisjoint((i, i-1, i-2)), z, p, sign, i)
                    eligible += 1
    print("Products", tests, "eligible digits", eligible)


def greedy(c, s):
    starts = []
    for a in c:
        if not starts or a - starts[-1] > s:
            starts.append(a)
    return starts


def samples():
    """对短字逐一比对删格、截顶和最粗可取半径。"""
    tests = targets = 0
    for mask in range(1, 2**10):
        for width in (2, 3, 4):
            cells = [tuple(i for i in range(a, min(a + width, 10)) if mask >> i & 1)
                     for a in range(0, 10, width)]
            for h in (1, 2):
                last = {}
                for s in range(width + 1):
                    centers = [greedy(c, s) for c in cells]
                    ranks = [len(c) for c in centers]
                    total = sum(sorted(ranks, reverse=True)[h:])
                    direct = min(sum(v for i, v in enumerate(ranks) if i not in skip)
                                 for skip in combinations(range(len(cells)), h))
                    check(total == direct, cells, h, s)
                    tests += 1
                    k = 1
                    while k <= total:
                        cap = (k + h - 1)//h
                        picked = [a for c in centers for a in c[:cap]][:k]
                        check(len(picked) == k, centers, cap, k)
                        last[k] = s, picked
                        k *= 2
                for k, (radius, picked) in last.items():
                    for a, b in combinations(picked, 2):
                        check(a//width != b//width or b-a > radius, a, b)
                    if radius < width:
                        higher = sorted(len(greedy(c, radius+1)) for c in cells)
                        check(sum(higher[:-h]) < k, width, k, h, radius)
                    targets += 1
    print("Deletion ranks", tests, "largest radii", targets)


def periods():
    """长重复块，正负两种平移符号，含非平凡的交叉相乘。"""
    tests = zero_cuts = 0
    for g, sign, c in product((8, 10, 17, 32), (1, -1), (1, -1, 4, -10)):
        base = 3**g
        den = base - sign
        check((base**64 - 1) % den == 0, g, sign)
        u = c * ((base**64 - 1) // den)**2
        for v, (j, k) in product(range(1, 5), ((3, 5), (5, 7), (5, 5))):
            p, q = j*g, k*g
            helpers = (3*g, 5*g, 7*g)
            check(gcd(*helpers) == g and sign**j == sign**k == sign, g)
            dp, dq = 3**p - sign, 3**q - sign
            a, b = dp*u, dq*u*(2**v)
            check(dq*a*(2**v) == dp*b, p, q)
            for z in (a, b):
                for h in helpers:
                    mixed = (3**h - sign)*z
                    check(block(mixed, 48*g, 30*g) == 0, v, g, h, c)
                seq = list(digits(block(z, 46*g, 25*g)))
                seq.extend([0]*(25*g - len(seq)))
                check(any(seq) and all(y == sign*x for x, y in zip(seq, seq[g:])),
                      "period", v, sign, p, q)
            for end in (35*g, 36*g):
                a1, b1 = block(a, end, g), block(b, end, g)
                for z, d in ((a, q), (b, p)):
                    w = 3**d - sign
                    check(low(w*z, end) == w*low(z, end) - 3**end*block(z, end, d),
                          "carry into cut", g, d, end)
                    check(block(z, end, d) ==
                          sum(3**(h*g)*sign**(d//g-1-h) for h in range(d//g))
                          * block(z, end, g), d, g, end)
                check(low(dp*b, end) == 2**v * low(dq*a, end), "cross", g)
                check((j*b1 - 2**v*k*a1) % den == 0, "congruence", a1, b1)
                check(a1 and j*b1 == 2**v*k*a1, "exact", v, p, q, a1, b1)
                if 2*max(abs(a1), abs(b1)) < 3**(g-1):
                    check(low(a1, g-1) == a1 and low(b1, g-1) == b1, end)
                    zero_cuts += 1
                tests += 1
    print("Period comparisons", tests, "with a joint top zero", zero_cuts)


if __name__ == "__main__":
    carries()
    samples()
    periods()
    print("All finite checks passed.")
