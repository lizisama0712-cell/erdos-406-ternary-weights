"""第八篇的有限例子和常数复核。一般定理不以这些运算为前提。"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, isqrt


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


@lru_cache(maxsize=25000)
def support(x):
    """从低位向高位返回平衡三进制支集。"""
    z, i, pos = abs(x), 0, []
    while z:
        z, r = divmod(z + 1, 3)
        if r != 1:
            pos.append(i)
        i += 1
    return tuple(pos)


def greedy(a, s):
    starts = []
    for x in a:
        if not starts or x - starts[-1] > s:
            starts.append(x)
    return starts


def rank(x, s):
    return len(greedy(support(x), s))


def brute(a, s):
    for i in range(len(a), 0, -1):
        for b in combinations(a, i):
            if all(y - x > s for x, y in zip(b, b[1:])):
                return i
    return 0


def make_list(u, v, size, c):
    """式 (13) 的有限列表。"""
    a, b = support(u), set(support(v))
    require(bool(a and b), "nonzero input")
    groups = {}
    for s in range(a[-1] - a[0]):
        centers = greedy(a, s)
        m = 1 << (len(centers).bit_length()-1)
        require(m >= 2, "range")
        groups[m] = centers[:m]
    bad = {a[0] - k - j for k in b for j in range(c+1)}
    for m, centers in groups.items():
        counts = {}
        for z in centers:
            for t in {z-k-j for k in b for j in range(c+1)}:
                counts[t] = counts.get(t, 0) + 1
        bad.update(t for t, n in counts.items() if 2*size*n >= m)
    require(len(bad) <= (c+1)*len(b)*(1+2*size*(len(a).bit_length()-1)),
            "list size")
    return bad


def examples():
    sets = masks = 0
    for n in range(256):
        a = tuple(i for i in range(8) if n >> i & 1)
        for s in range(9):
            require(len(greedy(a, s)) == brute(a, s), (a, s))
            sets += 1
    for n in range(1, 81):
        for a, b, p in product((-5, -2, 1, 4), (1, 2, 5), (1, 3, 8)):
            for r in (1, 2, 3, 5):
                u, v = a * 2**n, -b * 2**n
                y = 3**p * u + v
                require(rank(y, r) <= 2*(rank(u, r)+rank(v, r)), "sum")
                masks += 1
    print("Greedy packings", sets, "shifted sums", masks)

    tests = qualified = 0
    for u, v in product(range(1, 41), repeat=2):
        bad = make_list(u, v, 2, 2)
        for t in range(-6, 7):
            for sign in (1, -1):
                y = u*3**max(0, -t) + sign*v*3**max(0, t)
                tests += 1
                if t in bad:
                    continue
                qualified += 1
                require(y and all(rank(u, s) <= 16*rank(y, s)
                                  for s in range(5)), "list test")
    print("Ordered displacements", tests, "outside list", qualified)


def long_words():
    # 移位恰好一个周期时，等差数列的内部会完全抵消。
    tests = detected = off = 0
    for step in (5, 8, 12):
        z = (3**(step*128)-1)//(3**step-1)
        bad = make_list(z, z, 2, 2)
        for p in range(1, 4*step+1):
            y = (3**p - 1)*z
            for s in range(2*step+1):
                tests += 1
                if rank(z, s) > 16*rank(y, s):
                    require(p in bad, "missed cancellation")
                    detected += 1
                if p not in bad:
                    off += 1
    require(detected > 0 and off > 0, "nontrivial cuts")
    print("Long sums", tests, "large losses", detected, "outside list", off)


def scalar_checks():
    cases = 0
    for w in (1, 2, 3, 4):
        for z in range(1, 250):
            a = set(support(z))
            anchors = {i for i in a if not any(0 < i-j <= w+1 for j in a)}
            area = {j for i in a for j in range(i, i+w+2)}
            for b in range(1, 3**w+1):
                u = set(support(b*z))
                require(u <= area, "locality")
                if b % 3:
                    require(anchors <= u, "preserved positions")
                require(rank(b*z, w) <= 8*rank(z, w), "scalar")
                cases += 1
    print("Scalar products", cases)


def minors():
    """稀疏乘法矩阵选行，逐项检验非对角项的严格权重不等式。"""
    levels = (-5, -2, 0, 1, 4, 7)
    checked = off = 0
    for a, b in product(range(1, 5), repeat=2):
        for h, k in product(combinations(levels, a), combinations(levels, b)):
            perms = list(permutations(k))
            require(len(perms) == factorial(b), "permutations")
            for ix in combinations_with_replacement(h, b):
                t = tuple(i+j for i, j in zip(ix, k))
                require(all(y > x for x, y in zip(t, t[1:])), "sorted rows")
                weight = sum(x*x for x in ix)
                checked += 1
                for cols in perms[1:]:
                    dif = [x-y for x, y in zip(t, cols)]
                    if all(z in h for z in dif):
                        require(sum(z*z for z in dif) > weight, "minor")
                        off += 1
    print("Selected minors", checked, "nonzero off-diagonal terms", off)


def charges():
    """两组显式参数。只用整数和有理数对 (10) 的三项分别取上界。"""
    # beta=5/2, theta=3/4.  j^(-9/8) 的尾和不超过 8 (J-1)^(-1/8)。
    for c in (1, 64_000_000):
        rho = 1 << (8*(3*c)**2).bit_length()
        a = 8*rho
        j = 2**2048
        b = j*j
        require(b > a and F(2, b*b)+F(2, b) < F(1, 1000), "B")
        require(F((3*c)**2, rho) < F(1, 8), "first")
        # (2c)^(5/2) <= (2c)^3.  J-1 >= 2^2040。
        tail = 5*a*(2*c)**3 * (F(1, j*j) + F(8, 2**255))
        require(tail < F(1, 8), "tail")
        # 20+4*j^(3/4)*(37+3*log2(j)/4)<j 从 j=J 起单调保持。
        require(20 + 4*(37 + 3*2048//4) < 2**512, "large distance")
        require(isqrt(b) == j, "square")
        print("Charge check beta=5/2, LU =", c, "rho =", rho, "sum < 1/4")


if __name__ == "__main__":
    examples()
    long_words()
    scalar_checks()
    minors()
    charges()
    print("PASS. Illustrations only. See the paper for the general proofs.")
