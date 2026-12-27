"""第十二篇的有限计数与常数复核。只依赖 Python 标准库。"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from random import Random


def require(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def order(x, base):
    require(x != 0, "zero difference")
    k = 0
    while x % base == 0:
        x //= base
        k += 1
    return k


@lru_cache(maxsize=None)
def root_upper(s, z=F(1)):
    """(1+z)r²+zr^(2s+1)=1 在 (0,1) 的根，以整数二分外包。"""
    require(s >= 1 and z > 0, s, z)
    q = 2**72
    a, b = z.numerator, z.denominator

    def f(t):
        return ((a+b)*t*t-b*q*q)*q**(2*s-1) + a*t**(2*s+1)

    lo, hi = 0, q
    while hi > lo+1:
        mid = (lo+hi)//2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    require(f(lo) <= 0 < f(hi), "bracket")
    return F(hi, q)


@lru_cache(maxsize=None)
def graph_counts(length, distances):
    """用末 m 位的掩码动态规划，按独立集大小汇总。"""
    m = max(distances, default=0)
    bad = sum(1 << (d-1) for d in distances)
    mask = (1 << m)-1
    states = {(0, 0): 1}
    for _ in range(length):
        nxt = Counter()
        for (word, size), count in states.items():
            nxt[word*2 & mask, size] += count
            if not word & bad:
                nxt[(word*2+1) & mask, size+1] += count
        states = nxt
    counts = Counter()
    for (_, size), count in states.items():
        counts[size] += count
    return tuple(counts[i] for i in range(length+1))


def bits_to_number(x, base, alphabet):
    return sum(gap * base**j for j, gap in enumerate(alphabet) if x >> j & 1)


def allowed(n, base, alphabet):
    for u in alphabet:
        n, r = divmod(n, base)
        if r not in (0, u):
            return False
    return True


def graph_examples():
    tests = bound = 0
    for length in range(1, 12):
        gaps = (1,)*length
        # 对给定 x 先计算每一项乘法是否通过，再枚举全部距离集。
        masks = []
        for mask in range(2**length):
            x = bits_to_number(mask, 3, gaps)
            failures = sum(1 << (d-1) for d in range(1, 8)
                           if not allowed(x*(1+3**d), 3, gaps))
            masks.append((failures, mask.bit_count()))
        for selected in range(128):
            ds = tuple(d for d in range(1, 8) if selected >> (d-1) & 1)
            direct = [0]*(length + 1)
            for failure, weight in masks:
                if not selected & failure:
                    direct[weight] += 1
            counts = graph_counts(length, ds)
            require(tuple(direct) == counts, "sharp example", length, ds)
            tests += 1
            if not ds:
                continue
            for z in (F(1, 3), F(1), F(5, 2)):
                value = sum(v*z**i for i, v in enumerate(counts))
                require(value*root_upper(len(ds), z)**(length+max(ds)) <= 1,
                        "independence polynomial", z, length, ds)
                bound += 1
    print("Sharp graph examples", tests, "weighted bounds", bound)


def affine_examples():
    rng = Random(40612)
    tests = prefixes = large = nonempty = 0
    for base in (3, 4, 5, 6, 7, 9):
        units = [a for a in range(1, base) if gcd(a, base) == 1]
        length = 7
        mod = base**length
        for n in range(112):
            gaps = tuple(rng.choice(units) for _ in range(length))
            words = [bits_to_number(i, base, gaps) for i in range(2**length)]
            index = set(words)
            anchor = rng.choice(words)
            if n % 4 == 0:
                slopes = [1 + base*i for i in range(8)]
            elif n % 4 == 1:
                slopes = [1, 1+base, 1+base**2, 1+base+base**2]
            else:
                slopes = [1]+[1 + base*i for i in
                              rng.sample(range(1, base**4), 1 + n % 6)]
            intercepts = [0] + [rng.choice(words) - anchor*k for k in slopes[1:]]
            # 交替反射若干输出，实际计算时用负斜率。
            pairs = [(k, c) if (i+n) % 3 or i == 0 else (-k, words[-1]-c)
                     for i, (k, c) in enumerate(zip(slopes, intercepts))]
            good = [x for x in words if all((k*x+c) % mod in index for k, c in pairs)]
            require(anchor in good, "planted residue")
            ds = tuple(sorted({order(a-b, base) for a, b in combinations(slopes, 2)}))
            m, size = max(ds), len(slopes)
            tests += 1
            nonempty += len(good) > 1
            for prefix in range(length+1):
                groups = Counter(x % base**prefix for x in good)
                depth = length-prefix
                cap = sum(graph_counts(depth, ds))
                rho = root_upper(size-1)
                for count in groups.values():
                    require(count <= cap, "prefix graph", base, n, prefix)
                    require(count*rho**(depth-m) <= 2**m if depth > m else
                            count <= 2**depth, "prefix entropy", base, n, prefix)
                    if size > len(ds)+2:
                        require(count**2 <= 2**(depth+m), "few levels", base, n, prefix)
                        large += 1
                    prefixes += 1
    print("Affine families", tests, "multiple solutions", nonempty,
          "prefixes", prefixes, "few-level tests", large)


def exponents():
    tests = successes = 0
    for step, m, pattern in product(
            (1, 2, 6, 12, 27, 108, 2*3**31), (1, 3, 16, 97, 291),
            ((0, 2), (0, 6), (1, 4, 9), (0, 2, 8), (0, 2, 8, 18, 20, 24, 26, 42))):
        r = 2 if step % 2 else 1
        k = 1 + order(step, 3)
        ds = tuple(sorted({1 + order(i-j, 3) for i, j in combinations(pattern, 2)}))
        for first in range(min(m, r)):
            indices = list(range(first, m, r))
            length = 0
            while 3**length < len(indices):
                length += 1
            mod = 3**(length+k)
            for offset in (0, 1, -19):
                gaps = tuple(1 + ((i+abs(offset)) % 2 if offset else 0)
                             for i in range(length))
                good = sum(all(allowed((pow(2, j*step+a, mod)+offset*a)//3**k,
                                       3, gaps) for a in pattern) for j in indices)
                require(good <= sum(graph_counts(length, ds)), "pattern", first)
                tests += 1
                successes += good
    sample = [n for n in range(54) if allowed(2**n, 3, (1,)*4)]
    require(sample == [0, 2, 8, 18, 20, 24, 26, 42], "section 20")
    print("Progression classes", tests, "passing indices", successes)


def scalar():
    c, theta = F(13, 5), F(8, 13)
    require((c-1)*theta == c*theta**2 == F(64, 65), "tree constants")
    require(1/(c*(c-1)) == F(25, 104) > theta**3, "tree sizes")
    # 验证 (1+sqrt(2))^10 < 2^13。
    a, b = 1, 0
    for _ in range(10):
        a, b = a+2*b, a+b
    require(2**13 > a and (2**13-a)**2 > 2*b*b, "linear entropy")
    x = F(1441, 1000)
    require(x**9-2*x**7 < 1 and (x-1)**4*x**9 > 1, "five leaves")
    # k=3 的三次等式蕴含七次等式，取余时以 x²+1 替换 x³。
    poly = [-1, 0, 0, 0, 0, -2, 0, 1]
    for j in range(7, 2, -1):
        poly[j-1] += poly[j]
        poly[j-3] += poly[j]
    require(poly[:3] == [0]*3, "four leaves")
    print("Scalar inequalities and cubic identity passed.")


if __name__ == "__main__":
    scalar()
    graph_examples()
    affine_examples()
    exponents()
    print("All finite checks passed.")
