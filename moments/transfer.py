"""四个有限转移检验。Python 大整数负责卷积、根号和全部最终比较。"""
from fractions import Fraction as F
from functools import lru_cache
import sys

from rigor import COEF, DATA, H, Q, S, constants, cosine, require
from weights import ceil, clean, fourier

# 余弦和输入权上界用 S，插值表用 POT，6/5 次方用 FIX。
POT = 10**9
FIX = 10**10
RATE = 10**10
SIZES = dict(RA=4, RB=5, TA=6, TB=6)
MESH = dict(RA=128, RB=128, TA=256, TB=256)


def root_up(n, d, k):
    """返回最小非负整数 z，使 z**k*d >= n。直接用整数比较确认。"""
    require(n >= 0 and d > 0 and k > 0, "root")
    if n == 0:
        return 0
    if n <= d:
        return 1
    target = (n-1)//d
    a = 1 << ceil(target.bit_length(), k)
    while True:
        b = ((k-1)*a+target//a**(k-1))//k
        if b >= a:
            break
        a = b
    require(a**k*d < n <= (a+1)**k*d, "root upper")
    return a+1


def raised(n):
    return root_up(n**6 * FIX**5, S**6, 5)


def alphabets(case):
    h = SIZES[case]
    q = 3**h
    if case == "RA":
        p = [0]*q
        for u in clean(h):
            p[u] = S
        return p
    if case == "TA":
        p = [0]*q
        require(S % (2*COEF) == 0 and q == Q, "denominator")
        for i, v in enumerate(DATA["v"]):
            a = abs(v)*(S//(2*COEF))
            p[i % q] += a
            p[-i % q] += a
        return p
    return fourier(h)


def potential(case, mesh):
    """表列前半个周期。均匀细分时上取整到 10^-9，再按折线精确定义。"""
    vals = DATA["knots"][case]
    require(len(vals) == 33 and mesh % 64 == 0, "knots")
    require(all(type(x) is int for x in vals), "integer knots")
    g = []
    for i in range(mesh+1):
        j, rem = divmod(64*min(i, mesh-i), mesh)
        g.append(ceil((mesh-rem)*vals[j]+rem*vals[min(j+1, 32)], mesh))
    require(min(g) >= 8*POT//10 and max(g) <= 11*POT//10, "positive")
    require(max(abs(y-x) for x, y in zip(g, g[1:]))*mesh <= POT, "slope")
    return g


def derivative(case):
    """自变量为父状态。在网格内对未取绝对值的函数用二阶导数界。"""
    h = SIZES[case]
    q = 3**h
    pi = F(22, 7)
    if case != "TB":
        return 2**h*(F(11, 10)*(pi/2)**2+pi/q)
    one = sum(j*abs(v) for j, v in enumerate(DATA["v"]))
    two = sum(j*j*abs(v) for j, v in enumerate(DATA["v"]))
    return (F(11, 10)*(2*pi)**2*two+4*pi*one)/(q*q*COEF)


def samples(case, mesh, parents):
    h = SIZES[case]
    q = 3**h
    correction = ceil(S*derivative(case)/(8*mesh**2))
    m = mesh*q
    if case == "TB":
        ca = [cosine(2*k, m) for k in range(m)]
        freqs = [(i, abs(v)) for i, v in enumerate(DATA["v"]) if v]
        error = 2*sum(t for _, t in freqs)

        @lru_cache(maxsize=None)
        def polynomial(j):
            z = sum(t*ca[(j*i) % m] for i, t in freqs)
            return ceil(abs(z)+error, COEF)

        def envelope(j):
            return polynomial(min(j, m-j))
    else:
        factors = [mesh*3**i for i in range(1, h+1)]

        def envelope(j):
            z = 2**h
            for t in factors:
                z *= abs(cosine(j, t))+2
            return ceil(z, S**(h-1))

    def point(j):
        i, rem = divmod(j, q)
        child = (q-rem)*parents[i]+rem*parents[min(i+1, mesh)]
        return ceil(envelope(j)*child, q*POT)+correction

    # x 与 1-x 互换对应 j -> -1-j，且可把斜率取负。
    return [[raised(point(i+y*mesh)) for y in range(q)]
            for i in range(mesh//2+1)]


def pack(weights, width):
    return int.from_bytes(b"".join(a.to_bytes(width, "little") for a in weights),
                          "little")


def unpack_fold(product, shift, mask, width):
    packed = (product & mask)+(product >> shift)
    digits = packed.to_bytes(shift//8, "little")
    return [int.from_bytes(digits[i:i+width], "little")
            for i in range(0, len(digits), width)]


def calculate(case, mesh=None, selected=None):
    q = 3**SIZES[case]
    mesh = mesh or MESH[case]
    parents = potential(case, mesh)
    p = list(map(raised, alphabets(case)))
    table = samples(case, mesh, parents)
    slopes = [v for v in range(1, q//2+1) if v % 3]
    if selected is not None:
        slopes = [v for v in slopes if v in selected]
    require(case == "RA" or p[1:] == p[:0:-1], "symmetry")
    if case == "RA":
        require(p == [p[((q-1)//2-a) % q] for a in range(q)], "clean")
    # 每一位的线性或环形卷积都严格小于 256**width，位之间不会产生进位。
    bound = sum(p)*max(map(max, table))
    width = ceil(bound.bit_length(), 8)
    require(0 < bound < 256**width, "width")
    shift = 8*width*q
    mask = (1 << shift)-1
    columns = [pack(row, width) for row in table]
    top, bot, where = 0, 1, None
    for v in slopes:
        coeffs = [0]*q
        for a, val in enumerate(p):
            coeffs[-v*a % q] = val
        column = pack(coeffs, width)
        for i, z in enumerate(columns):
            row = unpack_fold(column*z, shift, mask, width)
            if v in (1, q//2) and i in (0, mesh//2):
                for j in (0, 1, q//3, q-1):
                    direct = sum(w*table[i][(j+v*a) % q] for a, w in enumerate(p))
                    require(direct == row[j], ("rotation", v, i, j))
            num = sum(y**5 for y in row)
            den = parents[i]**6
            if num*bot > den*top:
                top, bot, where = num, den, (v, i)
    require(where is not None, "empty")
    a = top*POT**6
    b = bot*q*FIX**10
    power = 6*SIZES[case]
    result = root_up(a*RATE**power, b, power)
    print("transfer", case, mesh, len(slopes), width, *where, result, a, b,
          flush=True)
    return result


if __name__ == "__main__":
    constants()
    for name in sys.argv[1:] or SIZES:
        print("start", name, flush=True)
        calculate(name)
