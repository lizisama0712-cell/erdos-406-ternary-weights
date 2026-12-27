"""第十篇的三位块检验。只用 Python 标准库和第九篇的整数初等函数。"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "moments"))
from rigor import PI, S, constants, cosine, require
from weights import ceil
from transfer import FIX, pack, root_up, unpack_fold
from exponents import log3


DATA = json.loads((HERE / "progressions.json").read_text(encoding="ascii"))
SCALE = DATA["scale"]
COEFFICIENTS = DATA["majorants"]
H, Q, MESH = 3, 27, 64
RATE = 10**10
P = F(1601, 1000)
REGULAR = (F("2.593261"), F("2.62198"), F("3.2"))
VARIABLE = (F("2.693"), F("2.776"), F("3.265"))
FOURTH = F("2.821")


def letters(mask):
    return [3**j * (1 + ((mask >> j) & 1)) for j in range(H)]


def words(mask):
    c = [0]
    for a in letters(mask):
        c += [u+a for u in c]
    return c


def trees(mesh=192):
    """折线势在子节点仍是线性的。先把余弦的区间放宽，再扣除二阶余项。"""
    den = 10**5
    gs = DATA["potentials"]
    require(mesh % 48 == 0 and len(gs) == 2, "tree mesh")
    for g in gs:
        require(len(g) == 25 and min(g) >= den and max(g)*10 <= 13*den,
                "tree knots")
        require(all(48*abs(x-y)*10 <= 17*den for x, y in zip(g, g[1:])),
                "tree derivative")

    def pot(a, k):
        n = 3*mesh
        k %= n
        i, r = divmod(48*min(k, n-k), n)
        g = gs[a-1]
        return (n-r)*g[i]+r*g[min(i+1, 24)]

    best = F(0)
    for a in (1, 2):
        for i in range(mesh//2+1):
            p = pot(a, 3*i)
            for b in (1, 2):
                row = []
                for j in range(3):
                    k = i+mesh*j
                    w = 2*(abs(cosine(a*k, 3*mesh))+2)
                    row.append(w*pot(b, k))
                loss = F(34*den*3*mesh, 8*mesh**2)
                best = max(best, (F(sum(row)-min(row), S)+loss)/p)
    require(best < VARIABLE[2], "tree rate")
    print("two children at 1e-10", ceil(best*RATE))


def envelope(mesh=16384):
    """V 同时控制带符号乘积及其相反数。区间内部用线性插值余项。"""
    require(len(COEFFICIENTS) == 9 and SCALE == 10**8, "majorant format")
    trigs = [cosine(k, mesh) for k in range(2*mesh)]
    for idx, v in enumerate(COEFFICIENTS):
        block = idx if idx < 8 else 5
        require(len(v) == Q and all(type(z) is int for z in v), "polynomial")
        mass = sum(map(abs, v))
        require(mass < 9*SCALE, "coefficient sum")
        require(F(22, 7)**2*(52**2*9 + 8*26**2) < 300000, "derivative")
        loss = ceil(300000*S, 8*mesh**2)
        vs = [(2*j, x) for j, x in enumerate(v) if x]
        a, b, c = letters(block)
        gap = S
        for i in range(mesh//2+1):
            num = sum(x*trigs[j*i % (2*mesh)] for j, x in vs)
            lower = (num-2*mass)//SCALE
            prod = 8
            for j in (a, b, c):
                prod *= abs(trigs[j*i % (2*mesh)])+2
            gap = min(gap, lower-ceil(prod, S*S)-loss)
        require(gap > 0, ("envelope", idx, gap))
        print("envelope", idx, "gap at 1e-15", gap, flush=True)


def integrals(mask):
    """在 36 个等长开区间上判号。b(t/2) 的周期为 72。"""
    factors = letters(mask)
    sign = [(-1)**sum(((2*j+1)*a + 36)//72 for a in factors)
            for j in range(36)]
    diffs = [(j, sign[j-1]-sign[j]) for j in range(1, 36)
             if sign[j-1] != sign[j]]
    err = 2*sum(abs(d) for j, d in diffs)
    c = S*sum(sign)//36, ceil(S*sum(sign), 36)
    table = []
    for t in range(72):
        num = sum(d*cosine(18-j*t, 36) for j, d in diffs)
        lo = min((num-err)*S//(2*p) for p in (PI, PI+1))
        hi = max(ceil((num+err)*S, 2*p) for p in (PI, PI+1))
        table.append((lo, hi))
    return table, c


@lru_cache(maxsize=8)
def grouped(mask, limit=256):
    """不同于全 1 情形，这里的分子随外层移位按模 4 循环。"""
    c = words(mask)
    exps = [2*j-c[-1] for j in c]
    table, const = integrals(mask)

    def residue(k):
        a1 = a2 = 0
        rows = []
        for s in range(4):
            row = [(a, *table[(a-2*(k+s*Q)) % 72]) for a in exps]
            rows.append(row)
            lo = sum(min(a*x, a*y) for a, x, y in row)
            hi = sum(max(a*x, a*y) for a, x, y in row)
            require(sum(u for a, u, v in row) <= 0 <=
                    sum(v for a, u, v in row), "tail cancellation")
            a1 = max(a1, -lo, hi)
            a2 = max(a2, sum(a*a*max(-u, v) for a, u, v in row))
        r = limit-F(1, 2)
        bound = ceil(a1/(Q*Q*r)+a2/(4*Q**3*r*r*(1-F(1, 2*limit+1))))
        for j in range(-limit, limit+1):
            low = high = 0
            n = k+j*Q
            for a, x, y in rows[j % 4]:
                t = a-2*n
                if t > 0:
                    low += 2*x//t
                    high += ceil(2*y, t)
                elif t < 0:
                    low += 2*y//t
                    high += ceil(2*x, t)
                else:
                    low += const[0]
                    high += const[1]
            require(low <= high, "Fourier interval")
            bound += max(-low, high)
        return bound

    weights = [residue(k) for k in range(14)]
    return weights+weights[:0:-1]


# 依次给出内指数分子、分母与外指数。RA 和 RB 用最初两种几何平均。
POWERS = {"RA": (6, 5, 6), "RB": (6, 5, 6), "RC": (3, 2, 9),
          "T3": (1, 1, 3), "T4": (1, 1, 4)}


def up(x, a, b):
    return root_up(x**a * FIX**b, S**a, b)


def input_weights(test, idx):
    if test == "RA":
        return [S if k in words(idx) else 0 for k in range(Q)]
    if test in ("RB", "RC"):
        return grouped(idx)
    v = COEFFICIENTS[8 if idx == 5 and test == "T4" else idx]
    out = [0]*Q
    for k, y in enumerate(v):
        val = abs(y)*(S//(2*SCALE))
        out[k] += val
        out[-k % Q] += val
    return out


@lru_cache(maxsize=64)
def column_table(idx, a, b):
    # 保留未取绝对值的光滑乘积，插值以后再用绝对值上界。
    m = MESH*Q
    err = ceil(S*F(22, 7)**2*26**2, (Q*MESH)**2)

    def point(x):
        t = 8
        for j in letters(idx):
            t *= abs(cosine(j*x, m))+2
        return up(ceil(t, S*S)+err, a, b)

    return [[point(i+MESH*y) for y in range(Q)] for i in range(MESH//2+1)]


def maximum(test, first, second):
    a, b, outer = POWERS[test]
    power = b*outer//a
    p = [up(x, a, b) for x in input_weights(test, first)]
    table = column_table(second, a, b)
    bound = sum(p)*max(map(max, table))
    width = ceil(bound.bit_length(), 8)
    require(0 < bound < 256**width, "packing")
    shift = 8*width*Q
    bitmask = (1 << shift)-1
    columns = [pack(row, width) for row in table]
    best, where = 0, None
    for v in range(1, Q//2+1):
        if v % 3 == 0:
            continue
        kernel = [0]*Q
        for k, y in enumerate(p):
            kernel[-v*k % Q] = y
        base = pack(kernel, width)
        for i, column in enumerate(columns):
            row = unpack_fold(base*column, shift, bitmask, width)
            if i in (0, MESH//2) and v in (1, 13):
                for j in (0, 1, 26):
                    z = sum(x*table[i][(j+v*k) % Q] for k, x in enumerate(p))
                    require(z == row[j], "direct rotation")
            val = sum(x**power for x in row)
            if val > best:
                best, where = val, (v, i)
    require(where is not None, "no rows")
    exp = outer*H
    rate = root_up(best*RATE**exp, Q*FIX**(2*power), exp)
    return rate, first, second, *where


def tests(compact=False):
    ordinary = maximum("RC", 0, 0)
    print("fixed", "RC", *ordinary, flush=True)
    require(ordinary[0] < F("2.58")*RATE, "regular prefix")
    if compact:
        return
    results = {}
    for test in POWERS:
        choices = [maximum(test, i, j) for i in range(8) for j in range(8)]
        best = max(choices)
        results[test] = F(best[0], RATE)
        print("variable", test, *best, flush=True)
    u, t, a = VARIABLE
    require(results["RA"]*results["RB"] < u*u, "difference")
    require(results["RC"] < u, "prefix")
    for name, limit in (("T3", t), ("T4", FOURTH)):
        require(results[name] < limit, name)
        for idx in range(8):
            weights = input_weights(name, idx)
            require(2**3*weights[0] < S*limit**3, "constant term")
    rows = 8*8*9*(MESH//2+1)
    print("PASS", 5*rows, "rotation sums and 297 fixed-prefix checks")


def logarithmic_sum(terms):
    """每一项只取使总和最大的端点。底数是 3。"""
    return sum(power*log3(x)[int(power > 0)] for x, power in terms)


def exponents():
    require(6**3*22 < P**18, "scalar prefix")
    for case, rates in enumerate((REGULAR, VARIABLE)):
        u, t, a = rates
        if case == 0:
            lam = F("1.296630")
            s, eta, beta = F(".240961"), F(".18"), F(".52")
            small, large = F(".541999"), F(".541065")
            m, b = 2, t
            arg1 = [(2*lam, F(1, 3))]
            arg2 = [(2, F(2, 6)), (3, F(1, 6))]
            require(F("2.58") < u and 2*lam < u, "fixed input")
            require(1+eta < 5*s, "two-sided endpoint")
        else:
            s, eta, beta = F(".198"), F(".08"), F(".45")
            small, large = F(".557854"), F(".557719")
            m, b = 3, FOURTH
            arg1 = [(2, F(1, 2))]
            arg2 = [(2, F(1, 4)), (3, F(1, 4))]
            require(F(8, 3) < u, "variable input")
            require(1 > 5*s, "three-block endpoint")
        require(0 < eta < s < F(1, 3) and 1/(F(m)) < beta < F(1, m-1),
                "window sizes")
        require(2*P > u and 3*u*t > 16 and 3*u*t**2 > 16*a, "layers")
        small_values = []
        for z in (0, eta):
            p = (1+z-s)/2
            q = max(0, p-2*s)
            terms = [(2*P/u, z), (3*u/4, s),
                     (t, p-q), (a, q), (4, -p)]
            small_values.append(logarithmic_sum(terms))
        require(max(small_values) < -F(1, 10**7 if case == 0 else 1600),
                "small-depth saving")
        # h/n 的两段线性函数在 0、1/m、beta 三个端点取值。
        large_values = []
        for x in (0, F(1, m), beta):
            l = min(x, 1-(m-1)*x)
            r = 1-(m-1)*x-l
            terms = [(F(3, 2), x), (b, 1-r), (a, r), (4, -1)]
            terms += [(v, w*(x-l)) for v, w in arg1]
            terms += [(v, w*l) for v, w in arg2]
            large_values.append(logarithmic_sum(terms))
        require(max(large_values) < -F(1, 50000 if case == 0 else 2000),
                "large-depth saving")
        alpha = log3(2)[1]
        n0 = alpha-(1-alpha)*s
        n1 = alpha-(1-alpha)*beta*min(F(1, 2), (1+eta)/(2+beta))
        n2 = alpha-(1-alpha)*beta/2
        require(n0 < small and n1 < large, "count rates")
        require(n2 < (F(".534972") if case == 0 else F(".547889")), "deep")
        print("case", case, "log and count bounds at 1e-12",
              *(ceil(x*10**12) for x in
                (max(small_values), max(large_values), n0, n1, n2)))


def branches():
    """用实际轨道建反向索引，核对绕回、线性化和每一段的斜率。"""
    from random import Random
    rng = Random(406010)
    rows = checks = wraps = 0
    for length in range(4, 9):
        period = 3**length
        for depth in (1, 3, 7):
            r = depth+length
            for p in range(2, length//2+1):
                d = r-2*p
                high = min(d, p-1)
                q = 3**p
                a = 3**(r-p)
                width = a*a
                for _ in range(4):
                    u = 1+rng.choice((-7, -5, 1, 8))*3**depth
                    x0 = rng.choice((-11, -5, 2, 7))
                    c0 = rng.randint(-10**7, 10**7)
                    w = (pow(u, 3**(length-p), width)-1)//a
                    forward = [(x0*pow(u, i, width)+c0) % width
                               for i in range(period)]
                    inv = {v % (3**r): i for i, v in enumerate(forward)}
                    require(len(inv) == period, "period")
                    base = (x0+c0) % (3**depth)+3**depth*rng.randrange(3**(d-depth))

                    def sample():
                        c = [0]
                        z = 0
                        for j in range(p):
                            b, t = rng.choice(((0, 1), (0, 2), (1, 2)))
                            c += [v+3**j*t for v in c]
                            z += b*3**j
                        return z, c

                    low, xs = sample()
                    top, ys = sample()
                    z = base+low*3**d+top*a-c0
                    v = rng.randrange(high)
                    m = rng.choice((-4, -1, 2, 5, 8))
                    f = m*3**v
                    g = rng.randrange(q)
                    mod = 3**(d+p)

                    def tau(x):
                        return ((g+f*w*x)*pow(w*(z+3**d*x), -1, mod)) % mod

                    for x in xs:
                        zx = z+3**d*x
                        i0 = inv[(zx+c0) % (3**r)]
                        invx = pow(w*zx, -1, q)
                        for j in range(p-v):
                            k = 3**(j+high)
                            require((tau(x+3**j)-tau(x)-f*3**j*pow(z, -1, k)) % k == 0,
                                    "constant slope")
                            checks += 1
                        for y in ys:
                            n = inv[(zx+c0+a*y) % (3**r)]
                            val = invx*y % q
                            index = i0+3**(length-p)*val
                            require(n == index % period, "index")
                            wrap = index//period
                            wraps += wrap
                            t0 = x0*pow(u, i0-wrap*period, width)
                            require((forward[n]-c0-t0*(1+a*w*val)) % width == 0,
                                    "high value")
                            require((t0-zx) % a == 0, "high slope")
                            require(((g+f*w*x)*val-tau(x)*y) % q == 0, "frequency")
                            rows += 1
    require(0 < wraps < rows, "both wrap choices")
    print("PASS", rows, "indices,", wraps, "wraps,", checks, "slopes")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fixed", action="store_true",
                    help="only check the extra bound for a constant gap")
    args = ap.parse_args()
    constants()
    exponents()
    branches()
    if not args.fixed:
        trees()
        envelope()
    tests(args.fixed)


if __name__ == "__main__":
    main()
