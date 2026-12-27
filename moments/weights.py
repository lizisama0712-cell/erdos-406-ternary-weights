"""用三角积分的显式公式和余项估计生成分组的 Fourier 系数上界。"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

from rigor import PI, S, cosine, require


def ceil(n, d=1):
    return -((-n)//d)


def scalar():
    """用余弦级数的两个相邻截断同时验证上界和下界。"""
    g = [F(1), F(-50211113, 10**8), F(5986884, 10**8),
         F(-346647, 10**8), F(11759, 10**8)]

    def coefficients(lam, angle, degree):
        size = len(g) + degree
        p = [(-1)**j*angle**(2*j)/factorial(2*j) for j in range(degree+1)]
        b = [F(0)]*size
        for i, u in enumerate(g):
            for j, v in enumerate(p):
                b[i+j] += u*v/9**(i+j)
        cs = []
        for i, v in enumerate(g+[F(0)]*degree):
            t = b[i]+2*sum(comb(2*j, 2*i)*b[j] for j in range(i, size))
            cs.append((lam*v-F(2, 3)*t)/4**i)
        return cs

    lo, hi = F(31415926, 10**7), F(31415927, 10**7)
    require(lo*S < PI < PI+1 < hi*S, "pi for scalar")
    cs = coefficients(F(129663, 10**5), lo, 6)
    require(cs[0] > F(4, 10**7) and sum(map(abs, cs[1:])) < F(1, 10**7),
            "scalar upper bound")
    print("scalar upper coefficients in 1e-13", *(int(y*10**13) for y in cs))
    ds = coefficients(F(1296629, 10**6), hi, 7)
    print("scalar lower coefficients in 1e-13", *(int(y*10**13) for y in ds))
    require(ds[0] < -F(4, 10**7) and sum(map(abs, ds[1:])) < F(2, 10**7),
            "scalar lower bound")


def clean(h):
    xs = [0]
    for i in range(h):
        xs += [a+3**i for a in xs]
    return xs


def sign_table(h):
    j = 3**(h-1)
    return [(-1)**sum((2*i*3**k+j)//(2*j) for k in range(h))
            for i in range(j+1)]


def trig_bounds(h):
    """b(t/2) 的上下界，以 S 缩放。参数 t 只需考虑模 4J。"""
    j = 3**(h-1)
    signs = sign_table(h)
    dif = [x-y for x, y in zip(signs, signs[1:])]
    err = 2*sum(map(abs, dif))
    mean = signs[0]+signs[-1]+2*sum(signs[1:-1])
    c = S*mean//(2*j), ceil(S*mean, 2*j)
    table = []
    for t in range(4*j):
        # sin(pi*t*(2i+1)/(2J)) 化为余弦。cosine 的误差上界为 2/S。
        v = sum(d*cosine(j-t*(2*i+1), 2*j) for i, d in enumerate(dif) if d)
        lo = min((v-err)*S//(2*p) for p in (PI, PI+1))
        hi = max(ceil((v+err)*S, 2*p) for p in (PI, PI+1))
        table.append((lo, hi))
    return table, c


@lru_cache(maxsize=8)
def fourier(h, limit=64):
    """返回 p(0),...,p(Q-1) 的上界，缩放 S。系数取绝对值后再按同余类聚合。"""
    require(h in (4, 5, 6) and limit >= 1, "block size")
    q = 3**h
    exps = [2*x-(q-1)//2 for x in clean(h)]
    table, c = trig_bounds(h)

    def one(k):
        vectors = [(a, *table[(a-2*k) % len(table)]) for a in exps]
        # 利用 D_1 和 D_2 估计两侧对称尾项。
        lo = sum(min(a*u, a*v) for a, u, v in vectors)
        hi = sum(max(a*u, a*v) for a, u, v in vectors)
        d1 = F(max(-lo, hi), 2)
        d2 = F(sum(a*a*max(-u, v) for a, u, v in vectors), 4)
        r = limit-F(1, 2)
        tail = 2*d1/(q*q*r)+d2/(q**3*r*r*(1-F(1, 4*limit+2)))
        bound = ceil(tail)
        for t in range(-limit, limit+1):
            n = k+t*q
            low, high = 0, 0
            # 公因子 (-1)^t 不改变绝对值。只有 t=0 可能产生零频率。
            for a, x, y in vectors:
                den = a-2*n
                if den > 0:
                    low += (2*x)//den
                    high += ceil(2*y, den)
                elif den < 0:
                    low += (2*y)//den
                    high += ceil(2*x, den)
                else:
                    require(t == 0, "central term")
                    low += c[0]
                    high += c[1]
            require(low <= high, "Fourier interval")
            bound += max(-low, high)
        return bound

    positive = [one(k) for k in range(q//2+1)]
    return positive + positive[:0:-1]


if __name__ == "__main__":
    from rigor import constants
    constants()
    scalar()
    for length in [4, 5, 6]:
        u = fourier(length)
        print("h, coefficient at zero and sum in 1e-15", length, u[0], sum(u))
