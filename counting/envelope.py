"""用有理数和自适应二分检验连续主函数。仅需 Python 标准库。"""
from fractions import Fraction as F
from functools import lru_cache
import json
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
COEF = 10**12
S = 10**15
PI = 3141592653589793
MODELS = json.loads((ROOT / "majorants.json").read_text(encoding="ascii"))


def require(statement, label):
    if not statement:
        raise ArithmeticError(label)


def atan_interval(m):
    # 12 是 1/239 的充分项数。统一使用 16 对区间端点。
    lo = sum(F((-1)**k, (2*k+1)*m**(2*k+1)) for k in range(32))
    return lo, lo + F(1, 65*m**65)


def constants():
    a, b = atan_interval(5)
    c, d = atan_interval(239)
    require(PI < S*(16*a-4*d) < S*(16*b-4*c) < PI+1, "pi")
    require(F(11, 7)**26/factorial(26) < F(1, 2*S), "cosine")
    require(F(16, 15)*F(1, 16)**11/factorial(11) < F(1, S), "exponential")


# T_24(m/n) 的偶次项，分母为 24! n^24。
FACT = factorial(24)
POLY = [(-1)**j * (FACT // factorial(2*j)) for j in range(13)]


@lru_cache(maxsize=250000)
def quadrant(m, n):
    """返回 cos(pi*m/n) 的近似乘 S。绝对误差至多 2 个单位。"""
    require(0 <= 2*m <= n, "quadrant")
    a2, b2 = (PI*m)**2, (S*n)**2
    v, power = POLY[-1], 1
    for term in reversed(POLY[:-1]):
        power *= b2
        v = v*a2 + term*power
    return (S*v) // (FACT*power)


def cosine(m, n):
    """按 pi 而非 2*pi 计角度。折叠后将二进制网格约到最简。"""
    m %= 2*n
    if m > n:
        m = 2*n-m
    sign = 1
    if 2*m > n:
        m = n-m
        sign = -1
    if not m:
        return sign*S
    while m % 2 == 0 and n % 2 == 0:
        m //= 2
        n //= 2
    return sign*quadrant(m, n)


def derivative_bound(v, g):
    # 对两个光滑函数 V ± F exp(H) 共同给出二阶导数上界。
    pi = F(22, 7)
    v2 = (2*pi)**2 * sum(j*j*abs(x) for j, x in enumerate(v))/COEF

    def bound(order):
        mass = sum(j**order*abs(x) for j, x in enumerate(g, 1))
        return (2*pi)**order*(1+81**order)*mass/COEF

    require(bound(0) < F(1, 17), "potential size")
    p, q = bound(1), bound(2)
    upper = v2 + F(16*16, 15)*((40*pi+p)**2 + q)
    return 1 + upper.numerator//upper.denominator


def exp_upper(t):
    require(abs(t) <= F(1, 16), "exponent range")
    z = F(1)
    for k in range(10, 0, -1):
        z = 1+z*t/k
    return (z*S).__floor__()+2


def lower(v, g, m, n):
    """在 x=m/n 处给出 S*(V-|F|exp(H)) 的整数下界。"""
    ca = [cosine(2*i*m, n) for i in range(max(len(g)+1, len(v)))]
    poly = v[0]*S + sum(c*(ca[i]-2) for i, c in enumerate(v[1:], 1))
    arg = sum(c*(ca[i]-cosine(162*i*m, n))+4*abs(c)
              for i, c in enumerate(g, 1))
    eu = exp_upper(F(arg, COEF*S))
    product = 16
    for k in (1, 3, 9, 27):
        product *= abs(cosine(k*m, n))+2
    return poly//COEF - (product*eu+S**4-1)//S**4


def verify(row):
    v, g = row["v"], row["g"]
    require(len(v) == 41 and all(x >= 0 for x in v), "nonnegative coefficients")
    require(all(type(x) is int for x in v+g), "fixed point data")
    deriv = derivative_bound(v, g)
    least = [S, 0, 1]
    deepest = 0
    checked = 0

    def visit(i, n, left, right):
        nonlocal deepest, checked
        deepest = max(deepest, n)
        loss = (S*deriv+8*n*n-1)//(8*n*n)
        margin = min(left, right)-loss
        if margin > 0:
            checked += 1
            if margin < least[0]:
                least[:] = [margin, i, n]
            return
        require(n < 2**24 and min(left, right) > 0, (i, n, left, right))
        middle = lower(v, g, 2*i+1, 2*n)
        visit(2*i, 2*n, left, middle)
        visit(2*i+1, 2*n, middle, right)

    n = 2**12
    u = lower(v, g, 0, n)
    for i in range(n//2):
        t = lower(v, g, i+1, n)
        visit(i, n, u, t)
        u = t
    print(row["name"], "second derivative", deriv, "cells", checked,
          "finest denominator", deepest, "lower margin in 1e-15", *least)


if __name__ == "__main__":
    constants()
    for model in MODELS:
        verify(model)
    print("Continuous inequality verified.")
