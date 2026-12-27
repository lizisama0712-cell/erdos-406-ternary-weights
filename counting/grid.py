"""经向上舍入的网格。所有整数溢出检查都在相应的数组运算之前完成。"""
from functools import lru_cache
from math import gcd
import json

import numpy as np
from envelope import COEF, MODELS, ROOT, S, cosine, require

K = 10**7
POT = 10**7
B = 10**7
LIMIT = 2**63-1
V = MODELS[0]["v"]


def divup(n, d):
    """正分母整除，向正无穷取整。"""
    return -((-n)//d)


def safe(n):
    require(0 <= int(n) <= LIMIT, ("int64", n))


def atoms(kind):
    require(kind in ("R", "T"), "alphabet")
    if kind == "R":
        clean = [0]
        for i in (1, 3, 9, 27):
            clean += [a+i for a in clean]
        return {a: (1, 1) for a in clean}
    return {a: (V[abs(a)], COEF*(1+(a != 0)))
            for a in range(-40, 41) if V[abs(a)]}


def quadratic(mesh, lam):
    # 取分段线性插值本身作势函数。lam 以千分之一为单位。
    return [POT-(POT*lam*min(i, mesh-i)**2)//(1000*mesh**2)
            for i in range(mesh+1)]


@lru_cache(maxsize=10)
def cosine_table(n):
    # 角度 = pi*i/n。只存一个象限，使用 Python 大整数做缩放。
    data = [divup(2*K*(abs(cosine(i, n))+2), S) for i in range(n//2+1)]
    require(min(data) > 0 and max(data) <= 2*K+1, "trig")
    return np.array(data, dtype=np.int64)


def product(x, y):
    safe(int(x.max())*int(y.max()))
    return divup(x*y, K)


def plus(*terms):
    safe(sum(int(x.max()) for x in terms))
    return sum(terms)


def mesh_grid(h, knots):
    """返回整数 X 及父势。X/K 已经包含相邻网格的二阶导误差。"""
    mesh = len(knots)-1
    q = 3**h
    require(h in (4, 8) and 2 <= mesh <= 512 and mesh % 2 == 0, "mesh")
    require(all(type(x) is int and 8*POT//10 <= x <= 11*POT//10
                for x in knots), "potential")
    require(max(abs(x-y) for x, y in zip(knots, knots[1:]))*mesh <= POT,
            "derivative")
    g = np.array(knots+[knots[-1]], dtype=np.int64)
    loc = np.arange(mesh+1, dtype=np.int64)[:, None] + mesh*np.arange(q)
    index, rem = divmod(loc, q)
    safe(2*q*max(knots)*K)
    val = divup(K*((q-rem)*g[index] + rem*g[index+1]), q*POT)
    # child G 的所有折点均落在网格边界，各开区间内为直线。
    f = np.maximum(val[:-1], val[1:])
    d1 = np.full_like(f, divup(K, q))
    d2 = np.zeros_like(f)
    for i in range(1, h+1):
        n = mesh*3**i
        r = loc % n
        w = cosine_table(n)[np.minimum(r, n-r)]
        val = product(val, w)
        v = np.maximum(w[:-1], w[1:])
        v1 = np.int64(divup(44*K, 7*3**i))
        v2 = np.int64(divup(968*K, 49*9**i))
        mix = product(d1, v1)
        d2 = plus(product(d2, v), mix, mix, product(f, v2))
        d1 = plus(product(d1, v), product(f, v1))
        f = product(f, v)
    loss = divup(d2, 8*mesh**2)
    worst = np.zeros_like(val)
    worst[:-1] = loss
    worst[1:] = np.maximum(worst[1:], loss)
    return plus(val, worst), g[:-1]


def mul_pass(array, weights, step, denominator):
    """先移位，后相加，最后统一舍入。长为 q 的整个循环包含进位。"""
    safe(int(array.max())*sum(weights.values()))
    result = np.zeros_like(array)
    for s, weight in weights.items():
        result += np.roll(array, -step*s, axis=1)*weight
    return divup(result, denominator)


def rotated_sums(x, h, v, alphabet):
    q = 3**h
    require(x.shape[1] == q and gcd(q, v) == 1, "permutation")
    p = {a: divup(B*num, den) for a, (num, den) in atoms(alphabet).items()}
    vals = x[:, (np.arange(q)*v) % q]
    if h == 8:
        vals = mul_pass(vals, p, 81, B)
    return mul_pass(vals, p, 1, B)


def upper_rate(num, den, exponent, scale=10**10):
    """向上取整到 1/scale，全部比较由大整数完成。"""
    require(min(num, den, exponent, scale) > 0, "rate")
    lo, hi = 0, 4*scale
    target = num*scale**exponent
    require(hi**exponent*den >= target, "rate overflow")
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**exponent*den >= target:
            hi = mid
        else:
            lo = mid
    return hi


def schedule():
    return json.loads((ROOT/"knots.json").read_text(encoding="ascii"))
