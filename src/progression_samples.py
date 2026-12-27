"""用直接积分、真实三角和与全枚举的低位样本交叉检查第十篇。

本文件含浮点运算，只用作核查实现。严格估计由 progressions.py 给出。
"""
from cmath import exp
from itertools import product
from math import cos, fsum, pi, prod, sin
from random import Random

import progressions as cert


def parameters(code):
    return [1+(code//(2**j)) % 2 for j in range(3)]


def positions(code):
    a = parameters(code)
    return [sum(x*d for x, d in zip(e, a, strict=True))
            for e in product((0, 1), (0, 3), (0, 9))]


def wave(code, x):
    return abs(sum(exp(2j*pi*j*x) for j in positions(code)))


def coefficients(code):
    # 逐区间对每个复频率直接积分。用三角函数的实际零点划分。
    a, b, c = parameters(code)
    fs = [a, 3*b, 9*c]
    cuts = sorted({0, 1} | {(2*i+1)/(2*f) for f in fs for i in range(f)})
    pts = [k-sum(fs)/2 for k in positions(code)]
    intervals = []
    for left, right in zip(cuts, cuts[1:]):
        u = prod(cos(pi*f*(left+right)/2) for f in fs)
        intervals.append((left, right, 1 if u > 0 else -1))

    def integral(v, left, right):
        if not v:
            return right-left
        t = 2*pi*v
        return (sin(t*right)-sin(t*left))/t

    def value(n):
        return fsum(s*integral(k-n, x, y)
                    for x, y, s in intervals for k in pts)

    return value


def cross_fourier():
    sample = 0
    for code in range(8):
        alpha = coefficients(code)
        oracle = [abs(alpha(k)) for k in range(27*9+1)]
        target = cert.grouped(code)
        for j in range(27):
            value = fsum(oracle[abs(k)] for k in range(-8*27+j, 9*27, 27))
            cert.require(value <= target[j]/cert.S+2e-10, ("Fourier", code, j))
            sample += 1
        terms, mean = cert.integrals(code)
        for k in range(0, 217):
            s = 0.0
            center = max(positions(code))
            for j in positions(code):
                t = 2*(j-k)-center
                if t == 0:
                    s += mean[0]/cert.S
                else:
                    lo, hi = terms[t % 72]
                    s += (lo+hi)/(t*cert.S)
            cert.require(abs(abs(s)-oracle[k]) < 1e-10, ("integral", code, k))
    print("PASS Fourier", 8*217, "terms and", sample, "partial sums")


def cross_maxima():
    maxima = [("RC", 0, 0, 1, 0, 2.5697983667),
              ("RA", 6, 3, 13, 30, 2.5667838082),
              ("RB", 5, 5, 13, 0, 2.8196266847),
              ("RC", 5, 5, 13, 0, 2.6111767348),
              ("T3", 5, 5, 13, 0, 2.7719680868),
              ("T4", 5, 5, 13, 0, 2.8169082710)]
    for test, a, b, v, idx, promised in maxima:
        u, d, r = cert.POWERS[test]
        s = u/d
        row = [z/cert.S for z in cert.input_weights(test, a)]
        corr = (26*22/(7*27*64))**2
        w = [wave(b, (idx/64+j)/27)+corr for j in range(27)]
        val = sum(sum((x*w[(j+v*k) % 27])**s
                      for k, x in enumerate(row))**(r/s) for j in range(27))
        y = (val/27)**(1/(3*r))
        cert.require(promised-2e-8 < y < promised+1e-12, (test, a, b, y))
        print("direct", test, a, b, "%.10f" % y)


def cross_letters():
    rng = Random(182406)
    count = 0
    for code in range(9):
        block = 5 if code == 8 else code
        row = cert.COEFFICIENTS[code]
        for _ in range(100):
            x = rng.random()
            y = fsum(v*cos(2*pi*k*x) for k, v in enumerate(row))/cert.SCALE
            cert.require(y > wave(block, x), ("envelope", code, x))
            count += 1
    print("PASS sampled majorants", count)


def high_phase():
    # 用完整的离散 Fourier 展开还原带绕回的高位和。
    rng = Random(406108)
    count = 0
    for e in (1, 2, 5):
        for length in (6, 7, 8):
            p, q = 3, 27
            r = e+length
            d = r-2*p
            step = 3**(length-p)
            u = 1+3**e*rng.choice((-5, -1, 2, 8))
            mod = 3**(r-p)
            z = rng.choice((1, 5, 7, 11))
            w = (pow(u, step, mod*mod)-1)//mod
            for _ in range(15):
                x = rng.choice(positions(rng.randrange(8)))
                ys = positions(rng.randrange(8))
                f = rng.randrange(1, 180)
                a = (w*(z+3**d*x)) % mod
                b = pow(a, -1, q)
                actual = sum(exp(2j*pi*((f*a*((b*y) % q)) % mod)/mod)
                             for y in ys)
                phase = (f*w*z) % mod
                coef = [sum(exp(2j*pi*(phase/mod-j/q)*i) for i in range(q))/q
                        for j in range(q)]
                predicted = sum(v*sum(exp(2j*pi*(((j+f*w*x)*b*y) % q)/q)
                                      for y in ys) for j, v in enumerate(coef))
                cert.require(abs(actual-predicted) < 2e-10, "completed sum")
                count += 1
    print("PASS completed high sums", count)


if __name__ == "__main__":
    cert.constants()
    cross_fourier()
    cross_maxima()
    cross_letters()
    high_phase()
