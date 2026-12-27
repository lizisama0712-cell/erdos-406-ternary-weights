"""第九篇的小规模直接对照。含浮点实验，不参与严格证书的生成或判断。"""
from cmath import exp
from fractions import Fraction as F
from math import cos, pi, prod
from random import Random

import transfer
import weights
from rigor import S, require


def roots():
    rng = Random(406)
    checks = 0
    for k in [1, 2, 3, 5, 24, 30, 36]:
        for d in [1, 7, S**6]:
            for x in [0, 1, 2, 3, 100, 10**10, rng.randrange(2**127)]:
                for n in [x**k*d-1, x**k*d, x**k*d+1]:
                    if n < 0:
                        continue
                    y = transfer.root_up(n, d, k)
                    require(y**k*d >= n and (y == 0 or (y-1)**k*d < n), "root")
                    checks += 1
    print("Integer roots", checks)


def fold():
    rng = Random(1406)
    count = 0
    for q in (9, 81, 243, 729):
        x = [rng.randrange(2**47) for _ in range(q)]
        y = [rng.randrange(2**44) for _ in range(q)]
        width = 14
        shift = width*q*8
        mask = 2**shift - 1
        for v in (1, 2, 5, q-1):
            z = [x[-a*pow(v, -1, q) % q] for a in range(q)]
            p = transfer.pack(z, width)*transfer.pack(y, width)
            actual = transfer.unpack_fold(p, shift, mask, width)
            direct = [sum(w*y[(j+v*a) % q] for a, w in enumerate(x))
                      for j in range(q)]
            require(actual == direct, "rotation")
            count += q
    print("Direct rotation sums", count)


def child_potentials():
    for case, mesh in transfer.MESH.items():
        g = transfer.potential(case, mesh)
        q = 3**transfer.SIZES[case]
        require(g == g[::-1], "symmetry")
        for j in (0, q//3, q//2, q-1):
            for i, (a, b) in enumerate(zip(g, g[1:])):
                # 子结点在开区间内不跨越折线的断点。
                lo = F(mesh*j+i, q)
                hi = lo+F(1, q)
                require(hi <= 1+lo.__floor__() and lo >= 0 and hi <= mesh, "knot")
                for t in (F(1, 2), F(2, 3)):
                    denom = (1-t)*a+t*b
                    require((1-t)*a/denom+t*b/denom == 1, "reweight")
    print("Parent and child interpolation", len(transfer.MESH))


def product(h, x):
    return prod(2*abs(cos(pi*x/3**i)) for i in range(1, h+1))


def fourier_check():
    # 以独立的高分辨率复合中点积分抽查奇偶块。
    for h in (2, 3, 4, 5, 6):
        q, j = 3**h, 3**(h-1)
        tab, mean = weights.trig_bounds(h)
        indices = (0, 1, q//4, -q//3, q-1, q+2)
        count = 128*j
        values = [product(h, q*(i+0.5)/count) for i in range(count)]
        for n in indices:
            direct = sum(v*cos(2*pi*n*(i+0.5)/count)
                         for i, v in enumerate(values))/count
            integrated = 0
            for a in weights.clean(h):
                t = 2*(a-n)-(q-1)//2
                if t:
                    integrated += sum(tab[t % (4*j)])/(S*t)
                else:
                    integrated += sum(mean)/(2*S)
            require(abs(direct-integrated) < 0.0025, ("coefficient", h, n))
    print("Fourier coefficient midpoint comparisons", 30)


def low_words(h):
    # 直接由整数的三进制展开得到 C_h。
    return [v for v in range(3**h)
            if all(v//3**i % 3 < 2 for i in range(h))]


def differences():
    checks = 0
    for d in range(2, 7):
        r, l = d//2, (d+1)//2
        q = 3**r
        terms, low, high = low_words(d-1), low_words(l-1), low_words(r)
        for t0 in (1, 3**l-1):
            for z in (-5, 1, 11):
                direct = []
                for sigma in range(q):
                    t = t0+3**l*sigma
                    val = sum(product(d, (z+3*x)*t % 3**d) for x in terms)
                    direct.append(val)
                test = [0j]*q
                for u in low:
                    y = z+3*u
                    x = t0*y/3**l
                    for a in range(q):
                        if a % 3 == 0:
                            continue
                        cf = sum(product(r, x+b)*exp(-2j*pi*a*b/q)
                                 for b in range(q))/q
                        amp = sum(exp(2j*pi*a*t0*c/q) for c in high)
                        require(abs(abs(amp)-product(r, t0*a)) < 1e-9, "product")
                        for sig in range(q):
                            test[sig] += (product(l, t0*y)*cf*amp
                                          * exp(2j*pi*a*sig*y/q))
                for s, val in enumerate(direct):
                    mean = sum(direct[(s+k*q//3) % q] for k in range(3))/3
                    require(abs(val-mean-test[s]) < 2e-8, ("difference", d, s))
                    checks += 1
    print("Additive filtering and multiplication of frequencies", checks)


if __name__ == "__main__":
    roots()
    fold()
    child_potentials()
    fourier_check()
    differences()
    print("PASS: small comparisons only. Run verify.py --full for the certificate.")
