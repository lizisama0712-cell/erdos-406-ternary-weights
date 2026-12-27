"""只用整数和有理数核对三次矩、几何求和和窗口指数。"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from rigor import COEF, DATA, H, Q, require

A = F(16, 5)
U = F(2593261, 10**6)
T = F(262198, 10**5)
LAMBDA = F(129663, 10**5)
LEAD = F(47736, 10**6)
WINDOW = F(1240961, 10**6)
STEP = F(6, 5)
ORDINARY = F(5395, 10000)
LOCAL = F(542, 1000)
MU = F(103, 25)
PRECISION = 10**23


@lru_cache(maxsize=None)
def log_bounds(x):
    """用 2*atanh((x-1)/(x+1)) 的前 64 项夹住自然对数。"""
    x = F(x)
    require(1 <= x <= 4, x)
    t = (x-1)/(x+1)
    y = t*t
    z = F(0)
    for k in reversed(range(64)):
        z = F(1, 2*k+1)+z*y
    low = 2*t*z
    return low, low+2*t**129/(129*(1-y))


def log3(x):
    lo, hi = log_bounds(x)
    a, b = log_bounds(3)
    return F((PRECISION*lo)//b, PRECISION), F(1+(PRECISION*hi)//a, PRECISION)


def ceil_scaled(x):
    return -((-10**16*x)//1)


def tree():
    # P(y)=2-(3.14y)^2+(3.14y)^4/12，g(y)=1+0.85y(1-y)。
    z, l = F(157, 50), F(17, 20)
    pol = [F(0)]*7
    for i, p in enumerate([2, 0, -z**2, 0, z**4/12]):
        for j, g in enumerate([1, l, -l]):
            pol[i+j] += p*g
    diff = [A*(1+l/4), -A*l/4, F(0), F(0)]
    for k in range(4):
        diff[k] -= sum(2*pol[i]*comb(i, 2*k)/6**i for i in range(2*k, 7))
    require(all(a > b for a, b in zip(diff, [F(6, 1000), F(29, 1000),
                                            -F(30, 1000), 0])), "tree")
    require(diff[0]+diff[1]+min(diff[2], 0) > 0, "tree endpoint")
    print("Tree coefficients", *diff)


def rates(values):
    require(set(values) == {"RA", "RB", "TA", "TB"}, "test names")
    require(2*LAMBDA < U < T, "scalar mean")
    require(values["RA"]*values["RB"] < (2*F(1296629, 10**6))**2 < U**2, "R")
    require(values["TA"]*values["TB"] < T**2, "T")
    v = DATA["v"]
    require(len(v) <= Q and v[0] > 0, "zero prefix")
    require(2**H * F(v[0], COEF) < T**H, "zero rate")
    require(LAMBDA**H * F(sum(map(abs, v)), COEF) < T**H, "mean rate")
    print("Moment bounds verified at", U, T)


def check():
    tree()
    a0, a1 = log3(2)
    r0, r1 = log3(A)
    u0, u1 = log3(U)
    t0, t1 = log3(T)
    d0, d1 = a0-r1/2, a1-r0/2
    g0, g1 = 3*r0-u1-2*t1, 3*r1-u0-2*t0
    kappa = 1+1/MU
    a = LEAD
    require(0 < a <= F(6, 100) and MU*a < F(9, 10), "leading length")
    require(0 < g0 <= g1 < 1 and 0 < d0 <= d1 < kappa*(1-g1)/2,
            "grid summation")
    require(d1+g1/8 < kappa/2, "second summation")
    require((1-a0/2)*a < d0/2, "larger grid")
    require((1-a0/2-g0/2)*a < d0/(1+MU), "first small grid")
    require((1-a0/2)*a < (d0+g0/8)/(1+MU), "second small grid")
    rho, tau = U/T, U*T*T/A**3
    require(0 < rho < 1 and 0 < tau < 1, "ratios")
    require(F(9, 4)*T*rho**2 > 1 and F(9, 4)*A*tau**2 > 1, "geometric")
    require(STEP < WINDOW < F(4, 3), "block lengths")
    local = [1-(1-a1)*WINDOW,
             WINDOW*t1/2+(WINDOW-1)*(u1-t0),
             WINDOW*r1/2-(WINDOW-1)*g0]
    ordinary = [1-(1-a1)*(STEP+a), (u1+2*t1)/5+a*a1/2]
    print("Low test upper endpoints in 1e-16", *map(ceil_scaled, local))
    print("With leading test in 1e-16", *map(ceil_scaled, ordinary))
    require(max(local) < LOCAL, "local")
    require(max(ordinary) < ORDINARY, "ordinary")
    print("Exponents verified", ORDINARY, LOCAL)


if __name__ == "__main__":
    check()
