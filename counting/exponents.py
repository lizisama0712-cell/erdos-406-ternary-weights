"""只用整数和分数核验普通计数与三进局部计数的最终指数。"""
from fractions import Fraction as F
from functools import lru_cache

from envelope import require
from scaling import A, U, T, Z

STEP = F(6, 5)
LEAD = F(26663961, 10**9)
WINDOW = F(1223773069, 10**9)
ORDINARY = F(547274830, 10**9)
LOCAL = F(548341772, 10**9)
XI = F(1, 50)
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


def check():
    a0, a1 = log3(2)
    h0, h1 = log3(A)
    z0, z1 = log3(Z)
    gap = a0-h1/2
    require(0 < gap <= a1-h0/2 < (1+MU)/(2*MU), "spacing order")
    require((1-a0/2)*LEAD < min(gap, 2*XI, gap*(1-XI)/(1+MU)), "small grids")
    require(STEP < WINDOW < F(4, 3), "block lengths")
    ordinary = [1-(1-a1)*(STEP+LEAD)]
    local = [1-(1-a1)*WINDOW]
    u, t = U, T
    j = u*t/Z
    rho, tau = Z*t/j**2, u*t*t/A**3
    require(0 < rho < 1 and 0 < tau < 1, "slopes")
    require(j*rho**2 > 1 and A*tau**2 > 1, "geometric summation")
    u0, u1 = log3(u)
    t0, t1 = log3(t)
    ordinary.append((u1+2*t1)/5+LEAD*a1/2)
    local.append(WINDOW*(u1+t1-z0)/2+(WINDOW-1)*(3*z1-2*u0-t0))
    local.append(WINDOW*h1/2+(WINDOW-1)*(u1+2*t1-3*h0))
    print("Ordinary upper endpoints in 1e-16 units", *map(ceil_scaled, ordinary))
    print("Local upper endpoints in 1e-16 units", *map(ceil_scaled, local))
    require(max(ordinary) < ORDINARY, "ordinary exponent")
    require(max(local) < LOCAL, "local exponent")
    print("Both exponents certified.")


if __name__ == "__main__":
    check()
