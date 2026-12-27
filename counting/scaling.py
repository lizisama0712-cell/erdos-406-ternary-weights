"""独立核对斜率覆盖、记录的分数比较以及解析估计中的常数。"""
from fractions import Fraction as F
from math import comb

from envelope import MODELS, COEF, ROOT, require

U = F(2680535842, 10**9)
T = F(2683162706, 10**9)
Z = F(2622738414, 10**9)
A = F(16, 5)
BASES = {"R": U, "T": T, "Z": Z}
RECORDS = ROOT / "records.txt"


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


def regular_groups():
    # 与矩阵程序分别列举：从 8 位所有单位出发，对符号取商。
    sets = {s: set() for s in ("away", "above", "near", "inner", "outer", "joint")}
    for t in range(1, 6561):
        if not 1 <= t % 81 <= 40 or t % 3 == 0:
            continue
        a = t % 81
        if a != 1:
            sets["inner"].add(a)
        else:
            sets["outer"].add(t)
        if t % 729 == 1:
            sets["joint"].add(t)
        elif a == 1:
            sets["near"].add(t)
        elif a in (2, 26, 28):
            sets["above"].add(t)
        else:
            sets["away"].add(a)
    wc = {"away": 81, "inner": 81}
    for cases in (("away", "above", "near", "joint"), ("inner", "outer")):
        require(sum(wc.get(g, 1)*len(sets[g]) for g in cases)*2 == 4374,
                "coverage")
    return sets


def rates(data):
    sets = regular_groups()
    regular = {(name, k) for name in ("away", "above", "near") for k in "RT"}
    regular.update({("inner", "Z"), ("outer", "Z")})
    joint = {(v, k) for v in sets["joint"] for k in "RT"}
    peaks = dict.fromkeys(BASES, 0)
    for line in data.splitlines():
        fields = line.split()
        if fields[0] == "regular":
            name, k = fields[1:3]
            regular.remove((name, k))
            h, count, mesh, v, i, rate, num, den = map(int, fields[3:])
            require(h == (4 if name in ("away", "inner") else 8), "block")
            require(count == len(sets[name]) and v in sets[name], "unit family")
            require(mesh == dict(away=128, above=24, near=40, inner=128,
                                 outer=64)[name], "grid")
            power = 3*h
        else:
            require(fields[0] == "joint", "unknown case")
            v, k = int(fields[1]), fields[2]
            joint.remove((v, k))
            m, mesh, i, rate, mass, a, b = map(int, fields[3:])
            choice = ((11, 9, 72) if v == 1 else
                      (14, 12, 36) if v % 2187 == 1 else (18, 14, 20))
            require(m == choice[k == "T"] and mesh == choice[2],
                    "joint parameters")
            require(m >= 9 and a > 0 and b > 0, "edge numbers")
            power = 24*(3*m+1)
            num, den = mass*269**power, 10**52*100**power
        require(0 <= i <= mesh and min(rate, num, den) > 0, "range")
        require((rate-1)**power*den < num*10**(10*power) <= rate**power*den,
                "rounded root")
        require(F(rate, 10**10) < BASES[k], "comparison")
        peaks[k] = max(peaks[k], rate)
    require(not (regular or joint), "missing record")
    print("All 26 recorded comparisons verified. Upper rates in 1e-10 units", peaks)


def verify(data=None):
    tree()
    p, = MODELS
    w = [F(x, COEF) for x in p["v"]]
    norm = w[0]**2+sum(x*x/2 for x in w[1:])
    c = F(88, 25)
    require(16*w[0] < T**4, "initial zeros")
    require(max(norm, 16) < 18 and 1296*18 < c**8, "deterministic bound")
    require(Z < U < T < c and (c/U)**84 < 3**26, "stratum ratio")
    print("Squared Fourier mass", norm)
    rates(RECORDS.read_text(encoding="ascii") if data is None else data)


if __name__ == "__main__":
    verify()
