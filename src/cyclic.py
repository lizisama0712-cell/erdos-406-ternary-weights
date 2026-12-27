"""核对第七篇的周期、旋转价格、分支计数与小范围直接算例。"""

import argparse
from csv import DictReader
from math import gcd, lcm
from pathlib import Path
import subprocess

from costtree import minimum


HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "results" / "cyclic.csv"
H = 2 * 3**12
A = H * 66430
B = A * 22607
C = B * 1558
D = C * 729
F = D * 757
KS = 72, 78, 54, 108
SPLITS = (
    (72, A, A // 73, 282429005041, 1326780, 1, 0),
    (78, B, 47 * A, 29277067, 1195740, 7333, 375180),
    (54, C, 38 * B, 19927, 1292760, 1, 9963),
    (108, F, D, 150094634909578633, 0, 1, 0),
)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def trits(x):
    if x < 0:
        raise ValueError(x)
    out = []
    while x:
        x, t = divmod(x, 3)
        out.append(t)
    return out


def residue(x, k):
    return 1 + (x - 1) % (3**k - 1)


def period(step, modulus):
    require(pow(2, step + 8, modulus) == 256 % modulus, (step, modulus))


def constants():
    require((A, B, C, D, F) == (70607251260, 1596218129234820,
                                2486907845347849560, 1812955819258582329240,
                                1372407555178746823234680), "steps")
    require(3**19 < 2**31, "small cutoff")
    require([n for n in range(31) if 2 not in trits(2**n % 3**19)]
            == [0, 2, 8], "small powers")
    period(H, 3**13)
    period(D, 3**19)
    require(pow(2, C, 3**19) == 1 + 668 * 3**13, "linear lift")
    require(len({668 * j % 729 for j in range(729)}) == 729, "unit")
    require(sum(2 not in trits(k) for k in range(729)) == 64, "clean lifts")
    require(3**27 == 7625597484987 and 3**36 == 150094635296999121
            and 3**39 == 4052555153018976267, "radices")
    for k, step, outer, p, raw, aux, odd in SPLITS:
        m = 3**k - 1
        q, r = divmod(m, p)
        require(not r and gcd(q, p) == 1 and (3**(k//2) + 1) % p == 0,
                ("split", k))
        require(step % outer == 0 and F % step == 0, ("nest", k))
        period(step, m)
        period(outer, q)
        if raw:
            require(q % aux == outer % raw == 0 and gcd(q//aux, aux) == 1,
                    ("table", k))
            period(raw, q // aux)
        if odd:
            require(step % odd == 0 and pow(2, odd, p) == 1, ("odd", k))
    require(pow(2, 2444, 7333) == 1 and 47*A % 2444 == 0, "auxiliary")
    require(lcm(3**54 - 1, 3**36 - 1) == (3**54 - 1)*(3**18 + 1),
            "overlap")
    require(C < 2**64 and 3**78 < 2**128 and 3**54*(3**18 + 1) < 2**128,
            "representative width")
    require(3**54 * 3**27 + 2**22 * 2**86 < 3**27 * 2**86, "reciprocal")
    require(3 * SPLITS[-1][3] < 2**64, "fixed multiplier")
    print("PASS: small powers, step ratios, split moduli and periods")


def prices(x, d):
    # 独立按旋转权重求和，无须三遍进位法。
    folded = [0] * d
    for i, digit in enumerate(trits(x)):
        folded[i % d] += digit
    z = sum(t * 3**i for i, t in enumerate(folded))
    out = []
    for i in reversed(range(d)):
        out.append(z)
        z = 3*z - (3**d-1)*folded[i]
    return out


def difference(x, y, d):
    # 顺序是 j=0,1,...,d-1。所有向量按 j 的剩余类投影。
    values = []
    for a, b in zip(prices(x, d), prices(y, d), strict=True):
        v, r = divmod(a-b, 3**d-1)
        require(r == 0, "nonintegral difference")
        values.append(v)
    return values


def fold(x, d):
    return [sum(x[j::d]) for j in range(d)]


def positive(x):
    return [max(t, 0) for t in x]


def larger(*vs):
    return [max(col) for col in zip(*vs, strict=True)]


def bounds(words):
    a, b, c, e = words
    w = sum(trits(a))
    two = positive(difference(b, a, 6))
    mid = difference(c, a, 18)
    last = difference(e, a, 36)
    separate = max(sum(larger(two, fold(mid, 6))), sum(positive(mid)))
    new = sum(larger(two, fold(positive(mid), 6)))
    final = sum(larger(two, fold(positive(last), 6)))
    require(0 <= separate <= new <= final, "refinement")
    return (w, w + 2*sum(two), w + 2*separate, w + 2*new,
            sum(trits(e)), w + 2*final)


def direct(n, h):
    b = pow(2, n, 3**h)
    words = [residue(pow(2, n, 3**k-1)-b, k) for k in KS]
    return b, words


def examples():
    cases = [1, 2, 8, 3**lcm(*KS)-1]
    for k in KS:
        cases.extend((3**k-1, 3**k, 2*(3**k-1), 3**k-2))
    for t in range(1, 257):
        cases.append((2**t + 1)**3)
    for x in cases:
        words = [residue(x, k) for k in KS]
        costs = bounds(words)
        require(max(costs) <= sum(trits(x)), (x, costs))
        for k, y in zip(KS, words, strict=True):
            require(min(difference(x, y, k)) >= 0, ("negative carry", k))
    print("PASS:", len(cases), "direct checks, including all-twos words")


def sample(probe):
    proc = subprocess.run([str(probe.resolve())], check=True,
                          capture_output=True, text=True)
    rows = proc.stdout.splitlines()
    require(len(rows) == 2048, "probe size")
    for index, line in enumerate(rows):
        n0, j, i, h, b, *data = map(int, line.split())
        require(0 <= n0 < C and 0 <= j < 729 and 0 <= i < 757
                and h == (19 if index % 2 else 13), (index, "indices"))
        n = n0 + C*j + D*i + F
        prefix, words = direct(n, h)
        require(b == prefix, ("prefix", index))
        a, b1, c, bottom, top = [data[k]*2**64+data[k+1]
                                 for k in range(0, 10, 2)]
        require([a, b1, c, bottom+3**54*top] == words, ("words", index))
        require(tuple(data[10:]) == bounds(words), ("bounds", index))
        # 从同一整数 y 直接求树成本，不走 carry 函数，也不提取代表字的 trit。
        m = lcm(*(3**k-1 for k in KS))
        y = pow(2, n, m) - b
        triple = minimum(y, ((72, 54), 78))
        full = minimum(y, ((72, 108), 78))
        require([triple, full] == [data[13], data[15]], ("tree", index))
    print("PASS:", len(rows), "C cases versus direct powers, prices and tree minima")


FIELDS = ("budget", "hits13", "hits72", "tries78", "hits78", "pair78",
          "tries54", "hits54", "joint54", "tries108", "hits108", "pass108",
          "minimum", "total19", "indiv19", "joined19")


def check_row(r):
    require(r["hits13"] == 4096, "prefix count")
    require(r["hits72"] <= r["hits13"] * 66430, "72")
    require(r["tries78"] == r["hits72"] * 22607, "78")
    require(r["pair78"] <= r["hits78"] <= r["tries78"], "78 counts")
    require(r["tries54"] == r["pair78"] * 1558, "54")
    require(r["joint54"] <= r["hits54"] <= r["tries54"], "54 counts")
    require(r["total19"] == r["joint54"] * 64, "19")
    require(r["joined19"] <= r["indiv19"] <= r["total19"], "19 counts")
    require(r["tries108"] == r["joined19"] * 757 < 2**64, "108")
    require(r["pass108"] <= r["hits108"] <= r["tries108"], "108 counts")
    require((r["minimum"] <= r["budget"]) == bool(r["hits108"]), "minimum")
    require(min(r.values()) >= 0, "negative count")


def read_log(lines):
    totals = [s.split()[1:] for s in lines if s.startswith("total ")]
    lows = [s.split()[1:] for s in lines if s.startswith("low19 ")]
    require(len(totals) == len(lows) == 1, "log length")
    return dict(zip(FIELDS, map(int, totals[0]+lows[0]), strict=True))


TRACE = HERE.parent / "results" / "terminal58.csv"
TRACE_FIELDS = ("start", "lift19", "lift108", "individual", "joint")


def checked_terminal(rows):
    """从指数坐标直接重建预算 58 的全部单项通过者。"""
    header = [r for r in rows if r["budget"] == 58 and not r["baseline"]]
    require(len(header) == 1, "missing budget 58")
    with TRACE.open(encoding="ascii", newline="") as source:
        reader = DictReader(source)
        require(tuple(reader.fieldnames) == TRACE_FIELDS, "terminal columns")
        cases = [tuple(int(row[k]) for k in TRACE_FIELDS) for row in reader]
    points = set()
    modulus = lcm(*(3**k-1 for k in KS))
    for t, j, i, single, joint in cases:
        require(0 <= t < C and 0 <= j < 729 and 0 <= i < 757, "terminal lift")
        n = t + j*C + i*D + F
        require(n not in points, "duplicate")
        points.add(n)
        for h in (13, 19):
            prefix, words = direct(n, h)
            digits = trits(prefix)
            require(2 not in digits, ("prefix", t, h))
            s = sum(digits)
            y = pow(2, n, modulus) - prefix
            costs = bounds(words)
            require(max(costs[:4]) + s <= 58, ("earlier cost", t, h))
            require(minimum(y, ((72, 54), 78)) == costs[3], ("54", t, h))
            if h == 19:
                require(single == s+costs[4] <= 58, ("single", t))
                require(joint == s+costs[5] > 58, ("joint", t))
                require(minimum(y, ((72, 108), 78)) == costs[5], ("108", t))
    require(len(points) == header[0]["hits108"] == 35, "individual count")
    require(header[0]["pass108"] == 0, "survivors")
    require(min(row[3] for row in cases) == header[0]["minimum"], "minimum")
    print("PASS: all", len(cases), "terminal classes, joint costs",
          min(row[4] for row in cases), "to", max(row[4] for row in cases))
    return cases


def recorded_cases(lines):
    return [tuple(map(int, s.split()[1:])) for s in lines if s.startswith("single ")]


def run(engine, r, cases):
    cmd = [str(engine.resolve()), str(r["budget"]), "0", str(H),
           str(r["baseline"])]
    proc = subprocess.run(cmd, check=True, capture_output=True, text=True)
    values = read_log(proc.stdout.splitlines())
    require(all(r[key] == v for key, v in values.items()), ("replay", values))
    actual = recorded_cases(proc.stdout.splitlines())
    if actual and r["budget"] == 58:
        require(actual == cases, "terminal records")
        print("PASS: terminal replay including lifts and prices")
    print("PASS: replay", r["budget"], "baseline", r["baseline"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path, help="cyclic_probe executable")
    parser.add_argument("--replay", type=Path, help="cyclic executable")
    parser.add_argument("--budget", type=int, help="restrict full replay")
    args = parser.parse_args()
    constants()
    examples()
    if args.probe:
        sample(args.probe)
    with TABLE.open(encoding="ascii", newline="") as source:
        rows = [{k: int(v) for k, v in row.items()} for row in DictReader(source)]
    require({r["budget"] for r in rows} >= {54, 56, 58}, "reference rows")
    cases = checked_terminal(rows)
    if args.budget is not None:
        require(any(r["budget"] == args.budget for r in rows), "budget")
    for r in rows:
        check_row(r)
        print("checked counters, budget", r["budget"], "survivors", r["pass108"])
        if args.replay and args.budget in (None, r["budget"]):
            run(args.replay, r, cases)
    if not args.replay:
        print("Counters alone do not check exhaustion. Use --replay to rerun.")


if __name__ == "__main__":
    main()
