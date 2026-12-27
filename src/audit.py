"""核对完整案例覆盖、极值见证和两种分块的深度。不替代 C 穷举。"""
import argparse
from collections import Counter, defaultdict
import csv
from pathlib import Path

from campaign import CUTOFF, HEAD
from check import CENTERS, bw, first_bad, read_case, require
from run import FIELDS
from exact import HEAD as FOUR_HEAD, check_case


def table(path, head):
    with path.open(encoding="ascii", newline="") as reader:
        rows = csv.DictReader(reader)
        require(tuple(rows.fieldnames) == tuple(head), f"{path} header")
        for row in rows:
            require(None not in row and None not in row.values(), "malformed row")
            yield row


def domain(a, cutoff, rep):
    # 窗口长度为 cutoff+1 时，两个代表即能覆盖所有 r >= cutoff。
    require(6 <= cutoff <= rep, f"invalid stable range for {a}, {cutoff}")
    return set(range(CENTERS[a], cutoff)) | {rep, rep+1}


def six(path, radius):
    records = defaultdict(dict)
    totals = Counter()
    for row in table(path, FIELDS):
        (a, r), (budget, prec, index, x, lifted) = read_case(row)
        require(budget == (8+bw(a) if radius else 18), "wrong budget")
        require(r not in records[a], "duplicate six-trit row")
        require(index < prec, "unfinished six-trit row")
        for name in ("outer", "packets", "renew", "terminal"):
            value = int(row[name])
            require(0 <= value < 2**64, "bad counter")
            totals[name] += value
        records[a][r] = (index, x, lifted)
    require(records.keys() == CENTERS.keys(), "incomplete list of centers")
    for a in CENTERS:
        entries = records[a]
        u = max(entries[216][0], entries[217][0], 5)
        require(entries.keys() == domain(a, u, 216), "wrong six-trit domain")
        mx = max(row[0] for row in entries.values())
        if radius:
            require(mx == CUTOFF[a], f"radius mismatch for {a}")
        loc = [r for r in sorted(entries) if entries[r][0] == mx]
        print(f"  a={a:2d}  rows={len(entries):3d}  stable={u:3d}  "
              f"I={mx:3d}  r={loc}  witnesses OK")
    print("  Six-trit totals", dict(totals))
    return records


def four(path):
    records = defaultdict(dict)
    totals = Counter()
    best = {}
    for row in table(path, FOUR_HEAD):
        (w, k, s, a, r), index, t = check_case(list(row.values()))
        key = a, k, s
        require(w == 16 and 4 <= k <= CUTOFF[a], "four-trit budget")
        require(r not in records[key], "repeated four-trit configuration")
        records[key][r] = index
        if a not in best or index > best[a][0]:
            best[a] = index, k, s, r, t
        for name in FOUR_HEAD[6:9]:
            totals[name] += int(row[name])
    expected = {(a, k, s) for a, last in CUTOFF.items()
                for k in range(4, last+1) for s in (-1, 1)}
    require(records.keys() == expected, "missing four-trit configuration")
    cutoffs = []
    count = 0
    for (a, k, s), entries in records.items():
        u = max(6, entries[216], entries[217])
        require(entries.keys() == domain(a, u, 216), f"four-trit domain {(a,k,s)}")
        cutoffs.append(u)
        count += len(entries)
    print(f"  Four-trit: {len(records)} configurations, {count} rows, "
          f"stable cutoffs {min(cutoffs)}..{max(cutoffs)}")
    print("  Four-trit totals", dict(totals))
    require(max(t[0] for t in best.values()) == 147, "global maximum")
    for a in CENTERS:
        index, k, s, r, t = best[a]
        print(f"  a={a:2d}  I={index:3d}  one maximizer k={k}, s={s}, r={r}, t={t}")
    return records


def five(path, mode, primary=None):
    records = defaultdict(dict)
    totals = Counter()
    for row in table(path, HEAD):
        w, k, s, a, r, depth, visits, accepted, pruned, zero = map(int, row.values())
        key = (a, k, s)
        require(r not in records[key], "duplicate five-trit row")
        require(a in CENTERS and CENTERS[a] <= r <= 201, "parameters")
        f = 5-(r+1) % 5
        require(f <= depth <= 200 and (depth-f) % 5 == 0, "bad five-trit depth")
        require(0 <= visits < 2**64 and 0 <= zero <= accepted < 2**64 and
                0 <= pruned < 2**64 and (k or not pruned), "bad counters")
        if mode == "fold":
            require(w == 16 and s in (-1, 1) and 4 <= k <= CUTOFF[a], "wrong fold")
            entries = primary[key]
            exact = entries[r] if r in entries else entries[216+r % 2]
        else:
            require(k == s == 0 and w == (8 if mode == "radius" else 18-bw(a)),
                    "wrong direct parameters")
            # 两个精度设计的代表不同。在已稳定的区间按奇偶调取六位极值。
            src = primary[a]
            exact = src[r][0] if r in src else src[216 + r % 2][0]
        target = f + 5*max(0, (exact+5-f)//5)
        require(depth == target, f"cross-check mismatch {(key, r, depth, exact)}")
        records[key][r] = depth
        for name in HEAD[6:]:
            totals[name] += int(row[name])
    if mode == "fold":
        expected = {(a, k, s) for a, last in CUTOFF.items()
                    for k in range(4, last+1) for s in (-1, 1)}
        require(len(expected) == 630, "binomial configuration count")
    else:
        expected = {(a, 0, 0) for a in CENTERS}
    require(records.keys() == expected, "missing configurations")
    count = 0
    cutoffs = []
    for (a, k, s), entries in records.items():
        u = max(entries[200]-1, entries[201]-1, 5)
        target = domain(a, u, 200)
        if mode == "direct":
            # 独立抽查。0 中心覆盖全部，-1 覆盖至 114，其余只取两个稳定代表。
            if a != 0:
                target = {200, 201} | (set(range(3, 115)) if a == -1 else set())
        require(entries.keys() == target, f"wrong domain {(a,k,s)}")
        cutoffs.append(u)
        count += len(entries)
    longest = max((m, a, k, s, r) for (a, k, s), entries in records.items()
                  for r, m in entries.items())
    print(f"  Five-trit {mode}: {len(records)} configurations, {count} rows, "
          f"stable cutoffs {min(cutoffs)}..{max(cutoffs)}, max (m,a,k,s,r)={longest}")
    print("  Five-trit totals", dict(totals))
    return records


def stable(path):
    cases = {}
    for row in table(path, (*FIELDS, "engine")):
        (a, r), (budget, prec, index, x, _) = read_case(row)
        require(budget == 20 and (a, r) not in cases and index < prec, "stable case")
        require(row["engine"] == ("paired" if a == -3 else "sieve"), "engine")
        for field in FIELDS[6:10]:
            require(0 <= int(row[field]) < 2**64, "stable counter")
        cases[a, r] = index
    require(set(cases) == {(a, r) for a in CENTERS for r in (216, 217)},
            "representatives")
    for a, bound in {0: 169, 2: 142, 8: 143, -1: 162, -3: 155}.items():
        require(cases[a, 216] == cases[a, 217] == bound, "stable maximum")
        print("  a", a, "stable weight-20 test for r >=", bound)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("folder", type=Path,
                    help="folder with direct.csv, radius.csv, crossdirect.csv, "
                         "crossradius.csv, stable20.csv, four.csv and fold.csv")
    ap.add_argument("--only", choices=("radius", "direct", "fold"))
    args = ap.parse_args()
    root = args.folder
    residues = [n for n in range(27) if first_bad(pow(-2, n, 81), 4) is None]
    require(residues == [0, 2, 8, 15, 18, 20, 24, 26], "four-trit filter")
    print("Mod 27:", residues)
    for name in ["radius", "direct", "fold"]:
        if args.only and args.only != name:
            continue
        print(name)
        if name == "fold":
            records = four(root / "four.csv")
            five(root / "fold.csv", name, records)
            print("  All five-trit depths agree with the four-trit records.")
        else:
            records = six(root / (name+".csv"), name == "radius")
            five(root / ("cross"+name+".csv"), name, records)
            print("  All supplied five-trit depths agree with the six-trit records.")
            if name == "direct":
                print("  Direct five-trit test covers a subset of the six-trit cases.")
                stable(root / "stable20.csv")
    print("Audit passed. To check exhaustiveness, regenerate the tables from scratch.")


if __name__ == "__main__":
    main()
