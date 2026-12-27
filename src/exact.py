"""用原变量 t 复算乘数限制，给出精确的最晚拒绝位置和见证。"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import os
from pathlib import Path
import subprocess
import time

from campaign import CUTOFF
from check import CENTERS, bw, first_bad, require

HEAD = ["budget", "k", "sign", "a", "r", "last", "nodes", "ends", "restored", "blocks"]


def check_case(values):
    w, k, s, a, r, index, nodes, ends, restored = map(int, values[:9])
    require(len(values) == len(HEAD), "four-trit field count")
    require(0 <= k <= 78 and ((k > 0 and abs(s) == 1) or k == s == 0), "multiplier")
    require(CENTERS[a] <= r <= 217 and 2*abs(a) < 3**r, "valuation")
    require(all(0 <= b < 2**64 for b in (nodes, ends, restored)), "counter")
    v = [int(z) for z in values[9].split()]
    f = 4-(r+1) % 4
    precision = f+4*((216-f)//4)
    require(0 <= index < precision and f+4*(len(v)-1) <= precision, "depth")
    require(2*abs(v[0]) < 3**f and v[0] % 3, "unit")
    require(all(abs(d) <= 40 for d in v[1:]), "balanced block")
    b = 0
    for d in reversed(v[1:]):
        b = 81*b+d
    t = v[0] + (3**f)*b
    require(bw((3**k-s)*t) <= w, "product weight")
    j = r+1+index
    x = a + 3**r*t
    require(first_bad(pow(-2, x, 3**(j+1)), j+1) == j, "four-trit witness")
    return (w, k, s, a, r), index, t


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary", type=Path)
    ap.add_argument("folder", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--first", type=int, default=1)
    ap.add_argument("--last", type=int, default=78)
    ap.add_argument("--centers", type=int, nargs="+", default=list(CENTERS))
    ap.add_argument("--signs", type=int, nargs="+", default=[1, -1])
    ap.add_argument("--budget", type=int, default=16)
    args = ap.parse_args()
    root = args.folder.resolve()
    exe = args.binary.resolve()
    root.mkdir(parents=True, exist_ok=True)
    tic = time.monotonic()
    flags = 0
    if os.name == "nt":
        flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW

    def piece(job):
        c, lo, hi = job
        name = root / ("_".join(map(str, (*c, lo, hi)))+".csv")
        if name.exists():
            data = name.read_text(encoding="ascii")
        else:
            proc = subprocess.run([str(exe), *map(str, (*c, lo, hi))], creationflags=flags,
                                  capture_output=True, text=True)
            if proc.returncode:
                raise RuntimeError((job, proc.stdout, proc.stderr))
            data = proc.stdout
        rows = list(csv.reader(data.splitlines()))
        require(len(rows) == hi-lo+1, "missing four-trit rows")
        for i, row in enumerate(rows, lo):
            vals, _, _ = check_case(row)
            require(vals == (*c, i), f"four-trit tuple {vals}")
        if not name.exists():
            temp = name.with_suffix(".part")
            with temp.open("w", encoding="ascii", newline="") as out_file:
                out_file.write(data)
                out_file.flush()
                os.fsync(out_file.fileno())
            temp.replace(name)
        return rows

    def batch(pool, tasks):
        fs = {pool.submit(piece, job): job for job in tasks}
        out = []
        for i, f in enumerate(as_completed(fs), 1):
            rows = f.result()
            out.extend(rows)
            if i % 20 == 0 or i == len(fs):
                print(round(time.monotonic()-tic, 1), i, "/", len(fs), fs[f],
                      "I", max(int(u[5]) for u in rows), flush=True)
        return out

    groups = {}
    for k in range(args.last, args.first-1, -1):
        for s in args.signs:
            for a in args.centers:
                if k <= CUTOFF[a]:
                    group = k if k < 10 else 10*(k//10)
                    groups.setdefault(group, []).append((args.budget, k, s, a))
    require(bool(groups), "empty range")
    all_rows = []
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for group, configs in groups.items():
            print("group", group, "configurations", len(configs), flush=True)
            upper = batch(pool, [(c, 216, 217) for c in configs])
            all_rows.extend(upper)
            cuts = {}
            for row in upper:
                key = tuple(map(int, row[:4]))
                cuts[key] = max(6, cuts.get(key, 0), int(row[5]))
            tasks = []
            for c in configs:
                _, k, _, a = c
                step = 120 if k >= 15 else 12 if k >= 8 else 3 if k >= 4 else 1
                cut = cuts[c]
                require(cut <= 216, "stability")
                for low in range(CENTERS[a], cut, step):
                    tasks.append((c, low, min(low+step, cut)-1))
            all_rows.extend(batch(pool, tasks))
    with (root/"all.csv").open("w", encoding="ascii", newline="") as fp:
        writer = csv.writer(fp, lineterminator="\n")
        writer.writerow(HEAD)
        writer.writerows(sorted(all_rows, key=lambda x: tuple(map(int, x[:5]))))
    print("completed", len(all_rows), "rows, I =", max(int(x[5]) for x in all_rows))


if __name__ == "__main__":
    main()
