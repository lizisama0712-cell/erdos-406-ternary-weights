"""分批执行权重枚举，每个子进程只写入指定案例的临时结果。"""
import argparse
import concurrent.futures
import csv
import os
from pathlib import Path
import subprocess
import time

CENTERS = (0, -1, -3, 2, 8)
LOW = {0: 2, 2: 2, 8: 3, -1: 3, -3: 2}
FIELDS = ("weight", "a", "r", "prefix", "precision", "last", "outer",
          "packets", "renew", "terminal", "blocks")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--weight", type=int, default=18)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--reps", type=int, default=216)
    parser.add_argument("--centers", nargs="+", type=int, default=CENTERS)
    args = parser.parse_args()
    path, exe, wt = args.output, args.binary.resolve(), args.weight
    path.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()

    def run(case):
        a, r = case
        fn = path / f"{wt}_{a}_{r}.csv"
        if not fn.exists():
            flags = 0
            if os.name == "nt":
                flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
            proc = subprocess.run([str(exe), str(wt), str(a), str(r), str(r)],
                                  capture_output=True, text=True, creationflags=flags)
            if proc.returncode:
                raise RuntimeError(f"{case}: {proc.stdout} {proc.stderr}")
            line = proc.stdout.strip()
            if not line.startswith(f"{wt},{a},{r},") or "\n" in line:
                raise ValueError(line)
            temp = fn.with_suffix(".part")
            with temp.open("w", encoding="ascii", newline="") as out_file:
                out_file.write(line + "\n")
                out_file.flush()
                os.fsync(out_file.fileno())
            temp.replace(fn)
        with fn.open(encoding="ascii") as f:
            row, = csv.reader(f)
        if len(row) != len(FIELDS) or list(map(int, row[:3])) != [wt, a, r]:
            raise ValueError(row)
        return row

    def collect(pool, cases):
        rows = []
        futures = [pool.submit(run, case) for case in cases]
        for f in concurrent.futures.as_completed(futures):
            row = f.result()
            rows.append(row)
            elapsed = round(time.monotonic() - start, 2)
            print(elapsed, len(rows), "/", len(cases), *row[:3],
                  "I", row[5], flush=True)
        return rows

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        reps = [(a, r) for a in args.centers for r in (args.reps, args.reps + 1)]
        results = collect(pool, reps)
        stop = {a: max(5, max(int(row[5]) for row in results if int(row[1]) == a))
                for a in args.centers}
        if max(stop.values()) > args.reps:
            raise ValueError("representative precision exceeded")
        cases = [(a, r) for a in args.centers for r in range(LOW[a], stop[a])]
        results += collect(pool, cases)

    with (path / "all.csv").open("w", encoding="ascii", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(FIELDS)
        writer.writerows(sorted(results, key=lambda v: (int(v[1]), int(v[2]))))
    print("done", len(results), "I =", max(int(v[5]) for v in results))


if __name__ == "__main__":
    main()
