"""生成可断点复验的五位搜索记录。工作目录只能用于同一版程序和参数。"""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import subprocess
import time
from check import CENTERS, bw
from factors import generate

# 对 t 的八位预算搜索给出的最大相对拒绝位置。从对应表重新核对。
CUTOFF = {0: 61, 2: 63, 8: 68, -1: 78, -3: 60}
HEAD = ["budget", "k", "sign", "a", "r", "through", "visited", "accepted",
        "pruned", "zero"]
REPS = (200, 201)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary", type=Path)
    ap.add_argument("folder", type=Path)
    ap.add_argument("--mode", choices=("fold", "direct", "radius"), default="fold")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--first", type=int, default=1)
    ap.add_argument("--last", type=int, default=78)
    ap.add_argument("--chunk", type=int, default=6)
    ap.add_argument("--centers", type=int, nargs="+", default=list(CENTERS))
    ap.add_argument("--signs", type=int, nargs="+", default=(1, -1))
    args = ap.parse_args()
    root = args.folder.resolve()
    root.mkdir(parents=True, exist_ok=True)
    exe = args.binary.resolve()
    started = time.monotonic()
    constraints = []
    if args.mode == "fold":
        for k in range(args.last, args.first-1, -1):
            for s in args.signs:
                for a in args.centers:
                    if k <= CUTOFF[a]:
                        constraints.append((16, k, s, a))
    else:
        for a in args.centers:
            constraints.append((8 if args.mode == "radius" else 18-bw(a), 0, 0, a))
    large = args.mode == "direct"
    if not constraints:
        raise ValueError("no configurations")

    def constant(k, s):
        name = root / f"unit_{k}_{s}.bin"
        if not name.exists():
            temp = name.with_suffix(".tmp")
            generate(k, s, temp)
            temp.replace(name)
        return name

    def run_piece(job):
        config, low, high = job
        w, k, s, a = config
        unit = root / f"unit_{k}_{s}.bin"
        name = root / f"{w}_{k}_{s}_{a}_{low}_{high}.csv"
        if not name.exists():
            flags = 0
            if os.name == "nt":
                flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS | subprocess.CREATE_NO_WINDOW
            proc = subprocess.run([str(exe), str(unit), *map(str, config), str(low), str(high)],
                                  check=False, capture_output=True, text=True, creationflags=flags)
            if proc.returncode:
                raise RuntimeError((job, proc.stdout, proc.stderr))
            data = proc.stdout
        else:
            data = name.read_text(encoding="ascii")
        rows = [tuple(map(int, line)) for line in csv.reader(data.splitlines())]
        if len(rows) != high-low+1:
            raise ValueError(job)
        for i, vals in enumerate(rows, low):
            if len(vals) != len(HEAD) or vals[:5] != (*config, i) or not 1 <= vals[5] <= 200:
                raise ValueError((job, vals))
        if not name.exists():
            tmp = name.with_suffix(".part")
            with tmp.open("w", encoding="ascii", newline="") as out_file:
                out_file.write(data)
                out_file.flush()
                os.fsync(out_file.fileno())
            tmp.replace(name)
        return rows

    def batch(pool, cases):
        futures = {pool.submit(run_piece, job): job for job in cases}
        total = []
        for i, f in enumerate(as_completed(futures), 1):
            rows = f.result()
            total.extend(rows)
            if i % 25 == 0 or i == len(futures) or len(futures) < 100:
                print(round(time.monotonic()-started, 1), i, "/", len(futures),
                      futures[f], "max", max(v[5] for v in rows), flush=True)
        return total

    # 分组使短、长运行均可在常量与空间开销可控的情况下向前推进。
    groups = {}
    for c in constraints:
        key = c[1] if c[1] < 10 else (c[1]//10)*10
        groups.setdefault(key, []).append(c)
    results = []
    with ThreadPoolExecutor(args.jobs) as pool:
        for key, group in groups.items():
            print("group", key, "configurations", len(group), flush=True)
            for k, s in sorted({(c[1], c[2]) for c in group}):
                constant(k, s)
            top = batch(pool, [(config, *REPS) for config in group])
            results.extend(top)
            cases = []
            for c in group:
                w, k, s, a = c
                end = max(5, max(v[5]-1 for v in top if v[:4] == c))
                chunk = args.chunk if k < 10 or large else max(100, args.chunk)
                for low in range(CENTERS[a], end, chunk):
                    cases.append((c, low, min(end, low+chunk)-1))
            if large:
                cases.sort(key=lambda v: -v[0][0])
            results.extend(batch(pool, cases))
    with (root / "all.csv").open("w", encoding="ascii", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(HEAD)
        writer.writerows(sorted(results))
    print("finished", args.mode, len(results), "max through", max(v[5] for v in results))


if __name__ == "__main__":
    main()
