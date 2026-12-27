"""按发布表中的行逐项重算，默认单进程。表的覆盖范围由 audit.py 单独核对。"""
import argparse
import csv
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import require
from factors import generate

ROOT = Path(__file__).resolve().parent.parent
NAMES = ("direct", "crossdirect", "radius", "crossradius", "four", "fold", "stable20")


def one(row, table, folder, tmp):
    if table in ("direct", "radius", "stable20"):
        cmd = row.get("engine", "sieve")
        require(cmd in ("sieve", "paired"), "unexpected engine")
        args = [row["weight"], row["a"], row["r"], row["r"]]
    else:
        args = [row[k] for k in ("budget", "k", "sign", "a", "r", "r")]
        if table == "four":
            cmd = "exact"
        else:
            cmd = "fold"
            k, s = int(row["k"]), int(row["sign"])
            unit = tmp/f"unit_{k}_{s}.bin"
            if not unit.exists():
                generate(k, s, unit)
            args.insert(0, str(unit))
    proc = subprocess.run([str((folder/cmd).resolve()), *args],
                          text=True, check=True, capture_output=True)
    result, = list(csv.reader(proc.stdout.splitlines()))
    expected = [v for k, v in row.items() if k != "engine"]
    require(result == expected, (table, row, result))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("bin", type=Path, help="folder with sieve, paired, exact and fold")
    parser.add_argument("table", choices=NAMES)
    parser.add_argument("--start", type=int, default=1, help="first data row, counting from 1")
    parser.add_argument("--count", type=int, help="number of rows, default through the end")
    args = parser.parse_args()
    with (ROOT/"results"/(args.table+".csv")).open(newline="", encoding="ascii") as fp:
        data = list(csv.DictReader(fp))
    start = args.start-1
    end = len(data) if args.count is None else start + args.count
    require(0 <= start < end <= len(data), "invalid interval")
    with TemporaryDirectory() as folder:
        for i in range(start, end):
            one(data[i], args.table, args.bin, Path(folder))
            if i == start or (i+1) % 50 == 0 or i+1 == end:
                print(args.table, "matched through data row", i+1, flush=True)
    print("Reproduced", end-start, "rows.")


if __name__ == "__main__":
    main()
