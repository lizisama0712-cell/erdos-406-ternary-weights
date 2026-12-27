"""按每个中心的平衡权重，重用六位程序计算归一化变量 t 的八位预算。"""
from pathlib import Path
import argparse
import csv
import subprocess
import sys
from run import FIELDS
from check import CENTERS, bw


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    rows = []
    for a in CENTERS:
        path = args.output / f"center_{a}"
        subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("run.py")),
                        str(args.binary), str(path), "--weight", str(8+bw(a)),
                        "--centers", str(a), "--jobs", "1"], check=True)
        with (path / "all.csv").open(encoding="ascii") as f:
            headers, *values = csv.reader(f)
            if tuple(headers) != FIELDS:
                raise ValueError("header")
            rows.extend(values)
    with (args.output / "all.csv").open("w", encoding="ascii", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(FIELDS)
        writer.writerows(rows)


if __name__ == "__main__":
    main()
