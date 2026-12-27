"""对比五位程序的完整小权重表。逐个枚举 t 的平衡位，不计算单位根。"""
import csv
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
from check import bw, CENTERS
from factors import generate
from exact import check_case


def oracle(a, r, m, w, cap=200):
    def visit(j, t):
        if j >= cap:
            raise ArithmeticError("unexpected survivor")
        bad = -1
        for d in (-1, 0, 1):
            if j == 0 and not d:
                continue
            z = t + d * 3**j
            if bw(m*z) > w:
                continue
            q = 3**(r+j+1)
            if pow(-2, a+z*3**r, 3*q)//q == 2:
                bad = max(j, bad)
            else:
                bad = max(visit(j+1, z), bad)
        return bad
    return visit(0, 0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary", type=Path)
    ap.add_argument("--weight", type=int, default=4)
    ap.add_argument("--prefix", type=Path, help="also check the direct product search")
    args = ap.parse_args()
    tested = 0
    with TemporaryDirectory(dir=".") as tmp:
        for k in (0, 1, 2, 4, 5, 7, 8, 9, 10, 15, 38, 41, 78):
            for s in ((0,) if k == 0 else (-1, 1)):
                path = Path(tmp) / "constants"
                generate(k, s, path)
                for a, lo in CENTERS.items():
                    for begin, end in ((lo, 8), (36, 37), (200, 201)):
                        vals = [args.weight, k, s, a, begin, end]
                        proc = subprocess.run([str(args.binary.resolve()), str(path),
                                               *map(str, vals)], check=True, text=True,
                                              capture_output=True)
                        lines = list(csv.reader(proc.stdout.splitlines()))
                        if len(lines) != end-begin+1:
                            raise ValueError("size")
                        if args.prefix:
                            test = subprocess.run([str(args.prefix.resolve()), *map(str, vals)],
                                                  check=True, text=True, capture_output=True)
                            four = list(csv.reader(test.stdout.splitlines()))
                            if len(four) != len(lines):
                                raise ValueError("direct product row count")
                        for i, line in enumerate(lines, begin):
                            w, kd, sd, ac, r, depth = map(int, line[:6])
                            if [w, kd, sd, ac, r] != vals[:4]+[i]:
                                raise ValueError("parameter mismatch")
                            last = oracle(a, r, 3**k-s, w)
                            f = 5-((r+1) % 5)
                            target = f + 5 * max(0, (last+5-f)//5)
                            if depth != target:
                                raise ValueError((line, last, target))
                            if args.prefix:
                                parameters, index, _ = check_case(four[i-begin])
                                if parameters != (w, k, s, a, r) or index != last:
                                    raise ValueError((parameters, index, last))
                            tested += 1
    print("Matches with direct digit recursion:", tested)


if __name__ == "__main__":
    main()
