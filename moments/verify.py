"""第九篇的完整复算与简查。--full 在本地重建包络和全部四张有限表。"""
import argparse
from fractions import Fraction as F
from pathlib import Path

import exponents
import rigor
import transfer
import weights

from rigor import DATA, require

ROOT = Path(__file__).resolve().parent


def recorded():
    rows = {}
    for line in (ROOT/"records.txt").read_text(encoding="ascii").splitlines():
        head, name, *fields = line.split()
        require(head == "transfer" and name in transfer.SIZES and name not in rows,
                "record name")
        mesh, count, width, v, i, rate, a, b = map(int, fields)
        h = transfer.SIZES[name]
        q = 3**h
        require(mesh == transfer.MESH[name] and count == q//3, "dimensions")
        require(width > 0 and 1 <= v <= q//2 and v % 3 != 0 and 0 <= i <= mesh//2,
                "endpoint")
        require(min(a, b, rate) > 0, "positive fraction")
        r = F(rate, transfer.RATE)
        require(F(rate-1, transfer.RATE)**(6*h) < F(a, b) <= r**(6*h),
                "rounded rate")
        rows[name] = (r, line)
    require(rows.keys() == transfer.SIZES.keys(), "incomplete")
    return rows


def rebuild(rows):
    from contextlib import redirect_stdout
    from io import StringIO
    rigor.verify(DATA)
    for case in transfer.SIZES:
        print("Rebuilding", case, flush=True)
        f = StringIO()
        with redirect_stdout(f):
            r = transfer.calculate(case)
        require(f.getvalue().strip() == rows[case][1], case)
        print("PASS", case, r, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true", help="rebuild every endpoint")
    args = ap.parse_args()
    rigor.constants()
    weights.scalar()
    exponents.check()
    rows = recorded()
    exponents.rates({k: r for k, (r, _) in rows.items()})
    if args.full:
        rebuild(rows)
        print("PASS: envelope, four transfers, scalar and exponents")
    else:
        print("PASS: scalar, recorded bounds and exponents. Use --full for the computation.")


if __name__ == "__main__":
    main()
