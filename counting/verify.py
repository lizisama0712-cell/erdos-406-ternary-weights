"""默认核对连续不等式和摘要。加 --full 从头生成所有矩阵并与记录逐行比对。"""
import argparse
from contextlib import redirect_stdout
from io import StringIO

import envelope
import exponents
import scaling


def rebuild():
    import joint
    import regular

    lines = []
    for name, h, slopes in regular.groups():
        kinds = ("Z",) if name in ("inner", "outer") else ("R", "T")
        for kind in kinds:
            capture = StringIO()
            with redirect_stdout(capture):
                regular.run(name, h, slopes, kind)
            lines.append(capture.getvalue().splitlines()[-1])
            print("Rebuilt", name, kind, flush=True)
    for v in sorted(scaling.regular_groups()["joint"]):
        for kind in ("R", "T"):
            capture = StringIO()
            with redirect_stdout(capture):
                joint.run(v, kind)
            lines.append(capture.getvalue().splitlines()[-1])
            print("Rebuilt", v, kind, flush=True)
    expected = scaling.RECORDS.read_text(encoding="ascii").splitlines()
    for line in lines:
        envelope.require(line in expected, ("unmatched line", line))
    envelope.require(sorted(lines) == sorted(expected), "record set")
    print("All endpoint and joint maxima reproduced.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="rebuild matrices with NumPy")
    args = parser.parse_args()
    envelope.constants()
    for model in envelope.MODELS:
        envelope.verify(model)
    scaling.verify()
    exponents.check()
    if args.full:
        rebuild()
    else:
        print("Quick check only. Pass --full to recompute all matrix entries.")


if __name__ == "__main__":
    main()
