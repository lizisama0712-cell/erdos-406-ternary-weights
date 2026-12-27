"""核对普通三进制平移距离与平衡权重。仅用于示例和回归测试。"""

import argparse
import csv
import io
from pathlib import Path


DEFAULT = Path(__file__).resolve().parent.parent / "results" / "shifts.csv"
HEADER = ("n", "length", "nonzero", "delta1", "minimum", "first_shift",
          "balanced_weight_at_first_shift", "clean")


def ternary(x):
    """先返回最低位。"""
    digits = []
    while x:
        x, v = divmod(x, 3)
        digits.append(v)
    return digits


def balanced(x):
    w = 0
    while x:
        x, r = divmod(x+1, 3)
        w += r != 1
    return w


def padded(digits, shift):
    a = digits + [0]*shift
    b = [0]*shift + digits
    return sum(i != j for i, j in zip(a, b))


def equalities(digits):
    """逐对统计非零重叠。相同非零位减少两次错位，异值减少一次。"""
    support = [i for i, x in enumerate(digits) if x]
    scores = [2*len(support)]*(len(digits)+1)
    for j, b in enumerate(support):
        for a in support[:j]:
            scores[b-a] -= 1+(digits[a] == digits[b])
    return scores


def example(n):
    x = 2**n
    digits = ternary(x)
    length = len(digits)
    clean = 2 not in digits
    scores = equalities(digits)
    for p in range(1, length+1):
        delta = padded(digits, p)
        if delta != scores[p]:
            raise ArithmeticError((n, p, "distance"))
        w = balanced((3**p-1)*x)
        if w > 2*delta or (clean and w != delta):
            raise ArithmeticError((n, p, "balanced weight"))
    # p >= length 时两个非零支撑不再相交，检查区间包含该端点。
    minimum = min(scores[1:])
    best = scores.index(minimum, 1)
    if n == 12 and (scores[1], minimum, best) != (9, 5, 2):
        raise ArithmeticError("illustration")
    return (n, length, sum(bool(d) for d in digits), scores[1], minimum,
            best, balanced((3**best-1)*x), int(clean))


def make_table(last):
    target = io.StringIO()
    writer = csv.writer(target, lineterminator="\n")
    writer.writerow(HEADER)
    trials, clean = 0, []
    for n in range(last+1):
        row = example(n)
        trials += row[1]
        if row[-1]:
            clean.append(n)
        writer.writerow(row)
    print("Exponents checked", last+1)
    print("Shift comparisons", trials)
    print("Clean exponents in this sample", clean)
    return target.getvalue().encode("ascii")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--last", type=int, default=512)
    parser.add_argument("--output", type=Path,
                        help="write a new table instead of checking results/shifts.csv")
    args = parser.parse_args()
    if args.last < 0:
        parser.error("last must be nonnegative")
    data = make_table(args.last)
    if args.output:
        with args.output.open("xb") as out:
            out.write(data)
        print("Wrote", args.output)
    elif data != DEFAULT.read_bytes().replace(b"\r\n", b"\n"):
        raise SystemExit("The table differs from the recomputed examples.")
    else:
        print("The example table agrees with both methods.")


if __name__ == "__main__":
    main()
