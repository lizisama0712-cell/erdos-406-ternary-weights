"""只用 Python 大整数检查论文中的三个具体例子，不读取枚举表。"""
from check import bw, first_bad, require


def signed(positive, negative):
    require(len(set(positive+negative)) == len(positive)+len(negative), "overlap")
    return sum(3**j for j in positive)-sum(3**j for j in negative)


def verify(n, w, index):
    require(n > 8 and n % 2 == 0 and bw(n) == w, "weight or parity")
    require(first_bad(pow(2, n, 3**(index+1)), index+1) == index, "position")


def main():
    n = signed([51, 72, 90, 110, 111, 140, 144, 148, 192],
               [40, 42, 47, 57, 65, 96, 116, 142, 185])
    require(n % 3**40 == 0 and n % 3**41 != 0, "valuation")
    verify(n, 18, 203)
    print("Section 5. Weight 18, first 2 at 203.")
    t = signed([1, 3, 19, 28, 33, 38, 62, 85, 118, 138],
               [0, 5, 11, 22, 79, 99, 103, 114])
    for r in (142, 143, 216, 217):
        verify(2+3**r*t, 20, r+143)
    print("Section 5.1. Weight 20, four samples of the stable family.")
    t = 4929860692623865608922555603568318495109758672714519894
    x = 8+3**108*t
    m = 3**9+1
    require(t % 3 != 0 and bw(m*t) == 16 and bw(m*x) == 20, "product")
    verify(x, 44, 256)
    print("Section 11.1. First 2 at 256, tail product weight 16.")


if __name__ == "__main__":
    main()
