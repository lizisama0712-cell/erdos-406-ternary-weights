"""第五篇的有限检验。子空间定理及其应用仍需数学审读。"""
from math import comb


def require(condition, context):
    if not condition:
        raise ArithmeticError(context)


def word(n):
    x = 2**n
    out = []
    while x:
        x, r = divmod(x, 3)
        out.append(r)
    return out


def equal_blocks(n, digits):
    # 枚举每对起点的最长匹配，含两段重叠与最低位起点。
    powers = [3**i for i in range(len(digits) + 1)]
    y = 2**n
    matches = overlaps = best = 0
    for i in range(len(digits)):
        for j in range(i + 1, len(digits)):
            g = 0
            while j + g < len(digits) and digits[i + g] == digits[j + g]:
                g += 1
            if not g:
                continue
            matches += 1
            overlaps += g > j - i
            best = max(best, g)
            x = powers[j - i] * y
            z = powers[j + g] * (y // powers[i + g] - y // powers[j + g])
            e = powers[j - i] * (y % powers[i]) - y % powers[j]
            require(x - y - z == e and abs(e) < powers[j], (n, i, j, g))
            require(all((x, -y, -z, x - y, x - z, -y - z, e)), "subsum")
            require(e % 3 != 0 and z % powers[j + g] == 0, "valuation")
    return matches, overlaps, best


def doubling(n, x):
    y = word(n + 1)
    carry = 0
    count = 0
    for a, b in zip(x, y):
        out, trit = divmod(2 * a + carry, 3)
        require(b == trit and b - 2 * a == carry - 3 * out, "doubling")
        require((b == 2 * a) == (carry == out == 0), "zero carries")
        require((b == 2 * a - 2) == (carry == out == 1), "one carries")
        count += carry == out
        carry = out
    require((len(y) == len(x) + 1) == bool(carry), "top digit")
    return count


def multiply(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    return product


def check_division():
    # 强制出现多重根和多个相互分离的组，核验每次整除时的系数范数。
    total = 0
    for order in range(1, 9):
        factor = [comb(order, i) * (-3)**(order - i) for i in range(order + 1)]
        for n in range(1, 50):
            p = [1, -2] + [0] * 24 + [2, 1]
            divided = multiply([1, -1], p)
            exact = sum(d * 3**i for i, d in enumerate(divided))
            y = word(n)
            poly = divided
            for _ in range(order):
                old = multiply([-3, 1], poly)
                require(sum(map(abs, old)) >= 2 * sum(map(abs, poly)), "norm")
                low = multiply(poly, y)
                high = multiply(old, y)
                require(high == multiply([-3, 1], low), "recurrence")
                poly = old
            require(poly == multiply(factor, divided), "power of T-3")
            value = sum(v * comb(i, order) * 3**(i - order)
                        for i, v in enumerate(poly) if i >= order)
            require(value == exact != 0, "removed roots")
            total += 1
    return total


def main():
    # 定理一的前导常数。网格至多 25/η² 个，每个区间至多 2log(216/η) 个尺度。
    m = 10**5 * 64 * 3**10 * 12**2
    require(6 + 25 * (1 + m) * 2 <= 10**16, "Theorem 1")
    matches = overlaps = carries = 0
    records = []
    for n in range(1, 257):
        trits = word(n)
        count, shared, best = equal_blocks(n, trits)
        matches += count
        overlaps += shared
        records.append((best, n))
        carries += doubling(n, trits)
    require(overlaps > 0 and word(8) == [1, 1, 1, 0, 0, 1], "coverage")
    print("Pairs with a common initial digit", matches, "overlapping", overlaps)
    print("Largest (repeat length, exponent) in this sample", max(records))
    print("Positions with equal incoming and outgoing carries", carries)
    print("Polynomial checks", check_division())
    print("PASS: finite examples only")


if __name__ == "__main__":
    main()
