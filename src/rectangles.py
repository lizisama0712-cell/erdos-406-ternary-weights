"""对第六篇的分叉、混合差和路径计数做独立的小规模整数检验。"""

from collections import defaultdict
from itertools import combinations, product
from math import prod


def require(value, detail):
    if not value:
        raise ValueError(detail)


def prefix_tree(values, depth):
    """列出每个真正分叉的结点。每条边的选择由该位三进制数字决定。"""
    require(len({x % 3 for x in values}) == 1, "varying units digit")
    require(len({x % 3**(depth+1) for x in values}) == len(values), "duplicates")
    all_nodes = []
    for k in range(1, depth+1):
        scale = 3**k
        nodes = defaultdict(lambda: defaultdict(list))
        for x in values:
            nodes[x % scale][(x // scale) % 3].append(x)
        for group in nodes.values():
            require(len(group) <= 2, ("ternary node", k))
            if len(group) == 2:
                u, v = group.values()
                all_nodes.append((k, u, v))
    return all_nodes


def digit(value, index):
    return value // 3**index % 3


def rectangle(xs, ys, depth, unit=1, shift=0):
    require(unit % 3 and xs and ys, "invalid inputs")
    values = {(x, y): unit*x*y + shift for x in xs for y in ys}
    for j in range(2*depth):
        require(len({digit(z, j) for z in values.values()}) <= 2, ("alphabet", j))
    rows = prefix_tree(xs, depth)
    cols = prefix_tree(ys, depth)
    require(not {k for k, _, _ in rows} & {l for l, _, _ in cols}, "common level")
    charges = defaultdict(int)
    first = {}
    last = {}
    for (k, a0, a1), (l, b0, b1) in product(rows, cols):
        s = k+l
        u, v = a0+a1, b0+b1

        def f(x, y):
            return digit(values[x, y], s)

        a, b, c, d = a0[0], a1[0], b0[0], b1[0]
        mixed = f(a, c) - f(b, c) - f(a, d) + f(b, d)
        require(mixed % 3 != 0, "first nonzero mixed difference")
        for j in range(s):
            lo = [digit(values[x, y], j) for x, y in product((a, b), (c, d))]
            require(lo[0]+lo[3] == lo[1]+lo[2], "lower digits")
        active_a = a0 if f(a, c) != f(a, d) else a1
        active_b = b0 if f(a, c) != f(b, c) else b1
        require(all(f(x, c) != f(x, d) for x in active_a), "inactive rows")
        require(all(f(a, y) != f(b, y) for y in active_b), "inactive columns")
        require(len({tuple(f(x, y) for y in v) for x in active_a}) == 1, "row")
        require(len({tuple(f(x, y) for x in u) for y in active_b}) == 1, "column")
        for x, y in product(u, v):
            key = x, y, s
            if x in active_a:
                first[key] = min(first.get(key, depth+1), k)
            if y in active_b:
                last[key] = max(last.get(key, 0), k)
        charges[s] += min(min(len(a0), len(a1))*len(v), min(len(b0), len(b1))*len(u))
    for key in first.keys() & last.keys():
        require(first[key] >= last[key], ("crossing", key))
    pairs = len(xs)*len(ys)
    require(all(v <= 2*pairs for v in charges.values()), "charge")
    return len(rows)*len(cols), pairs, len(first.keys() & last.keys())


def subsets_with_one(values):
    tail = [x for x in values if x != 1]
    for size in range(len(tail)+1):
        for subset in combinations(tail, size):
            yield (1, *subset)


def words(length):
    for bits in product((0, 1), repeat=length):
        yield sum(t*3**i for i, t in enumerate(bits))


def finite_rectangles():
    depth = 3
    base = [1+3*t for t in words(depth)]
    subsets = [v for v in subsets_with_one(base) if len(v) > 1]
    count = cells = nodes = double = 0
    allowed = set(words(2*depth))
    for xs, ys in product(subsets, repeat=2):
        if any(x*y % 3**(2*depth) not in allowed for x, y in product(xs, ys)):
            continue
        num, pairs, common = rectangle(xs, ys, depth)
        # 乘二将 0,1 变成 0,2。把低 2D 位逐位补到 2 得到另一对字母。
        rectangle(xs, ys, depth, 2)
        rectangle(xs, ys, depth, -1, -1)
        count += 1
        nodes += num
        cells += pairs
        double += common
    print("tested", len(subsets)**2, "pairs of subsets at D=3")
    print("retained", count, "cells", cells, "node pairs", nodes, "ties", double)
    require(count and double, "missing nontrivial tests")


def construction(m, length):
    depth = m*length
    xs = [1 + sum(3**(i+m*j) for i, j in enumerate(js, 1))
          for js in product(range(length), repeat=m-1)]
    ys = [1 + sum(e*3**(m*j) for j, e in enumerate(bits, 1))
          for bits in product((0, 1), repeat=length-1)]
    require(len(set(xs)) == length**(m-1), "row count")
    require(len(set(ys)) == 2**(length-1), "column count")
    for x, y in product(xs, ys):
        z = x*y
        while z:
            z, d = divmod(z, 3)
            require(d != 2, (x, y))
    nodes, pairs, ties = rectangle(xs, ys, depth)
    print("construction", m, length, len(xs), "by", len(ys), nodes, pairs, ties)


def unit_cubes(p):
    depth = 6*p*p
    ks = [4*p*p+2*p*i+i*i % p for i in range(p)]
    pair_sums = [i+j for i, j in combinations(ks, 2)]
    require(len(set(ks + pair_sums)) == p*(p+1)//2, "Sidon condition")
    scale = 3**(2*depth)
    terms = {k: 3**k for k in ks+pair_sums}
    vertices = set()
    for bits in product((0, 1), repeat=p):
        active = [k for k, b in zip(ks, bits, strict=True) if b]
        vertex = prod(1+terms[k] for k in active) % scale
        expected = 1+sum(terms[k] for k in active)
        expected += sum(terms[i+j] for i, j in combinations(active, 2))
        require(vertex == expected, (p, active))
        vertices.add(vertex)
    require(len(vertices) == 2**p, "collapsed cube")
    print("cube", p, "levels up to", depth, "vertices", len(vertices))



def ordinary_support(value):
    """按 120 位取余，逐位检查正整数，不使用十进制字符串转换。"""
    support = set()
    j = 0
    while value:
        value, part = divmod(value, 3**120)
        for i in range(120):
            if not part:
                break
            part, d = divmod(part, 3)
            require(d != 2, ("forbidden digit", j+i))
            if d:
                support.add(j+i)
        j += 120
    return support


def third_order():
    supports = [
        (0, 10096, 11598, 14697, 19201, 21461, 21887, 22194, 23438, 39144),
        (0, 13637, 14070, 18269, 18734, 19877, 19944, 24447, 27547, 39144),
        (0, 15412, 15706, 16951, 17258, 19267, 20411, 20876, 39144, 42758),
        (0, 39145),
    ]
    require(sum(s[1] for s in supports[:3]) == supports[3][1], "relation")
    generators = [sum(3**j for j in s) for s in supports]
    counts = []
    largest = 0
    for mask in range(16):
        x = prod(g for j, g in enumerate(generators) if mask & (1 << j))
        bits = ordinary_support(x)
        require((39144 in bits) == ((mask & 7).bit_count() == 1), mask)
        require((39145 in bits) == bool(mask & 8), mask)
        counts.append(len(bits))
        largest = max(largest, max(bits))
    require(counts == [1, 10, 10, 96, 10, 96, 96, 880, 2, 20, 20, 192, 20, 192,
                       192, 1760] and largest == 160191, "full cube")
    print("integer cube, largest position", largest, "digit sums", counts)

    # 单独计算有限窗幂例。只保证最低 10 位能通过。
    steps = [15140, 6576, 7776, 13122]
    require([min(ordinary_support(pow(2, d, 3**10)) - {0}) for d in steps]
            == [1, 2, 6, 9], "first differences")
    low = [1, 2542, 6598, 2200, 9478, 1084, 2953, 7303]
    for mask in range(16):
        n = sum(d for j, d in enumerate(steps) if mask & (1 << j))
        value = pow(2, n, 3**10)
        require(value == low[mask % 8] + (mask >> 3)*3**9, "finite cube")
        ordinary_support(value)
    require(sum((-1)**(3-i.bit_count()) * digit(x, 8) for i, x in enumerate(low))
            == 3, "third difference")
    print("finite test on powers of two, 16 vertices, precision 10")



def ordered_covers():
    """在一个非交换置换群的整数群环里验证覆盖公式和代表行不等式。"""
    from itertools import permutations
    from random import Random

    identity = (0, 1, 2, 3)
    perms = list(permutations(identity))
    random = Random(406)

    def mul(p, q):
        return tuple(p[i] for i in q)

    def inv(p):
        return tuple(p.index(i) for i in identity)

    def product_of(rows):
        x = identity
        for y in rows:
            x = mul(x, y)
        return x

    def add(current, perm, n):
        current[perm] = current.get(perm, 0) + n
        if not current[perm]:
            del current[perm]

    total = checked = 0
    for size in (2, 3, 4, 5):
        full = 2**size-1
        increments = [2**i for i in range(size-1)]+[1-2**(size-1)]

        def slope(mask):
            return sum(v for j, v in enumerate(increments) if mask & (1 << j))

        order = sorted(range(1, full+1), key=lambda m: (slope(m), m))
        require(all(slope(m) for m in range(1, full)), "strict slopes")
        for _ in range(7):
            g = [identity]+[random.choice(perms) for _ in order]
            b = {}
            for m in sorted(order, key=int.bit_count):
                proper = [k for k in order if k != m and k & m == k]
                at = order.index(m)
                left = product_of(b[k] for k in proper if order.index(k) < at)
                right = product_of(b[k] for k in proper if order.index(k) > at)
                b[m] = mul(inv(left), mul(g[m], inv(right)))
                require(product_of(b[k] for k in order if k & m == k) == g[m],
                        ("factorization", m))
                sums = {0: {identity: 1}}
                for k in proper:
                    out = {key: value.copy() for key, value in sums.items()}
                    for key, row in sums.items():
                        new = out.setdefault(key | k, {})
                        for p, count in row.items():
                            add(new, mul(p, b[k]), count)
                            add(new, p, -count)
                    sums = out
                # A_L + P_L(b_L-1)Q_L 应当等于 E_L。
                target = sums.get(m, {}).copy()
                add(target, g[m], 1)
                add(target, mul(left, right), -1)
                expected = {}
                for k in range(m+1):
                    if k & m == k:
                        add(expected, g[k], (-1)**((m ^ k).bit_count()))
                require(target == expected, ("inclusion-exclusion", m))
                total += 1
        if size > 4:
            continue
        for m in order:
            proper = [k for k in order if k != m and k & m == k]
            for mask in range(1, 1 << len(proper)):
                selected = [k for i, k in enumerate(proper) if mask & (1 << i)]
                union = 0
                for k in selected:
                    union |= k
                if union != m:
                    continue
                pivot = max([0] + [i for i, k in enumerate(selected) if slope(k) < 0])
                require(sum(i*slope(k) for i, k in enumerate(selected))
                        > sum(pivot*slope(k) for k in selected), "representatives")
                checked += 1
    print("group-ring identities", total, "proper covers", checked)


def main():
    finite_rectangles()
    # 含有同一位上两个匹配的例子，两个集合各有三种取值。
    rectangle((1, 4, 28), (1, 10, 82), 4)
    for m, length in [(2, 4), (3, 6), (4, 5)]:
        construction(m, length)
    for p in (3, 5, 7, 11):
        unit_cubes(p)
    third_order()
    ordered_covers()
    print("PASS: finite examples only")


if __name__ == "__main__":
    main()
