"""第七篇。按旋转正余数构建树，再用广度优先搜索核对小模数的全体余数。"""

from collections import deque
from math import gcd, lcm


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def project(nums, d, base):
    """分母从 base**e-1 改成 base**d-1，输出整数分子。"""
    e = len(nums)
    require(e % d == 0, (d, e))
    factor = (base**e - 1) // (base**d - 1)
    out = []
    for i in range(d):
        val, rem = divmod(sum(nums[i::d]), factor)
        require(rem == 0, ("nonintegral numerator", d, e))
        out.append(val)
    return out


def evaluate(y, tree, base):
    """返回子树长度的最小公倍数和达到下界时的各相位价格分子。"""
    if isinstance(tree, int):
        k = tree
        m = base**k - 1
        x = y % m
        nums = []
        for _ in range(k):
            nums.append(x or m)
            x = x * base % m
        return k, nums
    left, right = tree
    a, p = evaluate(y, left, base)
    b, q = evaluate(y, right, base)
    d = gcd(a, b)
    u = project(p, d, base)
    v = project(q, d, base)
    m = base**d - 1
    require(all((r-s) % m == 0 for r, s in zip(u, v, strict=True)), "phases")
    z = [max(r, s) for r, s in zip(u, v, strict=True)]
    require(all(base*z[i-1] >= z[i] for i in range(d)), "negative count")
    return lcm(a, b), z


def minimum(y, tree, base=3):
    _, nums = evaluate(y, tree, base)
    val, rem = divmod((base-1)*sum(nums), base**len(nums) - 1)
    require(rem == 0 and val > 0, ("minimum", y, tree))
    return val


def leaves(tree):
    if isinstance(tree, int):
        return [tree]
    return leaves(tree[0]) + leaves(tree[1])


def breadth_first(base, lengths):
    """最短非空路径，包括余数为零的情况。"""
    m = lcm(*(base**k - 1 for k in lengths))
    steps = sorted({pow(base, i, m) for i in range(lcm(*lengths))})
    dist = [0] * m
    queue = deque(steps)
    for x in steps:
        dist[x] = 1
    while queue:
        x = queue.popleft()
        for step in steps:
            z = (x + step) % m
            if not dist[z]:
                dist[z] = dist[x] + 1
                queue.append(z)
    require(min(dist) > 0, "unreachable")
    return dist


def examples():
    cases = [(2, (1, 1)), (2, ((4, 6), 5)), (3, (3, 6)),
             (3, (4, 6)), (3, ((3, 4), 5)), (4, (2, 3))]
    total = 0
    for base, tree in cases:
        dist = breadth_first(base, leaves(tree))
        for y, actual in enumerate(dist):
            predicted = minimum(y, tree, base)
            require(actual == predicted, (tree, base, y, actual, predicted))
        total += len(dist)
        print("base", base, "tree", tree, "residues", len(dist),
              "maximum", max(dist))
    y = 26080144
    require([minimum(y, k) for k in (8, 10, 12)] == [8, 10, 8], "leaves")
    require(minimum(y, (8, 12)) == 10, "pair")
    require(minimum(y, ((8, 12), 10)) == 12, "triple")
    print("PASS:", total, "minimum costs by breadth-first search and Section 7")


if __name__ == "__main__":
    examples()
