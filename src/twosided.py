"""第四篇的小规模精确算术复核。通用结论的证明在论文中。"""
from fractions import Fraction as F
from random import Random


def require(ok, *context):
    if not ok:
        raise ValueError(context)


def height(x):
    return max(abs(x.numerator), x.denominator)


def centered(v, modulus):
    return (v + modulus // 2) % modulus - modulus // 2


def digits(v, q):
    """按居中余数的差定义数位，偶数进制的平局向负侧取。"""
    result = []
    size, old = 1, 0
    while old != v:
        new = centered(v, q * size)
        require((new - old) % size == 0)
        result.append((new - old) // size)
        old, size = new, q * size
    return result


def check_positions(random):
    require(64 * 30**12 * 3**9 < 10**24)
    require(48**6 * 6 * 4 * 3 < 10**12)
    trials = 0
    for q in range(2, 17):
        for _ in range(240):
            terms = [(random.randint(-20, 20), random.randrange(42))
                     for _ in range(10)]
            value = abs(sum(c * q**i for c, i in terms))
            if value == 0:
                continue
            d = digits(value, q)
            require(value == sum(c * q**i for i, c in enumerate(d)))
            require(all(2 * abs(c) <= q for c in d))
            require(q**(len(d) - 1) <= 2 * value <= q**len(d))
            h = sum(abs(c) for c, _ in terms)
            j = 1
            while q**j <= 2 * h:
                j += 1
            for t, c in enumerate(d):
                if c:
                    require(any(e and t - j < i <= t for e, i in terms))
            trials += 1
    return trials


def progression(random):
    """对任意有符号和截断，验证两个方向的几何求和和参数配对。"""
    trials = 0
    for _ in range(1200):
        m = random.randint(8, 56)
        a = b = z = 0
        for _ in range(random.randint(1, 12)):
            sign = random.choice([-1, 1])
            step_sign = random.choice([-1, 1])
            p = random.randint(1, 18)
            start = random.randint(0, m + 10)
            count = random.randint(1, 24)
            length = min(count, (m - start) // p + 1)
            if length <= 0:
                continue
            d = m - start - (length - 1) * p
            e = d + length * p
            require(e + start == d + start + length * p == m + p)
            z += sum(sign * step_sign**i * 3**(start + p * i)
                     for i in range(length))
            a += sign * F(3**start - step_sign**length * 3**(start + p * length),
                          1 - step_sign * 3**p)
            b += sign * step_sign**(length - 1) * (
                F(1, 3**d) - F(step_sign**length, 3**e)
            ) / (1 - F(step_sign, 3**p))
            trials += 1
        require(a == z == b * 3**m)
    return trials


def generate(random):
    # 规则以 (种类, 参数, 参数) 表示。重复的底不允许再为重复规则。
    rules = [("digit", i, None) for i in range(3)]
    words = [str(i) for i in range(3)]
    for _ in range(13):
        a = random.randrange(len(words))
        if rules[a][0] != "repeat" and random.randrange(2):
            k = random.randint(2, 8)
            word = words[a] * k
            rule = ("repeat", a, k)
        else:
            b = random.randrange(len(words))
            word = words[a] + words[b]
            rule = ("concat", a, b)
        if len(word) <= 480:
            rules.append(rule)
            words.append(word)
    # 只保留从根可达的规则，按原有顺序重新编号。
    needed = {len(words) - 1}
    for i in reversed(range(len(words))):
        kind, a, b = rules[i]
        if i in needed and kind != "digit":
            needed.add(a)
            if kind == "concat":
                needed.add(b)
    indices = sorted(needed)
    new = {v: i for i, v in enumerate(indices)}
    changed = []
    for i in indices:
        kind, a, b = rules[i]
        if kind != "digit":
            a = new[a]
        if kind == "concat":
            b = new[b]
        changed.append((kind, a, b))
    return changed, [words[i] for i in indices]


def program(rules, words, high):
    lengths = list(map(len, words))
    marked = {1, lengths[-1]}
    uses = []
    for i, (kind, a, b) in enumerate(rules):
        if kind == "concat":
            multiplier = lengths[a if high else b]
            marked.update([lengths[i], max(lengths[a], lengths[b]), multiplier])
            uses.append(multiplier)
        if kind == "repeat":
            uses.extend([lengths[i], lengths[a]])
    ordered = sorted(marked)
    weights = {x: 1 for x in ordered}
    for u in uses:
        target = next(v for v in ordered if v >= u)
        weights[target] += 1
    require(sum(weights.values()) <= 3 * len(words))
    correct = [F(int(w, 3), 3**len(w) if high else 1) for w in words]
    hidden = 0

    for s, t in zip(ordered, ordered[1:]):
        value = []
        total = len(words) + 1 + sum(w * size for size, w in weights.items()
                                    if size <= s)

        def factor(j):
            power = 3**lengths[j]
            if lengths[j] > s:
                return F(0)
            return F(1, power) if high else F(power)

        for i, (kind, a, b) in enumerate(rules):
            if kind == "digit":
                y = correct[i]
            elif kind == "concat":
                j, k = (a, b) if high else (b, a)
                y = value[j] + factor(j) * value[k]
                if s < lengths[k] < t:
                    require(lengths[j] >= t)
                    hidden += 1
            else:
                y = value[a] * (1 - factor(i)) / (1 - factor(a))
            value.append(y)
            require(height(y) <= 3**(2 * total))
            if lengths[i] <= s:
                require(y == correct[i])
            if lengths[i] in marked:
                error = abs(correct[i] - y)
                if high:
                    require(error * 3**t <= 6**(i + 1))
                else:
                    require(error.numerator % 3**t == 0 and error.denominator % 3)
    return len(marked) - 1, hidden


def main():
    random = Random(406)
    print("Signed lists checked", check_positions(random))
    print("Retained progressions checked", progression(random))
    gaps = hidden = 0
    for _ in range(500):
        rules, words = generate(random)
        for high in (True, False):
            g, h = program(rules, words, high)
            gaps += g
            hidden += h
    require(hidden > 0)
    print("Program gaps checked", gaps, "uses inside unmarked gaps", hidden)
    print("PASS: finite checks only")


if __name__ == "__main__":
    main()
