"""用条件联合分布验证九个剩余斜率。所有向上取整均由整数幂比较确认。"""
from math import gcd, isqrt
import sys

import numpy as np
from envelope import constants, require
from grid import K, POT, atoms, divup, mesh_grid, safe, schedule, upper_rate

Q = 6561
MID = (Q-1)//2
XD = 10**6
PD = 10**7
TD = 10**6
RD = 10**8
CD = 10**12
BASE = 269
BD = 100
NEG = (-np.arange(Q)) % Q


def root_guess(guess, degree, num, den):
    """浮点数仅提供整数的初值。最后一个不等式成立才会返回。"""
    guess = int(guess)
    while guess > 0 and (guess-1)**degree*den >= num:
        guess -= 1
    while guess**degree*den < num:
        guess += 1
    require(guess >= 0, "negative root")
    return guess


def powers(data, denominator, exponent, degree, scale):
    # 输出 ceil(scale * (x/denominator) ** (exponent/degree))。
    scale_pow = scale**degree
    div = denominator**exponent
    approx = scale/denominator**(exponent/degree)

    def row(x):
        return root_guess(approx*x**(exponent/degree), degree,
                          scale_pow*x**exponent, div)

    return np.array([row(x) for x in data.ravel().tolist()],
                    dtype=np.int64).reshape(data.shape)


def digit_power(kind, m):
    d = 9*m+1
    raw = atoms(kind)
    return {a: root_guess(PD*(b/c)**((d+2)/d), d, PD**d*b**(d+2), c**(d+2))
            for a, (b, c) in raw.items()}


def shifted(inputs, weights, step):
    # 非循环卷积。填入位置 40*step-step*b，不会丢弃任何一端。
    safe(int(inputs.max())*sum(weights.values()))
    size = inputs.shape[1]
    result = np.zeros((len(inputs), size+80*step), dtype=np.int64)
    for a, c in weights.items():
        start = (40-a)*step
        result[:, start:start+size] += inputs*c
    return divup(result, PD)


def add_rotations(dst, src, indices):
    # 每一段至多 q 项，段内 j 两两不同。高级索引的写回不会碰撞。
    safe(int(dst.max())+2*int(src.max()))
    dst[..., indices[:Q]] += src[..., :Q]
    dst[..., indices[Q:]] += src[..., Q:]


def cost(total, score, degree):
    # 零列恰好没有支持，不参与计算或归一化。
    def one(a, b):
        if b == 0:
            return 0
        require(0 < b <= a, "label probability")
        return root_guess(TD*(a/b)**(2/degree), degree,
                          TD**degree*a*a, b*b)

    return np.array([one(a, b) for a, b in zip(total.tolist(), score.tolist())],
                    dtype=np.int64)


def bins(x, kind, m, v):
    """以 D=y-c 的整数值为标签。返回 Z，单位为 1/(XD*TD)。"""
    mod = Q//gcd(Q, v-1)
    require(mod in (1, 3, 9), "small labels")
    d = 9*m+1
    p = digit_power(kind, m)
    table = powers(x, K, d+2, d, XD)
    high = shifted(table, p, 81)
    groups = []
    total = np.zeros(Q, dtype=np.int64)
    for r in range(mod):
        low = {a: w for a, w in p.items() if a % mod == r}
        if not low:
            continue
        z = shifted(high, low, 1)
        require(z.shape[1] == 2*Q-1, "difference width")
        indices = (np.arange(2*Q-1)-MID-(v-1)*r) % Q
        safe(len(x)*int(z.max()))
        score = z.sum(axis=0)
        add_rotations(total, score, indices)
        groups.append((indices, z, score))
    require(int(total.min()) > 0, "label normalization")
    result = np.zeros_like(table)
    for indices, z, score in groups:
        weights = cost(total[indices], score, d)
        safe(int(z.max())*int(weights.max()))
        add_rotations(result, z*weights, indices)
    require(int(result.min()) > 0, "positive rotations")
    return result


def make_rows(z, parents, m):
    """R 的上界，参考底数 2.69。"""
    a, b = 9*m+1, 3*m+1
    common = RD**(2*b)*(POT*BD**8)**(3*b)
    denom = (XD*TD)**a*Q**b*BASE**(24*b)
    result = []
    for row, g in zip(z, parents.tolist()):
        den = denom*g**(3*b)
        guess = RD/(Q**0.5*(g/POT*(BASE/BD)**8)**1.5)
        result.append([root_guess(guess*(t/(XD*TD))**(a/(2*b)),
                                  2*b, common*t**a, den)
                       for t in row.tolist()])
    require(min(min(t) for t in result) > 0, "positive R")
    return np.array(result, dtype=np.int64)


def dot(x, y, shift):
    return sum(a*b for a, b in zip(x.tolist(), np.roll(y, -shift).tolist()))


def check_radix(x, y, width):
    # Cauchy-Schwarz 确保各个非负的循环系数也无进位。
    require(len(x) == len(y) == Q and min(x.min(), y.min()) >= 0, "shape")
    require(dot(x, x, 0)*dot(y, y, 0) < 2**(16*width), "radix")


def pack(x, width):
    require(width in (8, 16), "word size")
    if width == 8:
        return int.from_bytes(x.astype("<u8", copy=False).tobytes(), "little")
    a = np.zeros(2*Q, dtype="<u8")
    a[::2] = x
    return int.from_bytes(a.tobytes(), "little")


def fold(a, b, width):
    buf = (a*b).to_bytes(2*Q*width, "little")
    if width == 8:
        t = np.frombuffer(buf, dtype="<u8")
        return t[:Q]+t[Q:]
    require(width == 16, "width")
    u = [int.from_bytes(buf[i:i+16], "little") for i in range(0, len(buf), 16)]
    return [x+y for x, y in zip(u[:Q], u[Q:])]


def corr(x, y, width):
    check_radix(x, y, width)
    a = fold(pack(x[NEG], width), pack(y, width), width)
    for s in (0, 4, Q-4):
        require(int(a[s]) == dot(x, y, s), "cyclic orientation")
    return a


def correlations(rows):
    """返回每个锚点对所有搭档的逐坐标最大值，保留正负方向。"""
    norm = max(dot(w, w, 0) for w in rows)
    require(norm <= 2*RD**2 and int(rows.min()) > 0, "row radix")
    fw = [pack(w, 8) for w in rows]
    bw = [pack(w[NEG], 8) for w in rows]
    scale = 10**7
    size = len(rows)
    scores = np.zeros((size, size, Q), dtype=np.int64)
    for i in range(len(rows)):
        for k in range(i, len(rows)):
            a = fold(bw[i], fw[k], 8)
            if i == 0 and k in (0, 1, len(rows)-1):
                for s in (0, 1, 4, Q-4, Q//3):
                    require(int(a[s]) == dot(rows[i], rows[k], s), "orientation")
            # 先缩放到每单位 10^9，之后可用有符号 64 位整数检查乘积。
            row = divup(a.astype(np.int64), scale)
            scores[i, k] = row
            scores[k, i] = row[NEG]
    out = scores.max(axis=1)
    largest = out.max(axis=0)
    require(int(largest.max()) == divup(norm, scale) and
            np.array_equal(largest, largest[NEG]), "reflection")
    safe(int(largest.max())**2)
    require(int(out.min()) > 0, "zero correlation")
    # 每个方向独立分配上界。最终检查每个有序端点对的乘积覆盖，
    # 因此此处循环的收敛性与证书有效性无关。
    scores *= scores
    for _ in range(5 if size >= 49 else 1):
        rev = out[:, NEG].copy()
        tmp = np.empty_like(out)
        for i in range(size):
            tmp[i] = divup(scores[i], rev).max(axis=0)
        require(np.all(tmp <= out), "edge update")
        out = divup(out+tmp, 2)
    rev = out[:, NEG].copy()
    for i in range(size):
        require(np.all(out[i]*rev >= scores[i]), "edge cover")
    return out*scale, largest*scale


def allocate(local, common, m):
    # 每条边由两个端点和对面的锚点共同覆盖。
    # 取 D(a)>0 对称，令 A_x(a)^2 D(a) >= C_x(a)^(3m)。
    den = RD**(6*m)
    nums = CD**3
    out = []
    for x, d in zip(local.tolist(), common.tolist()):
        require(d > 0 and x > 0, "edge weights")
        val = divup(nums*x**(3*m), den*d)
        out.append(isqrt(val-1)+1)
    return np.array(out, dtype=np.int64)


def masses(rows, upper, largest, m):
    """倾斜因子相消。使用 AM-GM 上界后的分母为 RD^2 * CD^3。"""
    val = np.array([isqrt(sum(x*x for x in col))+1 for col in rows.T.tolist()],
                   dtype=np.int64)
    common = powers(largest, RD**2, m, 1, CD)
    result = []
    for x, current in zip(rows, upper):
        safe(int(x.max())**2)
        mixed = corr(divup(x*x, val), val, 8)
        local = allocate(current, common, m)
        # sum_b D_x(b) D(b-a) = sum_t D(t) D_x(t+a)
        pairs = corr(common, local, 16)
        result.append(sum(a*b*c for a, b, c in
                          zip(local.tolist(), mixed.tolist(), pairs)))
    return result


def settings(v, kind):
    if v == 1:
        return (11 if kind == "R" else 9), 1
    if v in (2188, 4375):
        return (14 if kind == "R" else 12), 2188
    return (18 if kind == "R" else 14), 730


def run(v, kind):
    m, group = settings(v, kind)
    knots = schedule()[kind+str(group)]
    print("start", v, kind, m, len(knots)-1, flush=True)
    x, g = mesh_grid(8, knots)
    z = bins(x, kind, m, v)
    rows = make_rows(z, g, m)
    upper, largest = correlations(rows)
    totals = masses(rows, upper, largest, m)
    num, den = max(totals), RD**2*CD**3
    power = 24*(3*m+1)
    rate = upper_rate(num*BASE**power, den*BD**power, power)
    print("joint", v, kind, m, len(knots)-1, totals.index(num), rate, num,
          int(upper[0, 4]), int(upper[0, -4]), flush=True)
    return rate


def main(args):
    constants()
    for v in (1, 2188, 4375, 730, 5833, 1459, 5104, 2917, 3646):
        for kind in ("R", "T"):
            if not args or kind+str(v) in args:
                run(v, kind)


if __name__ == "__main__":
    main(sys.argv[1:])
