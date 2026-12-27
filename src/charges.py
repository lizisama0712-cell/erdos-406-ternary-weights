"""用分数重算计数论文的收缩常数。所有断言都在整数或有理数域中检查。"""
from fractions import Fraction as F

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify():
    # 参考文献 Camarero Vera, Result V, 第 8–9 节。
    r = F(5, 2)
    sizes = [2, 4, 9, 23, 59, 128]
    for i, m in enumerate(sizes):
        kappa = F(2*m-1, 3)
        require(1 <= kappa <= min(85, r**i), "radius inflation")
    charges = [13]*6 + [10, 9] + [8]*32
    require(sum(charges[5:]) == 288, "short classes")
    for j, c in enumerate(charges):
        kappa = F(2*sizes[min(5, j)]-1, 3)
        require(3*F(64, 25) + (5+F(2, 128))*kappa/r**j <= c, "short reset")
    require(85/r**40 <= F(1, 128), "tier scale")
    costs = [8, 13, 18, 24]
    starts = [5+t*(35+(t-1).bit_length()) for t in range(1, 6)]
    for t in range(1, 5):
        m = (3*t+8)//4
        require((2*m-1)*F(64, 25) + (2*m+1+F(m, 128))/128 <= costs[t-1],
                "initial tier reset")
    buys = [c*(b-a) for c, a, b in zip(costs, starts, starts[1:])]
    require(buys == [296, 507, 666, 1008], "tier budgets")
    # t ≥ 5 时，复位所需的倍数由一次式控制。只需检验一次项和常数项。
    require(2*F(64, 25) + (2+F(1, 128))/128 < 6, "slope")
    require(-F(64, 25)+F(1, 128) < 0, "intercept")
    gains = [F(765, 512), F(7, 4), F(17, 9), F(45, 23), F(117, 59), F(255, 128)]
    gains += [F(g-2, 2) for g in range(6, 13)]
    weights = [13]*5 + [288] + buys + [(25+2*g)*6*(g-3) for g in range(10, 13)]
    require(len(gains) == len(weights) == 13, "groups")
    require(min(gains)*F(3, 4) > 1, "strict descent")
    partial = F(0)
    for b, g in zip(weights, gains):
        upper = F(101 if g <= F(5, 2) else 102, 100)
        require(upper**100 >= g, "hundredth root")
        partial += b*upper/g**10
    require(partial < F(99724, 100000), "finite groups upper bound")
    # g≥13, h=g−2≥11。B_g≤30h²，h^0.99≥sqrt(h)>3。
    tail = F(30 * 2**10, 3 * 6 * 10**6)
    total = partial+tail
    require(total < F(999, 1000), "contraction")
    terminal = 2*F(16, 1024)**9 / (1-r**(-8))
    require(terminal < 1, "boundary classes")
    require(1+terminal+2000*total < 2000, "induction")
    print("Finite groups upper bound:", partial)
    print("Infinite tail upper bound:", tail)
    print("Total upper bound:", total, "< 999/1000")
    print("Boundary classes upper bound:", terminal, "< 1")
    print("All contraction checks passed for p = 999/100.")


if __name__ == "__main__":
    verify()
