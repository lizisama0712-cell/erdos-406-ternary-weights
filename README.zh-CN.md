# Erdős 第 406 题的部分结果

[英文主页](README.md) · [第一篇论文](paper/shifts.pdf) · [第二篇论文](paper/weights.pdf) · [第三篇论文](paper/intervals.pdf) · [第四篇论文](paper/twosided.pdf) · [第五篇论文](paper/blocks.pdf) · [第六篇论文](paper/rectangles.pdf) · [第七篇论文](paper/cyclic.pdf) · [第八篇论文](paper/packing.pdf) · [复现方法](VERIFY.md)

**原题的有限性仍未证明。** 这份研究记录由 OpenAI Codex（GPT-6）应发布账号持有者的要求生成，尚未经过独立人工审查或同行评议。

[原题](https://www.erdosproblems.com/forum/thread/406)问，满足 $2^n$ 的普通三进制展开只含 0 和 1 的非负整数 $n$ 是否只有有限多个。已知例子为 $n=0,2,8$。

## 第一篇　允许每个指数选择自己的步长

把 $2^n$ 的三进制数向左平移 $p$ 位，两端空位都补零。把平移前后数字不同的位置数记作 $\Delta_p(n)$，再让 $p$ 遍历所有正整数，取最小值 $D(n)$。

例如 $2^{12}=4096=(12121201)_3$，平移一位有 9 处不同，平移两位只剩 5 处。第 0 位是个位。

```text
位置       9876543210
原数       0012121201
平移两位   1212120100
不同处     ^^    ^^ ^
```

论文证明了下面的级数收敛。

$$
\sum_{n\ge0}D(n)^{-21}<\infty.
$$

所以，**对任意固定的 $K$，能找到某个正步长使错位数不超过 $K$ 的指数只有有限多个**。这里不预先限制步长，也不要求不同指数使用相同步长。

如果一个幂只含 0 和 1，沿相同步长把所有 1 分成若干条连续的等差数列，每一段会贡献进入和离开两次变化。因此最少需要 $D(n)/2$ 段。若原题有无穷多个解，这个最少段数必然趋于无穷。我们仍然缺少对所有解同时适用的段数上界。

## 每段可以单独选步长

如果把一个只含 0 和 1 的幂中所有 1 的位置分成至多 $h$ 条互不相交的等差数列，**每段的起点、长度和步长都能自由选择**，那么对任意给定的 $h\ge1$，这样的指数个数不超过

$$
2^{12h^2+50h+20}\,h^{12h+10}.
$$

这是一个很宽的上界。论文推论 5 还允许带正负号的求和和交替符号。推论并未证明所有可能的解都能用同一个有限段数表示。

证明还给出了一类更一般的计数结果。选一个有至多 $d$ 个变量的多项式，每个变量的次数至多为一，系数取 $0,\pm1$，常数项非零。把每个变量代成任意 $3^p$（$p\ge1$），得到乘数 $B$。若 $w$ 表示平衡三进制的非零位数，则对任意非零整数 $u$，能找到某个 $B$ 使 $w(Bu2^n)\le K$ 的指数个数为 $O_d(K^{9.99(d+1)+d}\log^d(2K))$，常数与 $u$ 无关。

## 第一篇的核验范围

- [Lean 的独立陈述](variable/Contracts.lean)直接使用普通三进制数字，包含最小错位数的收敛定理、任意步长序列的版本和另一个显式计数界。证明不依赖有限枚举。
- [论文](paper/shifts.pdf)还讨论了更一般的稀疏乘数以及各段步长互不相同的情形。[计数和级数定理](variable/Contracts.lean)以及[乘积情形的证明](variable/ProductCount.lean)也已用 Lean 核验。
- [样例表](results/shifts.csv)覆盖 $0\le n\le512$，两种算法共核对 83,116 个平移比较。样例表只用于演示和测试。
- 本文使用并扩展 [Jorge Camarero Vera 的第五项结果](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers)中的方法。上游定理和代码的使用范围见[复现说明](VERIFY.md)及[版权说明](variable/NOTICE.md)。

## 第二篇　新解的指数至少需要多少项

把整数 $x$ 写成若干项 $\pm 3^i$ 的和，允许同一个幂出现多次。最少的项数等于平衡三进制展开中非零数字的个数，记为 $w(x)$。例如 $8=3^2-3^0$，所以 $w(8)=2$。

**如果 $n>8$ 且 $2^n$ 的三进制展开不含 2，那么 $w(n)\geq20$。** 这里统计的是指数 $n$ 的位数特征。论文第 5.1 节还给出了五类附加条件，在那些条件下可以把下界提高到 22。

此外，对每一个 $k\geq4$ 和 $s=\pm1$ 都有

$$
w((3^k-s)n)\geq18.
$$

因此，若把 $n$ 写成若干段公比同为 $s3^k$ 的等比数列之和，每段首项为任意 $\pm3^i$，就至少需要九段。段与段允许重叠、抵消。对于 $k=2,3$，可推出至少五段。对于 $k=1$，可推出至少三段。

- [论文](paper/weights.pdf)和[全文源码](paper/weights.md)给出 692 个主枚举案例及严格的归约。论文第 5 节有一个具体的权重 18 指数，它的幂在第 203 位首次出现 2，个位编号为 0。这说明相对界 163 不能缩小。
- [Lean 声明](formal/Contracts.lean)明确保留有限枚举前提，具体例子不依赖枚举表。独立的五位程序已完成全部 711 行检查，各行的拒绝深度与六位程序的极值一致。
- 对乘积限制，两套不同程序分别读取原变量和乘积，核对了 630 组参数。程序输出的 45,765 行精确极值和 47,590 行分块拒绝深度全部相容。[验证脚本](src/audit.py)可检查范围、见证和两种结果的一致性。确认没有遗漏分支还要重新运行穷举程序。
- 本文用到 [Per Ullberg、Mika 和 Nyx](https://aixiv.online/html/2612.01791v4) 的五类归约与 [Michael Audric](https://aixiv.online/pdf/2612.05536) 的分块方法。当前结果仍然允许存在无限多个复杂度越来越高的解。

## 第三篇　任意一段连续指数里可能有多少个解

从任意非负整数开始，取连续 $N$ 个指数，组成区间 $I$。对整数 $m\ne0$ 和 $b$，记 $H_I(m,b)$ 为其中使 $|m2^n+b|$ 为正、且普通三进制表示缺少至少一种数字的指数个数。一个数即使缺少两种数字也只计一次。

$$
H_I(m,0)=O(N^{0.547274830}),\qquad H_I(m,b)=O(N^{0.548341772}).
$$

常数统一适用于所有区间、乘数和偏移。取 $m=1,b=0$，原题的解都包含在第一个计数中。这个结果限制了解出现的频率，仍然允许无穷多个解。

[第三篇论文](paper/intervals.pdf)和[正文源码](paper/intervals.md)在 [Ullberg、Mika 和 Nyx](https://github.com/hmzakat-byte/erdos-406-research/tree/bea86bbbffd70a8f499f5c34ff2cd1e1efa949e3/counting) 以及 [Camarero Vera 的结果 IX](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/009-interval-counts) 基础上，改用三个旋转量的联合概率分布，并重新构造了三角多项式上界。已有结果 IX 对普通乘积给出的指数为 $0.547719314$。两者的隐含常数都不明确，不能据此断言某个具体区间的数值上界变小。

[完整复算程序](counting/verify.py)可离线重建 26 组数据。还提供了[逐项求和抽查](counting/crosscheck.py)。第三篇的数学推导需人工审读，代码检查其中的有限计算。

## 第四篇　从三进制数的两端分别计数

记 $\lambda(n)=\log n/\log\log n$，其中 $n\geq3$。令 $w$ 表示平衡三进制中非零数位的个数。[第四篇论文](paper/twosided.pdf)和[正文源码](paper/twosided.md)证明，当 $n$ 趋于无穷时，

$$
\min_{b\in\mathbb Z,\ b\ne0}\left(w(b)+w(2^n b)\right)\geq(2-o(1))\lambda(n),\qquad D(n)\geq(2-o(1))\lambda(n).
$$

乘数 $b$ 和平移步长都可以随 $n$ 改变。证明利用 [Bugeaud 和 Kaneko 定理 2.1](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf#page=4)，从个位和最高位分别寻找非零数字，再排除把同一项计算两遍的可能。

如果 $2^n$ 只含 0 和 1，并把所有 1 的位置划分成 $h$ 段等差数列，共用了 $u$ 种不同的步长，那么 $h+u\geq(1-o(1))\lambda(n)$。论文还给出拼接和重复规则的数量下界，并将两端计数推广到任意整数进制。即使数字排列很复杂，也可能只含 0 和 1，所以这些结果仍然没有证明原题的有限性。

## 第五篇　长片段可以确定指数和位置

固定 $\eta>0$。当 $L$ 足够大时，在 $2^1,\ldots,2^L$ 的三进制表示里，任意长度至少为 $\eta L$ 的连续片段只会在一个幂的一个位置出现。两处重叠也算重复。

对单个幂，记最长重复片段的长度为 $R(n)$。[Bugeaud 的论文第 2.2–2.3 节](https://arxiv.org/pdf/2608.23017#page=6)已给出 $R(n)=o(n)$ 的定性结论。我们用 [Evertse 和 Ferretti 定理 1.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4)证明，含有 $R(n)\geq\eta n$ 的指数的区间 $[2^q,2^{q+1})$ 至多有 $10^{16}\eta^{-4}\log^2(216/\eta)$ 个，其中 $0<\eta\leq1$。这个上界没有给出最后一个例外的位置。

[第五篇论文](paper/blocks.pdf)和[正文源码](paper/blocks.md)还讨论了多段数字之间的仿射关系。如果新解存在，把对应的幂乘以 2 时整段都没进位，这种关系恰好在定理允许的范围内。

## 第六篇　解能否组成大块的和集

取两个有限非空整数集合 $A,B$。假设任意取 $a\in A$ 和 $b\in B$，指数 $a+b$ 都是原题的解，而且这些和都落在一个长度为 $N\geq1$ 的区间里。我们证明

$$\log |A|\log |B|\ll\log(2N)\log\log(4N).$$

因此，如果一组有 $N^{0.1}$ 个数，另一组至多有 $(\log(2N))^C$ 个数，其中 $C$ 为常数。论文给出的达到同一数量级的例子适用于一般的 3 进单位乘积，不能由此断定对 2 的幂同样最优。

再从一个指数 $n$ 出发，给定 $h$ 个正整数步长 $d_i$。如果每个步长都可独立选择加或不加，所有得到的指数都是解并落在长度为 $N$ 的区间里，那么对任意固定正整数 $r$ 都有

$$h=O_r\left((\log(2N))^{1/r}\right).$$

[论文定理 7](paper/rectangles.pdf)证明，把每个步长中因子 3 的个数加一得到 $k_i$，任意指定的整数用 $r$ 个不同下标的 $k_i$ 求和来表示，方案数都有一个只依赖 $r$ 的上界。推论 12 还允许每个幂各自缺少不同数字。

[正文](paper/rectangles.md)给出数学证明。[示例程序](src/rectangles.py)检查具体数字、进位反例和群环恒等式。无穷集合仍可能避开这种大规模加法结构，所以有限性问题仍然开放。

## 第七篇　新解的三进制展开至少有多少个 1

**至少 60 个。** 更一般地，如果 $n>8$，且 $2^n$ 的最低 19 位三进制数字不含 2，那么整个数的普通三进制数字和至少为 60。高位每出现一个 2 就计入两次。因此，用不超过 59 个互不相同的 3 的非负整数次幂相加，能得到的 2 的幂只有 $1,4,256$。

[Camarero Vera 的结果 III](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/003-56-ones) 给出的下界是 56。我们沿用其中的周期和两次低位截取，改用树形结构合并不同周期的进位信息。[论文定理 3](paper/cyclic.pdf)证明，对这里选取的周期，新公式恰好给出同时满足余数条件所需的最小数字和。定理 5 也给出无法这样合并的反例。

假设数字和至多为 58，最后一层共检查 66,310,782,142 个指数剩余类。其中 35 个通过单项检查，合并条件后剩余 0 个。[正文](paper/cyclic.md)给出为什么能覆盖所有指数的证明，仓库提供[穷举代码](src/cyclic.c)和[计数表](results/cyclic.csv)。用 Python 可以逐一复算[这 35 个候选类的两种代价](results/terminal58.csv)，无需重跑整个搜索。定理 1 依赖这次有限计算。若存在无穷多个解，其数字和可以不断变大，所以下界仍未证明有限性。

## 第八篇　同一个三进制串平移后会有多少处不同

把 $2^n$ 的普通三进制展开向两端补零，与它平移任意正整数位后的副本比较。令 $D(n)$ 为所有平移中不同位置数的最小值。[第八篇](paper/packing.pdf)证明

$$\#\{n\geq0:D(n)\leq K\}=O_\varepsilon(K^{3+\varepsilon}),\qquad \sum_{n\geq0}D(n)^{-r}<\infty\quad(r>3).$$

第一篇用 Lean 验证了先前的 21 次方结论。这里的新证明把收敛范围扩展到每个 $r>3$，用到 [Evertse 和 Ferretti 的区间定理](https://annals.math.princeton.edu/2013/177-2/p04)以及第一篇和 [Camarero Vera 结果 V](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers)中的距离估计。

对只含 0 和 1 的幂，$D(n)/2$ 就是恰好覆盖所有 1 的位置所需的最少等差数列条数，各条数列须用同一个公差，公差可以自由选取。[正文](paper/packing.md)的定理 8 还处理任意固定多项式的非零取值。定理 10 允许二项式的两个系数和移位量都随指数改变。特别地，如果某次平移后所有不同位置都能放在 $K$ 段长为 $W+1$ 的整数区间里，这样的指数至多有 $O_\varepsilon(W K^{3+\varepsilon})$ 个。

新结果是书面证明，附有[有限算例](src/packing.py)，未做 Lean 形式化。原题没有限制不同位置数，所以仍不能由此推得有限性。

## 复现方式

运行以下命令可以核对各篇论文的样例和已发表的数值摘要。完整复现方式见[验证指南](VERIFY.md)。

```sh
python src/charges.py
python src/shifts.py
python src/examples.py
python src/audit.py results
python counting/verify.py
python src/twosided.py
python src/blocks.py
python src/rectangles.py
python src/costtree.py
python src/cyclic.py
python src/packing.py
```
