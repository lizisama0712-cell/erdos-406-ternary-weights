# Partial results on Erdős problem 406

[中文说明](README.zh-CN.md) · [I. Shifts](paper/shifts.pdf) · [II. Exponents](paper/weights.pdf) · [III. Intervals](paper/intervals.pdf) · [IV. Two ends](paper/twosided.pdf) · [V. Blocks](paper/blocks.pdf) · [VI. Sumsets](paper/rectangles.pdf) · [VII. Ones](paper/cyclic.pdf) · [VIII. Packing](paper/packing.pdf) · [IX. Moments](paper/moments.pdf) · [X. Progressions](paper/progressions.pdf) · [XI. Mismatches](paper/cross.pdf) · [XII. Simultaneous tests](paper/graph.pdf) · [Reproduction](VERIFY.md)

**Status** — AI-generated, unrefereed research. The original finiteness question remains open.

[Erdős problem 406](https://www.erdosproblems.com/forum/thread/406) asks whether only finitely many exponents $n\geq0$ have the property that every ordinary ternary digit of $2^n$ belongs to $\{0,1\}$. Call such a power clean. The exponents $0,2,8$ give the familiar examples.

### Direct implications for the original problem

| Necessary condition or bound | Proof |
|---|---|
| Every further clean $2^n$ with $n>8$ has at least 60 ones. | [VII](paper/cyclic.pdf) |
| Its exponent $n$ has at least 20 nonzero balanced ternary digits. | [II](paper/weights.pdf) |
| Any $N$ consecutive nonnegative exponents contain $O(N^{0.5395})$ clean powers. | [IX](paper/moments.pdf) |
| Any $M$-term arithmetic progression of nonzero step contains $O(M^{0.542})$ solutions uniformly in its step. | [X](paper/progressions.pdf) |
| At most $O_\epsilon(h^{7/3+\epsilon})$ clean powers have at most $h$ runs of ones at a common step chosen for each power. | [XI](paper/cross.pdf) |
| A fixed pair of distinct offsets has $O(M^{\log_3\varphi})$ simultaneous solutions in $M$ progression trials of nonzero step, with $\varphi=(1+\sqrt5)/2$. | [XII](paper/graph.pdf) |
| For each fixed $h$, only finitely many clean powers have their ones partitioned into at most $h$ arithmetic progressions of arbitrary steps. | [I](paper/shifts.pdf) |

The bounds allow an infinite sparse set of exceptions. Each note separates the scope of the proof from the accompanying computation.

## I. Counting powers of two with few mismatches under a ternary shift

Extend the ternary digits $b_i(n)$ of $2^n$ by zero in both directions. For a positive shift $p$, count changes at every position, including both ends. Let

$$
\Delta_p(n)=\#\{i\in\mathbb Z:b_i(n)\ne b_{i-p}(n)\},\qquad D(n)=\min_{p\ge1}\Delta_p(n).
$$

**The shift is allowed to depend on the exponent, with no bound on its size.** We prove

$$
\sum_{n\ge0}\frac{1}{D(n)^{21}}<\infty.
$$

Consequently only finitely many exponents admit a shift with at most $K$ mismatches, for each fixed $K$. The general multiplier theorem gives a count of order $O(K^{20.98}\log(2K))$ for $K\ge1$. For a clean power, $D(n)/2$ is the least number of runs of ones along residue classes when the common step is free. The argument supplies no constant upper bound on that number for all clean powers.

For instance, $2^{12}=(12121201)_3$. Shifting by one produces nine differences, while shifting by two produces five. Both ends count.

| Word | 9 | 8 | 7 | 6 | 5 | 4 | 3 | 2 | 1 | 0 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Original | 0 | 0 | 1 | 2 | 1 | 2 | 1 | 2 | 0 | 1 |
| Shift by two | 1 | 2 | 1 | 2 | 1 | 2 | 0 | 1 | 0 | 0 |
| Different | × | × | | | | | × | × | | × |

## Progressions can have different steps

Suppose the positions of all the ones of a clean power can be partitioned into at most $h$ arithmetic progressions. Their lengths, starts and steps can all be chosen separately. For $h\ge1$, the number of such exponents is at most

$$
2^{12h^2+50h+20}\,h^{12h+10}.
$$

[Corollary 5](paper/shifts.pdf) and [`independent_progressions`](variable/Contracts.lean) allow signed sums and alternating signs as well. This only bounds the count at each fixed complexity. The constants are large.

More generally, write $w$ for balanced ternary weight. Take any polynomial with coefficients $0,\pm1$, nonzero constant coefficient, at most $d$ variables and degree at most one in each variable. Evaluate it at arbitrary positive powers of three to get a multiplier $B$. For each nonzero integer $u$, count the exponents $n$ for which **some** such multiplier has $w(Bu2^n)\le K$. Theorem 2 bounds this count by

$$
O_d\!\left(K^{9.99(d+1)+d}\log^d(2K)\right),
$$

uniformly in $u$. The inverse moment of order $10+11d$ of the least such weight is uniformly bounded. The allowed class includes products with at most $d$ nonconstant terms in total across their factors.

## Formal evidence for Note I

| Statement | Verification |
| --- | --- |
| Inverse 21st moment for the minimizing shift and for every sequence of positive shifts | Lean 4.36.0, [`best_shift_series` and `arbitrary_shifts`](variable/Contracts.lean) |
| A second, explicit bound of order $K^{22}\log(2K)$ | Lean 4.36.0, [`all_shifts`](variable/Contracts.lean) |
| Multilinear multipliers and products of sparse factors | Lean 4.36.0, [count and inverse moment](variable/Contracts.lean) and [product specialization](variable/ProductCount.lean) |
| Signed sums of progressions with unrelated steps | Lean 4.36.0, [`independent_progressions`](variable/Contracts.lean) |
| Rational inequalities and 83,116 sample shift comparisons | [Arithmetic checks](src/charges.py) and [examples](src/shifts.py) |

The Lean results above use no finite enumeration tables. The proof adapts the packing method of [Jorge Camarero Vera, Result V](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers), which treats fixed and bounded shifts. The low-word argument removes the shift bound. Its dependencies and the [third-party notice](variable/NOTICE.md) are included in the verification guide.

## II. How many signed powers of three must an exponent use?

For an integer $x$, write $w(x)$ for the number of nonzero digits in balanced ternary, with digits $-1,0,1$. This equals the minimum number of terms $\pm3^i$ needed to sum to $x$, including representations with repeated powers.

**If $n>8$ and $2^n$ is clean then $w(n)\geq20$.** The bound rises to 22 in the large-valuation classes of §5.1. Here the weight refers to the exponent $n$. These results use exhaustive finite tests. The weight-eighteen exclusion uses 692 cases and a sharp offset of 163 from a normalized valuation $r$.

There is also a restriction on repeated blocks. For every $k\geq4$ and $s\in\{-1,1\}$ we obtain

$$
w((3^k-s)n)\geq18.
$$

In particular any signed sum of geometric segments with a common ratio $s3^k$ representing such an $n$ uses at least nine segments. The argument yields lower bounds of five segments at $k=2,3$ and three at $k=1$. For $k\geq163$ the weight bound is at least 34.

- The [manuscript](paper/weights.pdf) and [source](paper/weights.md) describe the five centers, a sharp example, both product searches and the ranges tested.
- [Lean statements](formal/Contracts.lean) have explicit finite premises for the exclusions. The example with its first 2 at position 203 is checked without those premises.
- The six-trit weight-eighteen computation is complete. A full five-trit check agrees on all 711 rejection depths. Two product programs agree across 630 configurations. The [table audit](src/audit.py) checks coverage, witnesses and agreement. To check exhaustiveness, rerun the [enumerators](src/replay.py).

This extends the methods of [Per Ullberg, Mika and Nyx](https://aixiv.online/html/2612.01791v4) and [Michael Audric](https://aixiv.online/pdf/2612.05536). The bounds on exponents in Note II and the counting statements for the ternary words of powers in Note I have different hypotheses and proofs.

## III. How many exponents can occur in an interval?

Fix a positive integer $N$ and any interval $I$ of $N$ consecutive nonnegative integers. Let $H_I(m,b)$ count the indices $n\in I$ for which $|m2^n+b|$ is positive and omits at least one ordinary ternary digit. A number that omits two digits is counted once. For all integers $m\ne0$ and $b$ we obtain

$$
H_I(m,0)\ll N^{0.547274830},\qquad H_I(m,b)\ll N^{0.548341772}.
$$

The constants are independent of $I,m,b$. The [paper](paper/intervals.pdf) and its [source](paper/intervals.md) give an interpolation between the estimates and two theorems about translated 3-adic targets. The first estimate includes every exponent relevant to the original problem. It has an unspecified constant and allows infinitely many solutions.

The argument builds on [Ullberg, Mika and Nyx](https://github.com/hmzakat-byte/erdos-406-research/tree/bea86bbbffd70a8f499f5c34ff2cd1e1efa949e3/counting) and [Camarero Vera, Result IX](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/009-interval-counts), which gives $0.547719314$ for ordinary products. The new proof uses a joint probability law for three rotations, directed inequalities for pairs, a different trigonometric majorant and linear interpolation between knots. See [notes on the calculation](counting/NOTICE.md).

The [full computation](counting/verify.py) uses NumPy. Its 26 recorded comparisons, all endpoint maxima and the continuous majorant can be checked offline. The infinite argument is a written proof.

## IV. Reading the ternary expansion from both ends

Let $\lambda(n)=\log n/\log\log n$ for $n\geq3$. Write $w$ for balanced ternary weight. Using a real and a 3-adic estimate for logarithms from [Bugeaud and Kaneko, Theorem 2.1](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf#page=4), we prove

$$
\min_{b\in\mathbb Z,\ b\ne0}\left(w(b)+w(2^n b)\right)\geq (2-o(1))\lambda(n),\qquad D(n)\geq(2-o(1))\lambda(n).
$$

Here $b$ and the shift defining $D$ can be chosen separately for every $n$. The proof forces nonzero digits at geometrically separated distances from each end of at least one of the two words. It counts distinct contributing terms even when one word is short.

If a clean power has a partition of its ones into $h$ progressions using $u$ distinct steps, then $h+u\geq(1-o(1))\lambda(n)$. The [paper](paper/twosided.pdf) and its [source](paper/twosided.md) also give bounds for descriptions using concatenation and unrestricted repetition (Theorem 6) and for rational ratios in any integer base (Theorem 7). These are asymptotic lower bounds. They do not require a digit 2.

## V. Long blocks identify their exponent and position

Fix $\eta>0$. For all sufficiently large $L$, a ternary block of length at least $\eta L$ occurring among $2^1,\ldots,2^L$ determines both its exponent and starting position. Overlap is allowed. For example, this rules out pairs of arbitrarily large powers with a common block as long as half the longer word.

[Bugeaud, Sections 2.2–2.3](https://arxiv.org/pdf/2608.23017#page=6) already gives $R(n)=o(n)$ for the longest repetition within one word. Using [Evertse and Ferretti, Theorem 1.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4), we bound the number of dyadic intervals $[2^q,2^{q+1})$ containing an $n$ with $R(n)\geq\eta n$ by $10^{16}\eta^{-4}\log^2(216/\eta)$ for $0<\eta\leq1$. The estimate does not locate the last exception.

The [paper](paper/blocks.pdf) and [source](paper/blocks.md) also describe affine relations between long blocks. Doubling a power that omits 2 gives a carry-free relation permitted by this classification. Finiteness is still open.

## VI. How large a sumset or Hilbert cube can consist of exceptions?

Let $A,B$ be finite nonempty integer sets. Suppose the sums $a+b$ all lie in one interval of length $N\geq1$ and all the powers $2^{a+b}$ are clean. Then

$$\log |A|\log |B|\ll\log(2N)\log\log(4N).$$

The order in this inequality is attained for the corresponding theorem about products of unrestricted 3-adic units. The examples do not establish sharpness for powers of two.

Consider all exponents $n+\sum_{i=1}^h\epsilon_i d_i$ with positive integer steps and $\epsilon_i=0$ or 1. If they are in an interval of length $N$ and each power is clean, then for every fixed positive integer $r$,

$$h=O_r\left((\log(2N))^{1/r}\right).$$

The key statement is [Theorem 7](paper/rectangles.pdf). The levels $k_i=1+v_3(d_i)$ have bounded multiplicity of sums of $r$ distinct labels. We prove this by a compactness argument and an ordered factorization in a group ring. Section 33 gives a termination argument for computing bounds. The same dimension estimate holds if each ordinary power may omit a different digit (Corollary 12).

The [manuscript](paper/rectangles.md) distinguishes restrictions on ordinary powers from constructions for general products. The [finite checks](src/rectangles.py) test examples and algebraic identities. There is no search assumption in the proof. An infinite set could avoid all large cubes.

## VII. How many ones would another clean power need?

**At least 60.** In fact if $n>8$ and just the lowest 19 ternary digits of $2^n$ are clean, its ordinary digit sum is at least 60. Each digit 2 above that prefix contributes two. Thus the only powers of two that are sums of at most 59 distinct powers of three are $1,4,256$.

This improves the threshold 56 in [Camarero Vera's Result III](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/003-56-ones). We retain his periods and construct a tree of normalized rotations. For the periods in the search, [Theorem 3](paper/cyclic.pdf) proves that the new cost is exactly the least digit sum forced by the congruences. The other direction of the proof constructs a matching positive integer with only zeros and ones. Theorem 5 shows why this conclusion needs a hypothesis on the lengths.

For the budget 58, the last stage tested 66,310,782,142 exponent classes. Of these, 35 passed the individual test and none passed the combined test. The [paper](paper/cyclic.md) gives the cover of all exponents, [code](src/cyclic.c) and [counts](results/cyclic.csv). For each of the [35 last candidates](results/terminal58.csv) you can recompute the individual and joint costs directly in Python, without enumerating the other classes. Full verification of Theorem 1 requires the finite computation. There is no upper bound on the number of ones here, so the original finiteness question remains open.

## VIII. A stronger bound for the number of disagreements

Write $D(n)$ for the fewest disagreements between the ordinary ternary expansion of $2^n$ and any positive shift, with zeros at both ends. [Note VIII](paper/packing.pdf) proves

$$\#\{n\geq0:D(n)\leq K\}=O_\varepsilon(K^{3+\varepsilon}),\qquad \sum_{n\geq0}D(n)^{-r}<\infty\quad(r>3).$$

Note I gives a Lean proof for the earlier exponent 21. The new result is a written proof using the [interval theorem of Evertse and Ferretti](https://annals.math.princeton.edu/2013/177-2/p04) and the distance estimate from Note I and [Camarero Vera, Result V](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers). On a clean power, $D(n)/2$ counts the shortest exact cover of the positions of the ones by arithmetic progressions of one common step, minimizing over the step too.

* [Sections 2–19](paper/packing.md) compare pairs of signed words at two scales and prove the shift estimate.
* For any fixed nonzero polynomial multiplier $P(3^{p_1},\ldots,3^{p_d})$, exclude zero evaluations and write $l$ for the rank of the lattice of exponent-vector differences. Theorem 8 gives $O_{P,\varepsilon}(K^{l+2+\varepsilon})$ exponents admitting a choice with balanced weight at most $K$ after multiplication by the power. The bound is uniform in a further common nonzero integer multiplier.
* Theorem 10 allows two varying coefficients and a varying shift. In particular, at most $O_\varepsilon(W K^{3+\varepsilon})$ exponents have all their disagreements for some shift in $K$ intervals of $W+1$ positions.

The [small examples](src/packing.py) are illustrative. This argument has no computational cutoff or Lean certificate. It does not imply finiteness for arbitrary clean powers.

## IX. Martingale differences for ternary digit omissions

Let $I$ consist of $N$ consecutive nonnegative integers. Let $H_I(m,b)$ count the $n\in I$ for which $|m2^n+b|$ is positive and its ordinary ternary expansion omits at least one digit, which can vary with $n$. Uniformly for all integers $m\ne0$ and $b$, [Note IX](paper/moments.pdf) proves

$$H_I(m,b)\ll N^{0.5395}+L^{0.542},\qquad L=\#\{n\in I: |m|2^n\le 2|b|\}.$$

In particular, $H_I(m,0)\ll N^{0.5395}$. This improves the exponent $0.547274830$ of Note III for scaled powers. The uniform translated bound improves from $0.548341772$ to $0.542$. The interval count still grows with $N$.

The [proof](paper/moments.md) reveals successive digits of a random slope. Subtraction of conditional means leaves unit frequencies, on which multiplicative convolution and four finite inequalities control two third moments. At small denominators, averaging over multiples of a single integer vector sharpens the leading-digit test. The [reproduction guide](moments/README.md) explains the exact integer checks and the separate numerical comparisons.

Appendix A proves a limit theorem for fixed input and output translations. The first norm in (3) has growth rate $2\rho$ with $2.593258<2\rho<2.593260$. After division by $(2\rho)^d$, the random sums converge in $L^3$ and almost surely to a strictly positive, nonconstant limit. The negative moment of order $3/10000$ is uniformly bounded.

## X. What if the exponents are arbitrarily far apart?

Let $n_j=n_0+dj$ be any progression of $M$ nonnegative exponents, with $d\ne0$. The [tenth note](paper/progressions.pdf) bounds the number of indices for which $|m2^{n_j}+c|$ is positive and omits a ternary digit by $O(M^{0.542})$. Here $m\ne0,c$ are arbitrary integers. The implied constant is independent of the starting point, step, scaling and translation. The step may be a large power of three.

The bound still holds if each word can be divided into at most $1+c_0\log M$ consecutive pieces, each missing a digit of its own, for some absolute $c_0>0$. For an arbitrary prescribed pair of allowed trits at each position, common to all indices, the exponent is $0.558$. The [proof](paper/progressions.md) also covers the sequence $a^jb^{M-1-j}$ with $3\nmid ab$ and $|a|\ne|b|$. The [verification code](src/progressions.py) and [separate samples](src/progression_samples.py) use Python's standard library.

## XI. A smaller exponent for mismatches

[Note XI](paper/cross.pdf) proves that $O_\epsilon(K^{7/3+\epsilon})$ nonnegative exponents have $D(x)\leq K$, where $D(x)$ is the fewest ordinary ternary digit mismatches between $2^x$ and a positive shift of itself, with zero padding. The step can vary with $x$. This proves convergence of $\sum_x D(x)^{-r}$ for all real $r>7/3$, including $r=3$.

For a clean power the mismatch count at a fixed step is twice the number of runs of ones along the residue classes of that step. In particular the number of clean powers whose ones form at most $h$ such runs is $O_\epsilon(h^{7/3+\epsilon})$. This gives no uniform bound on the required number of runs.

The [proof](paper/cross.md) handles $w((3^p\pm1)u2^x)$ uniformly in the nonzero integer $u$ with a freely chosen $p\geq1$. It builds on Note VIII. The [finite checks](src/cross.py) cover carries, rank comparisons and exact identities after cancellations.

## XII. An exact dimension for finitely many multiplier tests

Let $\Sigma$ be the set of 3-adic integers with digits in $\{0,1\}$. Let $V_J$ consist of $x\in\Sigma$ admitting $J$ simultaneous visits $M_ix\in\Sigma$ with $1=M_1<\cdots<M_J$ positive integers congruent to one modulo three. The multipliers can depend on $x$.

[Note XII](paper/graph.pdf) proves for every $J\geq2$ that

$$
\dim_H V_J=\dim_P V_J=-\log_3\rho,\qquad 2\rho^2+\rho^{2J-1}=1,\qquad 0<\rho<1.
$$

One family attaining the bound consists of $1$ and $1+3^{2i-1}$ for $1\leq i<J$. This gives the individual finite-visit dimensions with the convention of [Iuzhakov, Section 15](https://raw.githubusercontent.com/ppadfoot/lagarias-zero-dimension/main/paper/generalized_exceptional.tex). Examples for $J=2,3,4,5$ are approximately $0.438018,0.376851,0.347934,0.332744$.

For a fixed pattern of $J$ distinct integer offsets, the number of its translates consisting entirely of clean powers' exponents is $O(M^{-\log_3\rho})$ among $M$ trials along any progression of nonzero step. The constant can depend on the offsets. The [proof](paper/graph.md) also gives a sharp weighted bound for independent sets with forbidden distances on the integer line. See the [finite tests](src/graph.py).

The generalized dimension varies the starting point and the multipliers. It does not prove finiteness at the single starting point 1.

## Inspect or reproduce

The [source of Note I](paper/shifts.md) is readable without a PDF viewer. The following short checks need only Python 3.12 with its standard library.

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
python moments/verify.py
python src/cross.py
python src/graph.py
```

See [VERIFY.md](VERIFY.md) for the Lean proof build, its dependency pins and PDF generation.

## AI disclosure

OpenAI Codex (GPT-6) developed the arguments, code, experiments and text for this repository at the publishing account holder's request. Prior work is credited separately. No independent human verification, peer review or endorsement by the cited researchers is claimed. This public repository is a research record and makes no priority claim.
