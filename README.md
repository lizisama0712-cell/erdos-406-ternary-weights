# Partial results on Erdős problem 406

[中文说明](README.zh-CN.md) · [Paper](paper/shifts.pdf) · [Lean statements](variable/Contracts.lean) · [Reproduction](VERIFY.md)

**Status** — AI-generated, unrefereed research. The original finiteness question remains open.

[Erdős problem 406](https://www.erdosproblems.com/forum/thread/406) asks whether only finitely many exponents $n\geq0$ have the property that every ordinary ternary digit of $2^n$ belongs to $\{0,1\}$. Call such a power clean. The exponents $0,2,8$ give the familiar examples.

## Counting powers of two with few mismatches under a ternary shift

Extend the ternary digits $b_i(n)$ of $2^n$ by zero in both directions. For a positive shift $p$, count changes at every position, including both ends. Let

$$
\Delta_p(n)=\#\{i\in\mathbb Z:b_i(n)\ne b_{i-p}(n)\},\qquad D(n)=\min_{p\ge1}\Delta_p(n).
$$

**The shift is allowed to depend on the exponent, with no bound on its size.** We prove

$$
\sum_{n\ge0}\frac{1}{D(n)^{21}}<\infty.
$$

Consequently only finitely many exponents admit a shift with at most $K$ mismatches, for each fixed $K$. The formal proof gives a count of order $O(K^{20.99}\log(2K))$ for $K\ge1$. For a clean power, $D(n)/2$ is the least number of runs of ones along residue classes when the common step is free. The argument supplies no constant upper bound on that number for all clean powers.

For instance, $2^{12}=(12121201)_3$. Shifting by one produces nine differences, while shifting by two produces five. Both ends count.

| Word | 9 | 8 | 7 | 6 | 5 | 4 | 3 | 2 | 1 | 0 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Original | 0 | 0 | 1 | 2 | 1 | 2 | 1 | 2 | 0 | 1 |
| Shift by two | 1 | 2 | 1 | 2 | 1 | 2 | 0 | 1 | 0 | 0 |
| Different | × | × | | | | | × | × | | × |

## Evidence

| Statement | Verification |
| --- | --- |
| Inverse 21st moment for the minimizing shift and for every sequence of positive shifts | Lean 4.36.0, [`best_shift_series` and `arbitrary_shifts`](variable/Contracts.lean) |
| A second, explicit bound of order $K^{22}\log(2K)$ | Lean 4.36.0, [`all_shifts`](variable/Contracts.lean) |
| Products of sparse multipliers and progressions with unrelated steps | [Written argument, Theorem 2 and Corollary 5](paper/shifts.pdf) |
| Rational inequalities and 83,116 sample shift comparisons | [Arithmetic checks](src/charges.py) and [examples](src/shifts.py) |

The Lean results above use no finite enumeration tables. The proof adapts the packing method of [Jorge Camarero Vera, Result V](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers), which treats fixed and bounded shifts. The low-word argument removes the shift bound. Its dependencies and the [third-party notice](variable/NOTICE.md) are included in the verification guide.

## Inspect or reproduce

The [source manuscript](paper/shifts.md) is readable without a PDF viewer. The two small Python checks need only the standard library.

```sh
python src/charges.py
python src/shifts.py
```

See [VERIFY.md](VERIFY.md) for the Lean proof build, its dependency pins and PDF generation.

## AI disclosure

OpenAI Codex (GPT-6) developed the arguments, code, experiments and text for this repository at the publishing account holder's request. Prior work is credited separately. No independent human verification, peer review or endorsement by the cited researchers is claimed. This public repository is a research record and makes no priority claim.
