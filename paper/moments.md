# Martingale differences for ternary digit omissions

**Research note IX**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Let $I$ be any interval of $N\geq1$ consecutive nonnegative integers. A positive integer omits a digit if its ordinary base-three expansion, without leading zeros, lacks at least one of $0,1,2$. Let $H_I(m,b)$ count the exponents $n\in I$ for which $|m2^n+b|$ is positive and omits a digit.

> **Theorem A.** Uniformly for integers $m\ne0$ and $b$, one has $H_I(m,0)\ll N^{0.5395}$ and $H_I(m,b)\ll N^{0.542}$.

In particular the first estimate applies to the exponents in Erdős problem 406. It applies to any nonzero scaling of the powers, with an absolute constant. Section 2 gives a joint estimate in terms of the interval length and the part on which the translation may dominate.

### Two improvements in the argument

We use the interval method of Ullberg, Mika and Nyx [1] and Camarero Vera [2], with the translated targets of our Note III [3]. Note III gave $0.547274830$ and $0.548341772$ in the respective cases. Sections 1–6 recall the reductions needed here so that the new estimates can be read on their own.

First, reveal a random slope one ternary digit at a time. Each difference of conditional averages removes exactly the frequencies divisible by three. The frequencies that remain admit a convolution estimate on the group of units. A finite set of inequalities for blocks of at most six digits now controls the two moments used in the proof.

Second, the grid points nearest to the frequencies of a leading-digit test concentrate along one rational direction at each small denominator and distance scale. We average the squared character sum on this direction, which allows a longer leading test.

The appendix identifies the growth rate of one of these moments and proves almost sure convergence after normalization, with a uniform bound on a negative moment.

**Partial result.** The estimates still grow with $N$. They do not prove finiteness. This AI-generated note is unrefereed. Integer checks accompany the numerical inequalities.

<!-- page -->

## 1   A translated target and a real rotation

Set $\alpha=\log_3 2$, $c=1-\alpha$, $X=\log_3 N$, $D=\lceil X\rceil$ and

$$a=0.047736,\qquad B=1.240961,\qquad \delta=0.5395,\quad \beta=0.542.$$

Define $C_k$ to be the sums $\sum_{i=0}^{k-1}d_i3^i$ with $d_i\in\{0,1\}$. In particular $C_0=\{0\}$. Fix units $u,z$ in the 3-adic integers. The low test of order $k$ is

$$u2^n\in z+3C_k\pmod{3^{k+1}}.\tag{1}$$

Only the indicated residues matter. The unit $z$ may depend on $N$. For $0\leq l\leq k$ the lower $l+1$ digits of the translated target are precisely $z+3C_l$ modulo $3^{l+1}$. The translation can cause carries of any length.

> **Theorem B.** For $k=\lfloor BX\rfloor$, at most $O(N^\beta)$ exponents of $I$ pass (1), uniformly in the two units.

A shorter test suffices in the presence of a restriction on the leading digits. Take $k=\lfloor6X/5\rfloor$, $b_0=\lfloor aX\rfloor$, $M=3^{b_0}$. Let $\mathcal E$ be a union of at most $4\cdot2^{b_0}$ arcs of length at most $6/M$ on the circle $\mathbb R/\mathbb Z$.

> **Theorem C.** At most $O(N^\delta)$ exponents of $I$ pass both (1) at this shorter length and $\alpha n\bmod1\in\mathcal E$, uniformly in the units and the arcs.

### Interpretation of the low test

For $\lambda\in\mathbb Z_3$ and any unit $u$, the first $k+1$ digits of $\lambda+u2^n$ omit 2 precisely when the residue lies in $C_{k+1}$. Split off the units digit $e=0,1$ to obtain (1) with $z=e-\lambda$, dropping nonunits. For omission of 1 divide by 2 in the ring, sending a low word on $\{0,2\}$ to one on $\{0,1\}$. For omission of 0 subtract $(3^{k+1}-1)/2$, whose $k+1$ digits are all 1. These reductions cost only a constant number of tests.

The same conclusion holds for prescribed adjacent pairs $\{d_i,d_i+1\}$ with $d_i\in\{0,1\}$ at each low position. Subtract $\sum_i d_i3^i$ before applying the first reduction.

<!-- page -->

## 2   From a window to ordinary integers

We deduce Theorem A from B and C. More precisely, let $J$ be the portion of $I$ where $|m|2^n\leq2|b|$ and put $L=|J|$. We prove

$$H_I(m,b)\ll N^\delta+L^\beta.\tag{2}$$

This gives the smaller exponent for a fixed translation as $N$ grows, and uniformly when $L$ is small enough. The argument also explains why a separate real test is useful.

### Removing a power of three

On any interval of length $P\geq1$, consider one choice for the sign $\varepsilon=\pm1$ of the nonzero expression. Write $e=v_3(m)$ and form the quotient after deleting $e$ low digits,

$$Q_n=\left\lfloor\frac{\varepsilon(m2^n+b)}{3^e}\right\rfloor
=\frac{\varepsilon m}{3^e}2^n+\left\lfloor\frac{\varepsilon b}{3^e}\right\rfloor.$$

For any $k=O(1+\log P)$ there are only $O(1+k)$ indices with $0\leq Q_n<3^{k+1}$. Indeed the powers $2^n$ then lie in an interval of length at most $3^{k+1}$, and $r$ distinct powers span at least $2^{r-1}-1$. Otherwise $Q_n$ has at least $k+1$ digits and retains every omission of the original integer. Section 1 now applies, with unit coefficient $\varepsilon m/3^e$.

Apply Theorem B on $J$ with $P=L$ if it is nonempty. This costs $O(L^\beta)$, including the short quotients. On the rest of $I$ use the shorter test with $P=N$. We can apply the bound for the full interval since enlarging the index set only increases the count.

### Locating the leading digits

Discard at most $O(1+\log N)$ intermediate indices where $2|b|<|m|2^n\leq 2M|b|$. For all remaining indices outside $J$,

$$\left|\log_3 |m2^n+b|-\log_3 |m|-n\alpha\right|\leq1/(M\log 3).$$

Here and below $\log$ without a base is natural. For a fixed omission, the leading $b_0+1$ digits allow at most $2^{b_0+1}$ intervals of width $1/M$ in the significand on $[1,3)$. The logarithm maps these to arcs of length at most $1/(M\log 3)$. The words reaching this test are long enough since we discarded the short quotients. Shift by $-\log_3|m|$ and enlarge on both sides by the error above. Theorem C bounds this part by $O(N^\delta)$, proving (2).

<!-- page -->

## 3   Two moments over a slope

For $d\geq1$ write $B_d(z)=z+3C_{d-1}$, using an integer representative of $z$ to any precision currently needed. Define

$$w(x)=2|\cos(\pi x)|,\qquad
P_d(x)=\prod_{i=1}^d w(x/3^i),\qquad W_d(x)=P_d(3^d x).$$

The first product has period $3^d$ and the last function has period one. We use the same definitions at $d=0$ with empty products equal to one. For $t$ uniform on the units modulo $3^d$, consider

$$R_d(z,t)=\sum_{y\in B_d(z)}P_d(ty),\qquad
T_d(t)=\sup_{b\in\mathbb R}\sum_{y\in C_d}P_d(b+ty).$$

At depth zero the two quantities are one. The distributions at lesser depths are given by projection. Throughout the note, norms in the slope or a uniform rotation use probability measure. Vector norms of coefficients use counting measure.

> **Moment theorem.** With $U=2.593261$ and $T=2.62198$, for every $d\geq0$ and every unit $z$,

$$\|R_d(z,\cdot)\|_3\ll U^d,\qquad \|T_d\|_3\ll T^d. \tag{3}$$

The constants are absolute. A translation in $R_d$ is fixed before averaging, while the real shift in $T_d$ can depend on the entire slope. In particular a conditional expectation formula for the first quantity cannot simply be applied to the second.

### Organization

Sections 4–12 prove the three counting statements from (3). The proof of the moment theorem starts with a transfer inequality in Section 13. A scalar estimate controls the mean over high slope digits. A Fourier expansion of the remaining differences supplies two shorter sums. We explain the extra step needed for the supremum in $T_d$, and then establish the finite inequalities with rational bounds.

Theorem D in the appendix treats the first norm in greater detail. The notation $\ll$ allows a constant independent of interval position, $N$, $m$, $b$ and the units defining a target.

<!-- page -->

## 4   The low digits in Fourier space

Only one parity can satisfy (1). Write $n=2s+\epsilon$ with that parity and put $u_0=u2^\epsilon$. Thus $u_0\equiv z\bmod3$. Use $e(x)=\exp(2\pi i x)$. For $0\leq j\leq k$ put

$$E_j=\{s\bmod3^j:u_0 4^s\in B_{j+1}(z)\bmod3^{j+1}\},\qquad
S_j(\nu)=\sum_{s\in E_j}e(\nu s/3^j).\tag{4}$$

Cubing $1+3^iv$ for $i\geq1$ and $3\nmid v$ raises the valuation of the difference from 1 by exactly one. Thus $4$ generates the principal units modulo $3^{j+1}$. The $2^j$ target residues are distinct and in the right class modulo 3. Each element of $E_j$ has precisely $2^{k-j}$ lifts in $E_k$.

### A tent on the exponent interval

Before imposing (1) the relevant $s$ form an interval. An empty interval needs no estimate. Let $s_0$ be a nearest integer to its midpoint. The function $V(s)=2\max(0,1-|s-s_0|/N)$ majorizes its indicator. Define

$$H_N(x)=\frac{2}{N}\left|\sum_{r=0}^{N-1}e(rx)\right|^2.$$

Fourier inversion of the periodic indicator of $E_k$ and grouping the frequencies by reduced denominator $q=3^j$ give, for any real $\theta$,

$$\left|\sum_s V(s)1_{E_k}(s)e(\theta s)\right|
\leq \sum_{j=0}^k\frac{2^{k-j}}{3^k}\sum_{\nu\bmod q}^{*}|S_j(\nu)| H_N(\nu/q-\theta).\tag{5}$$

The star takes units except at $j=0$, where it takes zero. Translation of the tent contributes only a phase. Its Fourier transform in absolute value is $H_N$.

### Which frequencies matter

For $j>D$, the averaging scale of the tent is coarser than the frequency grid. In Section 6 this will produce a uniform distribution on a portion of the slope digits for every shift. At $j\leq D$ a nonzero shift may bring one grid point very close to the peak. Sections 9–12 treat that point separately.

<!-- page -->

## 5   A bound for each primitive frequency

For $j>0$ and $3\nmid\nu$ set $h=\lceil j/2\rceil$ and $r=j+1-h$. On the principal units the character taking $4^s$ to $e(s/3^j)$ is faithful. Restricted to $1+3^r b$ it has the form $e(vb/3^h)$ with $v$ a unit, since $2r\geq j+1$ makes multiplication additive in $b$ modulo $3^h$. For $y\in B_r(z)$ and $b\in C_h$ factor

$$\frac{y+3^r b}{u_0}=\frac{y}{u_0}\left(1+3^r b/y\right)\pmod{3^{j+1}}.$$

Sum over $b$ first. The identity $|\sum_{b\in C_h}e(bx/3^h)|=P_h(x)$ follows by multiplying the two choices at each digit. Projecting $y$ to depth $h$ gives

$$|S_j(\nu)|\leq 2^{r-h}\sum_{y\in B_h(z)}P_h(\nu v/y)\ll A^h,\qquad A=3.2.\tag{6}$$

### The two heaviest children

To prove the last inequality, observe that inversion followed by unit dilation preserves the first digit of disagreement. At depth $i$ the output residue divided by $3^i$ is a state $x$. Its at most two children have states $(x+k')/3$ for distinct $k'\in\{0,1,2\}$, with weight $w$ at the child. Put $g(x)=1+0.85x(1-x)$.

By reflection take $x\leq1/2$. The three arguments, up to reflection, are $x/3,(1-x)/3,(1+x)/3$. On $[1/6,1/2)$ the logarithmic derivative of the product $wg$ is at most $0.85-\pi\tan(\pi/6)<0$. Also $wg(x/3)\geq\sqrt{3}$ while $wg((1+x)/3)\leq1.2125$. Thus the first two suffice.

With $s=1-2x$ their arguments are $(1\pm s)/6$. On $[0,1/2]$ Taylor's inequality gives $w(y)\leq P(y)=2-(3.14y)^2+(3.14y)^4/12$. Expand

$$Ag((1-s)/2)-\sum_{\pm}(Pg)((1\pm s)/6)=\sum_{i=0}^3 c_i s^{2i}.$$

Rational expansion gives $c_0>0.006$, $c_1>0.029$, $c_2>-0.030$, $c_3>0$. The sum is positive since $s^4\leq s^2\leq1$. Iterating the pair inequality bounds any subtree of depth $F$ by $1.2125 A^F$, as $1\leq g\leq1.2125$. This proves (6).

<!-- page -->

## 6   Three sums with a common slope

Let $D<j\leq k$. Put $d=j-D$, $l=\min(d,h-2d)$ and $F=h-2d-l$. Both choices of the low window length $k$ give $j\leq4D/3$, so $h\geq2d$. For any $a_0\bmod3^d$ and any real $\theta$ we have

$$\frac{1}{2q}\sum_{\nu\bmod q,\ \nu\equiv a_0\bmod3^d}
H_N(\nu/q-\theta)=3^{-d}.\tag{7}$$

Indeed the sum over $3^D$ equally spaced frequencies kills off-diagonal terms in the expanded square because $N\leq3^D$.

### Successive extensions of a prefix

For a unit frequency in (6) first fix $y_0\in B_d(z)$, and set $t=-\nu v/y_0^2\bmod3^d$. The first $d$ factors of $P_h$ give $P_d(ty_0)$ by evenness. For a longer prefix $y'\equiv y_0\bmod3^d$ at depth $i\geq d$ and an extension $y'+3^i b$ of length $m'\leq d$,

$$\frac{\nu v}{y'+3^i b}\equiv\frac{\nu v}{y'}+3^i t b\pmod{3^{i+m'}}.$$

This follows by multiplying through, since $2i\geq i+m'$ and both derivatives agree modulo $3^{m'}$. For an integer representative $Y$ of $\nu v/y'$ at this precision, the next factors are $P_{m'}(Y/3^i+tb)$, where $Y/3^i$ is a real offset. Summing over $b\in C_{m'}$ costs at most $T_{m'}(t)$.

| Portion of the tree | Length | Contribution |
|---|---|---|
| Fixed input | $d$ | $P_d(ty_0)$ |
| First extension | $d$ | $T_d(t)$ |
| Second extension | $l$ | $T_l(t)$ |
| Remaining subtree | $F$ | $1.2125 A^F$ |

Sum from the bottom up. For each fixed $y_0$, multiplication by $-v/y_0^2$ permutes the low unit frequency classes. Thus (7), followed by summation over $y_0$, bounds level $j$ of (5) by

$$\ll (2/3)^{k-j}A^F\mathbb E[R_d(z,t)T_d(t)T_l(t)].\tag{8}$$

<!-- page -->

## 7   Summing the low test

Use $\theta=0$ in (5). The term for $j=0$ is $2N(2/3)^k$. When $1\leq j\leq D$ we have $q\leq3N$. The geometric sum gives

$$\sum_{\nu=1}^{q-1}H_N(\nu/q)\ll q^2/N\ll q.$$

Together with (6) this proves (8) also for these $j$ with $d=l=0$, $F=h$. Throughout this section put $d=\max(j-D,0)$.

### Three factors

For $d>0$ Hölder and (3) immediately give

$$A^F\mathbb E[R_d(z,t)T_d(t)T_l(t)]\ll A^F U^d T^{d+l}.$$

Put $\rho=U/T$, $\tau=UT^2/A^3$. If $2d\leq h\leq3d$ this last expression is $T^h\rho^d$. If $h\geq3d$ it is $A^h\tau^d$. Either way we can majorize by the sum of the two expressions. At $h=3d$ both expressions equal $(UT^2)^d$.

For our constants $0<\rho,\tau<1$. Keep the factor $(2/3)^{k-j}$ in (8). Use $h\leq(j+1)/2$ and $d\geq j-X-1$. The two resulting sums are geometric in $j$ with ratios

$$\frac{3}{2}\sqrt{T}\rho>1,\qquad \frac{3}{2}\sqrt{A}\tau>1.$$

Thus each is bounded by a constant times its last term. This is the reason to keep the factor from the upper levels.

### Exponents in Theorem B

Using $k=\lfloor BX\rfloor$, the three exponents including the mean term are

$$1-cB,\qquad \frac{B}{2}\log_3 T+(B-1)\log_3\rho,\qquad
\frac{B}{2}\log_3 A+(B-1)\log_3\tau.$$

They are at most $0.5419982179217894$, $0.5419980969564014$ and $0.5234285487961344$ respectively. This proves Theorem B given (3). All final comparisons are checked in `moments/exponents.py`.

<!-- page -->

## 8   Adding a leading test

For Theorem C take $k=\lfloor6X/5\rfloor$. At $j>D$ we have $h\geq j/2\geq3d$. Now $l=d$ and (3) alone suffices to bound (8) at every shift. Summing as in Section 7 at this endpoint costs $O(N^f)$, where $f=(\log_3 U+2\log_3 T)/5$.

### A trigonometric polynomial for the arcs

Thicken $\mathcal E$ by distance $1/(2M)$, convolve its indicator with the Fejér kernel

$$K_M(x)=\frac{1}{M}\left|\sum_{r=0}^{M-1}e(rx)\right|^2,$$

and multiply by $\pi^2/4$. The result majorizes the indicator of $\mathcal E$ because $K_M(x)\geq4M/\pi^2$ at distance at most $1/(2M)$ from zero. Its supremum is bounded and its integral is $O(M^{-c})$ by the total lengths of the thickened arcs. For its coefficients $a_t$, zero for $|t|\geq M$, Parseval and Cauchy–Schwarz give

$$\max_t |a_t|\ll M^{-c},\qquad
\sum_t|a_t|^2\ll M^{-c},\qquad\sum_t|a_t|\ll M^{\alpha/2}.$$

Use this polynomial at $(2s+\epsilon)\alpha$ in the sum with the tent. Apply (5) at $\theta=2t\alpha$, multiplying by $|a_t|$. The large levels cost $O(N^fM^{\alpha/2})$.

### The task at the remaining levels

Before restoring the common factor $(2/3)^k$, the contribution at $0\leq j\leq D$ is bounded by a sum over $j$ of

$$2^{-j}\sum_{|t|<M}|a_t|\sum_{\nu\bmod q}^{*}|S_j(\nu)|H_N(\nu/q-2t\alpha). \tag{9}$$

Here $S_0=1$ and the star has the convention in (5). We need the sum of these quantities to be $O(NM^{-c})$. The pointwise bound in (6) can be too expensive at the nearest grid point. The next four sections give an averaged argument for those points.

<!-- page -->

## 9   Small denominators

For this part put

$$\Delta=\alpha-\frac{1}{2}\log_3 A,\qquad
\gamma=\log_3\frac{A^3}{UT^2},\qquad \mu=4.12,\qquad \kappa=1+1/\mu.$$

We have $\Delta>0$ and $0<\gamma<1$. We use the estimate

$$\|v\alpha\|\gg v^{-\mu}\qquad(v\in\mathbb Z_{>0}), \tag{10}$$

where the norm on a real argument denotes distance to the nearest integer. This follows from Bondareva, Luchin and Salikhov [4, Theorem 1 on p. 18]. Their coefficients of $\log2,\log3,1$ can be taken to be $v$, the negative of a nearest integer to $v\alpha$, and zero. The height is $v$, their exponent is $4.116201<\mu$, and dividing by $\log3$ gives (10). For the bounded initial range use irrationality of $\alpha$.

### Discarding distant points

By (6), $2^{-j}|S_j(\nu)|\ll q^{-\Delta}$ for each frequency in (9), including $j=0$. The kernel satisfies

$$H_N(x)\ll\min(N,1/(N\|x\|^2)).$$

For each $t$ all grid points other than a nearest one cost $O(q^2/N)$ in the kernel sum by summing reciprocal squares. Their contribution to (9) summed over $j$ is $O(N^{1-\Delta}M^{\alpha/2})$. If $q>N^{1/2}$, the nearest point costs in total $O(N^{1-\Delta/2}M^{\alpha/2})$. Both bounds suffice since

$$(1-\alpha/2)a<\Delta/2.$$

We may also remove the $t=0$ terms at a cost of $O(NM^{-c})$ by summing $q^{-\Delta}$. If a nearest point is not primitive, any other primitive point was already counted in the bound for distant points.

We next obtain an estimate for many multiples of the same primitive frequency. This will be used when $q\leq N^{1/2}$ and a nearest point contributes to (9).

<!-- page -->

## 10   An averaged square for multiples

Fix $j>0$ and an integer $\nu_0$ prime to three. For a real $L\geq1$ put

$$h=\lceil j/2\rceil,\qquad d=\min(\lfloor\log_3 L\rfloor,\lfloor h/2\rfloor).$$

We claim

$$\sum_{0<|m|\leq L,\ 3\nmid m}|S_j(m\nu_0)|^2
\ll L A^{2h}3^{-\gamma d}. \tag{11}$$

For $d=0$ use (6). Otherwise split the tree in (6) after $d$ and $2d$ digits. The affine extension of Section 6 applies to these two blocks for any such $d$. The last $h-2d$ digits use the two-child bound. With the same unit $v$ as in (6), independent of the frequency, we have

$$|S_j(\nu)|\ll A^{h-2d}
\sum_{y\in B_d(z)} P_d(\nu v/y)T_d(-\nu v/y^2).$$

### Using the first block as a weight

The sum of the weights $P_d(\nu v/y)$ is $O(A^d)$, again by the two-child estimate. Thus Cauchy–Schwarz gives

$$|S_j(\nu)|^2\ll A^{2h-3d}
\sum_{y\in B_d(z)}P_d(\nu v/y)T_d(-\nu v/y^2)^2.$$

For a fixed $y$, as $\nu=m\nu_0$ ranges over the multiples in (11), each unit $t=-m\nu_0 v/y^2\bmod3^d$ occurs at most $O(L/3^d)$ times. Here $3^d\leq L$. Also $P_d(\nu v/y)=P_d(ty)$ by evenness.

First average in $m$ and then sum in $y$. The left side of (11) is therefore bounded by

$$\ll L A^{2h-3d}\mathbb E_t[R_d(z,t)T_d(t)^2]
\ll L A^{2h-3d}(UT^2)^d.$$

This proves the claim. The two moments from (3) have thus been used both in the large-denominator estimate and in a different average at small denominators.

<!-- page -->

## 11   A single rational direction

In the remaining part of (9), $q\leq N^{1/2}$ and $0<|t|<M$. For a nearest grid point separate the distances to $2t\alpha$ into dyadic ranges. Put $W=1$ for distance at most $1/N$, and take $W=2,4,\ldots$ for distance in $(W/(2N),W/N]$. The kernel is $O(N/W^2)$ on a range.

All $W>N^{1/10}$ together cost $O(N^{4/5}M^{\alpha/2})$, using the sum of $q^{-\Delta}$ and the coefficient bound from Section 8. This is acceptable since $a<0.06$.

### The integer determinant

Fix $q$ and $W\leq N^{1/10}$. For each remaining point use the integer representative satisfying

$$|\nu-2qt\alpha|\leq qW/N.$$

The representative is unique for large $N$. For $q=1$ no such pair exists for large $N$, by (10) and $\mu a<0.9$. For any two pairs in this group,

$$|\nu t'-\nu't|\leq2qMW/N<1.$$

The determinant is an integer and must vanish. If there is a pair, all are multiples $m(\nu_0,t_0)$ of one primitive integer vector with $t_0>0$. Both $m$ and $\nu_0$ are prime to three because the grid frequencies in (9) are primitive and $q>1$.

### Number of possible multiples

Divide the approximation for any surviving pair by $|m|$ and apply (10) to $2qt_0$. This gives

$$(qt_0)^{-\mu}\ll\|2qt_0\alpha\|\leq qW/N.$$

Write $Q_0=(N/W)^{1/(1+\mu)}$ and $L=M/t_0$. Then

$$1\leq L\ll M\min(1,(q/Q_0)^\kappa). \tag{12}$$

All surviving multipliers are inside $0<|m|\leq L$. We can enlarge to that whole interval with the condition $3\nmid m$ when applying (11). The common direction may change completely between different groups.

<!-- page -->

## 12   Summing the near contributions

For fixed $q,W$ the bound for the group of Section 11 follows by Cauchy–Schwarz, the squared coefficient sum in Section 8 and (11). It is at most

$$\ll \frac{N}{W^2}M^{-c/2}q^{-\Delta}
L^{1/2}\min(L,q^{1/4})^{-\gamma/2}.$$

The integer parts in the definition of $d$ and $h$ cost only bounded factors. The expression after $q^{-\Delta}$ is the larger of $L^{(1-\gamma)/2}$ and $L^{1/2}q^{-\gamma/8}$.

### On either side of the splitting point

For $0<b<\kappa z'$ the geometric sums give

$$\sum_{q=3^j,\ j\geq0}q^{-b}\min(1,(q/Q_0)^\kappa)^{z'}\ll Q_0^{-b}.$$

Use $(b,z')=(\Delta,(1-\gamma)/2)$ and $(\Delta+\gamma/8,1/2)$. Both satisfy the strict inequalities. By (12) the total at a given $W$ is

$$\ll\frac{N}{W^2}M^{-c/2}
\left(M^{(1-\gamma)/2}Q_0^{-\Delta}
+M^{1/2}Q_0^{-\Delta-\gamma/8}\right).$$

After substituting $Q_0$, the sum over $W$ is $O(NM^{-c})$, since

$$(1-\alpha/2-\gamma/2)a<\frac{\Delta}{1+\mu},\qquad
(1-\alpha/2)a<\frac{\Delta+\gamma/8}{1+\mu}.$$

The powers of $W$ are strictly negative. This completes the estimate for (9).

### Returning to Theorem C

Restore $(2/3)^k$ and add the large-denominator estimate of Section 8. The exponents, bounded with rational arithmetic in `moments/exponents.py`, satisfy

$$1-c(6/5+a)\leq0.5394977670022361,\qquad
f+a\alpha/2\leq0.5394980353474547.$$

This proves Theorem C subject to the moment theorem. All the arguments for large $N$ extend to the bounded initial range by enlarging an absolute constant.

<!-- page -->

## 13   A transfer estimate

We turn to (3). Both proofs will use the following test. Fix a block length $h\geq1$, $Q=3^h$, nonnegative summable weights $b_n$ on $\mathbb Z$, and upper bounds

$$p(a)\geq\sum_{n\equiv a\bmod Q}b_n.$$

Let $F$ be a nonnegative continuous function of period one and $g$ a strictly positive continuous function of period one. Put $s=6/5$. For a unit $v$ modulo $Q$ and $0\leq x\leq1$ use

$$x_{j,a}=\frac{x+((j+va)\bmod Q)}{Q}, \qquad 0\leq j,a<Q.$$

The finite block test at rate $L>0$ is the following inequality at every $v,x$.

$$\frac{1}{Q}\sum_{j=0}^{Q-1}\left(\sum_{a=0}^{Q-1}
[p(a)F(x_{j,a})g(x_{j,a})]^{6/5}\right)^5
\leq L^{6h} g(x)^6. \tag{13}$$

The inner norm is $\ell^{6/5}$ in the input digit. The outer norm is $L^6$ in the rotation. The same $j$ is used for all digits in the inner sum.

### What the test controls

Start with any unit integer $u$ at depth $i\geq h$. Take a final depth $r=i+hm$. For each input sequence $n_0,\ldots,n_{m-1}$ use the integer

$$a_{\rm fin}=u+3^i\sum_{l=0}^{m-1}Q^l n_l.$$

Add the following weight to coordinate $a_{\rm fin}\bmod3^r$ of a vector $Z_{i,u}(t)$ indexed by residues modulo $3^r$.

$$\prod_{l=0}^{m-1} b_{n_l}\prod_{j=1}^m F(t a_{\rm fin}/3^{i+jh}).$$

Take $t$ uniform on the units modulo $3^r$ and let $\mathcal F_i$ reveal it modulo $3^i$. All paths leading to the same coordinate are added before taking a norm. This feature is needed for signed digits and for Fourier series with frequencies of unbounded size.

<!-- page -->

## 14   Keeping different representations

We claim that (13) implies

$$\left(\mathbb E[\|Z_{i,u}(t)\|_s^6\mid\mathcal F_i]\right)^{1/6}
\leq L^{r-i}g(tu/3^i)/\min g. \tag{14}$$

At $i=r$ the vector has a single unit mass and the assertion holds. For the induction condition first through depth $i+h$. The first digit $n$ gives prefix $u_n=u+3^i n$. For all $n$ in a given residue $a\bmod Q$ the state $x'_a=\{t u_n/3^{i+h}\}$ is the same. The first output factor is $F(x'_a)$, since later additions to the prefix are multiples of $3^{i+h}$.

### One residue at a time

For all $n\equiv a$ sum the descendant vectors using Minkowski in $L^6$ of the remaining slope digits with values in $\ell^s$. The induction hypothesis gives for this group the bound

$$p(a) F(x'_a) L^{r-i-h}g(x'_a)/\min g.$$

The vectors for different $a$ have disjoint supports because their final indices differ modulo $3^{i+h}$. Their $\ell^s$ norms therefore combine by summing the $s$-th powers. Minkowski in $L^{6/s}$ bounds the new mixed norm by the $\ell^s$ norm of the displayed bounds.

### The fresh rotation

Write $t=t_i+3^i\sigma$ modulo $3^{i+h}$. Given $\mathcal F_i$, the integer $\sigma$ is uniform modulo $Q$. Set $x=\{t_i u/3^i\}$ and

$$j=\lfloor t_i u/3^i\rfloor+u\sigma\bmod Q,\qquad v=t_i\bmod Q.$$

Then $j$ is uniform since $u$ is a unit, and $x'_a=x_{j,a}$ since $i\geq h$. Averaging by (13) gives (14). Each step groups different integers in the same residue only for the current estimate. The next induction step uses their full prefixes.

For infinite lists first restrict to finitely many inputs. All weights are nonnegative, so monotone convergence proves the assertion in full.

<!-- page -->

## 15   A scalar mean

Use $\lambda=1.296630$. For continuous periodic $f$ set

$$\mathcal L f(x)=\frac{1}{3}\sum_{a=0}^2 w((x+a)/3) f((x+a)/3),\qquad
G_N=\lambda^{-N}\mathcal L^N 1.$$

In this part $N$ denotes a number of digits. Revealing the low digit of $b$ first gives

$$G_N(x)=\frac{\lambda^{-N}}{3^N}\sum_{b\bmod3^N} P_N(x+b). \tag{15}$$

We need the following three bounds, uniform in $N$.

$$\|G_N\|_\infty+\operatorname{Lip}(G_N)+
\sum_{m\in\mathbb Z}|\widehat G_N(m)|\ll1. \tag{16}$$

For functions on the circle we use $\widehat f(m)=\int_0^1 f(x)e(-mx)\,dx$. The next section proves $\mathcal L g_0\leq\lambda g_0$ for an explicit $g_0$ between $0.87$ and 1. Positivity then yields the uniform supremum bound.

### Regularity and Fourier coefficients

The Lipschitz constants satisfy

$$\operatorname{Lip}(G_{N+1})\leq
\frac{2}{3\lambda}\operatorname{Lip}(G_N)
+\frac{2\pi}{3\lambda}\|G_N\|_\infty.$$

The coefficient of the first term is below one. Further, for a periodic Lipschitz function integration by parts and Bessel's inequality give

$$\sum_{m\ne0}|\widehat f(m)|\leq
\left(\sum_{m\ne0}\frac{1}{4\pi^2m^2}\right)^{1/2}
\|f'\|_{L^2([0,1])}.$$

Thus the Fourier series converges absolutely and represents $f$ everywhere. This proves (16) once the scalar inequality is verified. It also gives (16) with $G_N$ replaced by $W_b G_N$ for any bounded nonnegative integer $b$, with a constant depending on its upper bound. This last fact controls the incomplete blocks in the proof.

<!-- page -->

## 16   A polynomial check on the scalar mean

Write $g_0(x)=G(\operatorname{dist}(x,\mathbb Z))$ with

$$G(y)=1-0.50211113 y^2+0.05986884 y^4
-0.00346647 y^6+0.00011759 y^8.$$

This lies in $[0.87,1]$ for $0\leq y\leq1/2$, by grouping the positive powers with their preceding negative terms for the upper bound and discarding them for the lower bound. By reflection it suffices to check $\mathcal L g_0(x)\leq\lambda g_0(x)$ on this same interval. The three reflected child arguments are $x/3,(1-x)/3,(1+x)/3$.

For $0\leq y\leq1/2$ an upper polynomial for $\cos(\pi y)$ is

$$P(y)=\sum_{j=0}^6\frac{(-1)^j(3.1415926 y)^{2j}}{(2j)!}.$$

This uses the lower bound $3.1415926<\pi$, monotonicity of cosine and the alternating Taylor remainder.

### Rational arithmetic

Expand the following polynomial, counting repeated arguments with their multiplicities.

$$\lambda G(x)-\frac{2}{3}\sum_{u=x,1-x,1+x}P(u/3)G(u/3)
=\sum_{i=0}^{10}c_i(4x^2)^i.$$

Let $b_j$ denote the coefficient of $x^{2j}$ in $P(x/3)G(x/3)$ and $g_i$ that of $x^{2i}$ in $G(x)$, extending by zeros. With $B(n,k)$ the binomial coefficient we have

$$4^i c_i=\lambda g_i-\frac{2}{3}
\left(b_i+2\sum_{j=i}^{10} B(2j,2i)b_j\right).$$

Direct rational substitution gives

$$c_0>4\cdot10^{-7},\qquad \sum_{i=1}^{10}|c_i|<10^{-7}.$$

The polynomial is positive since $4x^2\leq1$. This proves the scalar inequality of Section 15. The calculation appears in `moments/weights.py`.

<!-- page -->

## 17   Differences on the slope

Let the slope $t$ be uniform on units modulo $3^D$, with $\mathcal F_d$ revealing its lowest $d$ digits. For $1\leq d\leq D$ put $N=D-d$. We have

$$\mathbb E[R_D(z,t)\mid\mathcal F_d]=(2\lambda)^N F_{d,N}(t), \tag{17}$$

$$F_{d,N}(t)=\sum_{y\in B_d(z)} P_d(ty)G_N(ty/3^d).$$

Each low word has $2^N$ lifts. For each lift separately the high digits of its product with $t$ are uniform, since that word is a unit. Split off the low $d$ factors in the product $P_D$. The mean of the high factors is $\lambda^N G_N(ty/3^d)$ by (15). This proves (17). No joint independence for different lifts is needed.

### Revealing exactly one additional digit

The projection at depth one is $O((2\lambda)^{D-1})$. For $d\geq2$ take

$$r=\lfloor d/2\rfloor,\quad l=d-r,\quad q=3^r,\qquad
t=t_0+3^l\sigma.$$

The variable $t_0$ is uniform on units modulo $3^l$ and $\sigma$ is an independent uniform residue modulo $q$ at the precision needed. Write

$$\Delta_{d,N}=F_{d,N}-\mathbb E[F_{d,N}\mid\mathcal F_{d-1}].$$

At each fixed $t_0$ this expectation averages over $\sigma,\sigma+q/3,\sigma+2q/3$. Those three translates average an additive character of frequency $k$ to itself if $3\mid k$ and to zero otherwise.

Subtracting the average therefore keeps **exactly the unit frequencies** modulo $q$. By (17) and the tower property the actual difference of projections of $R_D$ is $(2\lambda)^N\Delta_{d,N}$.

This removal of nonunit frequencies is useful because multiplication by an input unit permutes the retained frequencies. We can thus use a convolution on the multiplicative group, even though the expansion just made was additive.

<!-- page -->

## 18   An absolute Fourier bound

For a function on residues modulo $q$ use

$$\widehat f(k)=q^{-1}\sum_{b\bmod q} f(b)e(-kb/q),\qquad
f(b)=\sum_{k\bmod q}\widehat f(k)e(kb/q).$$

For $x\in\mathbb R$ set $f_x(b)=P_r(x+b)G_N((x+b)/q)$. Define

$$\omega_{r,N}(a)=\sum_{n\equiv a\bmod q}|\widehat{W_r G_N}(n)|,$$

using the continuous Fourier coefficients on the right. By absolute convergence, evaluation of the continuous expansion at $(x+b)/q$ yields

$$\widehat f_x(a)=\sum_{n\equiv a\bmod q}\widehat{W_r G_N}(n)e(nx/q),
\qquad |\widehat f_x(a)|\leq\omega_{r,N}(a). \tag{18}$$

Thus the absolute bound has no dependence on $x$.

### Splitting the input

Take $y=y_0+3^l c$ with $y_0\in B_l(z)$ and $c\in C_r$, keeping the same representative for $z$ throughout. Since $l\geq r$,

$$ty\equiv t_0 y_0+3^l(\sigma y_0+t_0 c)\pmod{3^d}.$$

For $x_{y_0}=t_0 y_0/3^l$ this gives

$$F_{d,N}(t)=\sum_{y_0\in B_l(z)}P_l(t_0 y_0)
\sum_{c\in C_r} f_{x_{y_0}}(\sigma y_0+t_0 c).$$

In the Fourier expansion of $f_{x_{y_0}}$, frequency $a$ contributes to frequency $k=ay_0\bmod q$ of $\sigma$. The sum in $c$ gives a multiplier

$$\sum_{c\in C_r}e(at_0 c/q)$$

of absolute value $P_r(t_0 a)$, by the same product formula as in Section 5. For a fixed $y_0$ and unit $k$, exactly one unit $a$ can contribute. This is the second use of the unit condition on the inputs.

<!-- page -->

## 19   A multiplicative convolution

Write $\mathcal U_q=(\mathbb Z/q\mathbb Z)^\times$. Define two nonnegative vectors indexed by this group.

$$X_{t_0}(u)=\sum_{y_0\in B_l(z),\ y_0\equiv u\bmod q}P_l(t_0y_0),\qquad
Y_{t_0}(a)=\omega_{r,N}(a)P_r(t_0a).$$

By (18), on unit frequencies we have

$$|\widehat{\Delta_{d,N}}(k)|
\leq\sum_{u\in\mathcal U_q} X_{t_0}(u) Y_{t_0}(k/u). \tag{19}$$

On other frequencies the left side vanishes. There is no normalization factor in the convolution.

### The two norm comparisons

For the inverse additive transform, the norm from $\ell^1$ to $L^\infty$ is at most one by the triangle inequality and from $\ell^2$ to $L^2$ it is one by Parseval. Interpolation gives norm at most one from $\ell^{3/2}$ to $L^3$, with probability measure on the output and counting measure on the input.

For the multiplicative convolution on the right of (19), Young's inequality gives

$$\|X*Y\|_{3/2}\leq\|X\|_{6/5}\|Y\|_{6/5}.$$

For clarity, write each nonnegative product $XY$ in the sum as $(X^sY^s)^{2/3}X^{1/5}Y^{1/5}$ with $s=6/5$. Apply Hölder with reciprocal exponents $2/3,1/6,1/6$. Raise to $3/2$, sum over the group, and use that each multiplication by a unit is a permutation. This gives the stated inequality.

Finally use Hölder on the product of the two vector norms as functions of $t_0$. We obtain

$$\|\Delta_{d,N}\|_{L^3(t)}
\leq\left\|\|X_{t_0}\|_s\right\|_{L^6(t_0)}
\left\|\|Y_{t_0}\|_s\right\|_{L^6(t_0)}. \tag{20}$$

The same $s$ in both factors allows all the finite tests to use the two powers in (13).

<!-- page -->

## 20   The two tests for the fixed translation

Use (13) with the following choices. The rate for each test is denoted by $L$ with that test as subscript.

| Test | $h$ | Input weights $b_n$ | Output $F$ |
|---|---|---|---|
| RA | 4 | 1 on $C_4$, zero elsewhere | $W_4$ |
| RB | 5 | $\vert\widehat W_5(n)\vert$ | $W_5$ |

### The low vector

When $l=r$ each nonzero entry of $X_{t_0}$ is $P_r(t_0 u)$ for $u\in B_r(z)$. When $l=r+1$ it has two lifts with a last factor at most two. Hence

$$\|X_{t_0}\|_s\leq4\left(\sum_{u\in B_r(z)}P_r(t_0u)^s\right)^{1/s}.$$

Choose initial depth $i$ between 4 and 7 with $r-i$ divisible by four. For $r<i$ use a direct constant bound. Otherwise keep the full translation in each initial $u=z+3c$ with $c\in C_{i-1}$. All later input blocks are unrestricted members of $C_4$. Their fresh outputs are exactly the factors $W_4$ evaluated at the successive states of Section 13.

The initial factors cost at most $2^i$. There are only boundedly many starting words and different paths give distinct residues modulo $3^r$. Applying (14) and summing over the initial words gives

$$\left\|\|X_{t_0}\|_s\right\|_{L^6(t_0)}\ll L_{\mathrm{RA}}^r. \tag{21}$$

### Factoring the high vector

Now use $h=5$ and write $r=b+mh$, $0\leq b<h$. With $Q=3^h$ the function in (18) has the factorization

$$W_r(x)G_N(x)=W_b(x)G_N(x)\prod_{j=0}^{m-1}W_h(3^b Q^j x).$$

The absolute Fourier sum of the initial factor is bounded independently of $N$ by Section 15. For the remaining factors we use test RB.

<!-- page -->

## 21   Completing the estimate for the fixed translation

Put $\gamma_n=|\widehat W_h(n)|$ with $h=5$. By multiplication of absolutely convergent Fourier series and the triangle inequality,

$$\omega_{r,N}(k)\leq
\sum_{M\in\mathbb Z}|\widehat{W_b G_N}(M)|\, Z_M(k), \tag{22}$$

where $Z_M(k)$ is the sum of $\prod_{j=0}^{m-1}\gamma_{n_j}$ over integer inputs satisfying

$$a=M+3^b\sum_{j=0}^{m-1}Q^j n_j\equiv k\pmod{3^r}.$$

The vector $Y$ in (19) uses only unit $k$ and multiplies these entries by $P_r(t_0 k)$. The latter is the same as $P_r(t_0 a)$ for every path in the sum.

### The high vector

Fix $M$ and take the first full block into the initial prefix $u=M+3^b n_0$ of depth $i=b+h$. The unit condition is then determined. The first $i$ output factors are bounded by $2^i$. For the remaining blocks apply (14) from this prefix with input weights $\gamma_n$ and output $W_h$. This adds repeated representations of $k$ before taking the $\ell^s$ norm, just as required by (22).

By Minkowski the initial choices cost at most $\sum_n\gamma_n$ times a fixed constant. The outer sum in $M$ then costs another bounded factor. For $m=0$ the estimate follows directly from (16). Hence

$$\left\|\|Y_{t_0}\|_s\right\|_{L^6(t_0)}\ll L_{\mathrm{RB}}^r.$$

Together with (20) and (21) this gives $\|\Delta_{d,N}\|_3\ll(L_{\mathrm{RA}} L_{\mathrm{RB}})^r$. In Section 33 we check $\sqrt{L_{\mathrm{RA}}L_{\mathrm{RB}}}<U$. Since $2\lambda<U$, summing the differences from (17) now gives

$$\|R_D(z,\cdot)\|_3\ll (2\lambda)^{D-1}+
\sum_{d=2}^D(2\lambda)^{D-d}U^d\ll U^D.$$

This proves the first bound in (3) subject only to the finite inequalities.

<!-- page -->

## 22   Taking the supremum over real translations

Use $h=6$, $Q=3^h=729$. The finite data include a real cosine polynomial and a real function of period one given by

$$V(x)=\sum_{j=0}^{602} v_j\cos(2\pi jx),\qquad
g_*(x)=\sum_{j=1}^{6}g_j\cos(2\pi jx).$$

The coefficients in `parameters.json` are scaled by $10^{12}$. In Section 30 we verify the pointwise inequality

$$V(x)\geq W_h(x)\exp(g_*(x)-g_*(Qx)). \tag{23}$$

The signed coefficients matter here. After using (23) we shall use their absolute values. Set

$$b_0=v_0,\quad b_j=b_{-j}=|v_j|/2\quad(1\leq j\leq602),$$

$$P_+(x)=\sum_n b_n e(nx),\qquad M=\sum_n b_n.$$

Other weights are zero. The real function $P_+$ can have either sign. Its maximum absolute value is $M$.

### Removing the shift

First take $D=hm$. Multiplying (23) at consecutive scales telescopes, giving

$$P_D(x)\leq\exp(2\|g_*\|_\infty)\prod_{i=1}^m V(x/Q^i).$$

Expand the product and sum with $x=b+ty$ over $y\in C_D$ before taking absolute values. Each fixed sequence of frequencies contributes a phase from $b$ of modulus one. The absolute value of the sum over $y$ is given by the product identity in Section 5. Thus

$$T_D(t)\ll\sum_{n_0,\ldots,n_{m-1}}\left(\prod_j b_{n_j}\right)
 P_D(t a),\qquad a=\sum_{j=0}^{m-1}Q^j n_j. \tag{24}$$

All frequency paths are retained, including different representations of $a$. For $D=hm+j$ with $0\leq j<h$, the last $j$ factors of $P_D$ and the $2^j$ choices of upper digits cost at most $4^j$. This reduces the assertion to lengths divisible by $h$.

<!-- page -->

## 23   Removing zero output digits

Since $602<Q$, the only input multiple of $Q$ in (24) is zero. Thus $Q^l\mid a$ for $l\leq m$ precisely when the first $l$ digits $n_j$ are all zero. This follows by division one block at a time. The corresponding weight from those digits is $b_0^l$.

If all the digits vanish, (24) has a contribution $2^D b_0^m$. Otherwise take the first nonzero digit $n_l$ and write

$$f=v_3(n_l)<h,\qquad e_0=h-f,\qquad a_0=n_l/3^f.$$

Removing $hl+f$ low zero trits contributes a factor $2^{hl+f}$. The remaining product has length $e_0+h(m-l-1)$ and its input starts with the unit $a_0$. The choices of $n_l$ and the factor $2^f$ cost bounded amounts.

### The problem with an initial unit

It therefore suffices to treat $D=e_0+hm$ with $1\leq e_0\leq h$ and an arbitrary unit integer $a_0$. Put

$$S_D(t)=\sum_{n_0,\ldots,n_{m-1}}\left(\prod_j b_{n_j}\right)
P_D\left(t\left(a_0+3^{e_0}\sum_j Q^j n_j\right)\right). \tag{25}$$

Here $S_D(t)$ is a new sum for this part of the proof. The character sums in (5) will no longer be used. Define $L_*=\lambda M^{1/h}$. We prove $\|S_D\|_3\ll T_0^D$ for any fixed

$$T_0>\max(L_*,\sqrt{L_{\mathrm{TA}}L_{\mathrm{TB}}}),$$

where the last two rates are specified in Section 25.

We check that both quantities on the right and $2 b_0^{1/h}$ are strictly below $T$. Choose $T_0<T$. By Minkowski, summation in $l$ in the original problem costs at most a constant times

$$\sum_{l=0}^{m}(2 b_0^{1/h})^{hl} T_0^{hm-hl}\ll T^{hm}.$$

This will complete the second assertion in (3).

<!-- page -->

## 24   Differencing one digit inside a block

We work with (25). For $e_0\leq d\leq D$ put $N=D-d$, $m_d=\lceil(d-e_0)/h\rceil$. The conditional expectation now takes the form

$$\mathbb E[S_D\mid\mathcal F_d]=\lambda^N M^{m-m_d} F^*_{d,N}(t),$$

$$F^*_{d,N}(t)=\sum_{n_0,\ldots,n_{m_d-1}}
\left(\prod_j b_{n_j}\right)P_d(t a) G_N(t a/3^d),$$

$$a=a_0+3^{e_0}\sum_{j=0}^{m_d-1}Q^j n_j. \tag{26}$$

All omitted digits give multiples of $3^d$. Each full input is a unit, so the averaging argument of (17) applies. The last included block may extend past the known precision. Its **whole** coefficient stays in the sum. The factor in front of $F^*_{d,N}$ is $O(L_*^{D-d})$, since $m-m_d=\lfloor(D-d)/h\rfloor$.

### A split aligned with the input

The projection at $d=\min(D,4h)$ has norm $O(L_*^{D-d})$, since its number of blocks is bounded. For larger $d$ take

$$l=e_0+h\left\lceil\frac{d/2-e_0}{h}\right\rceil,\qquad
r=d-l,\qquad q=3^r.$$

Now $l\geq r$, $0\leq l-r<2h$, and $l$ is a block boundary. Take $t=t_0+3^l\sigma$ and write

$$a=y_0+3^l c,\qquad c=\sum_{j=0}^{\lceil r/h\rceil-1}Q^j n'_j.$$

Here $y_0$ contains the initial unit and all the full low input blocks through depth $l$. The remaining digits are $n'_j$. Again

$$ta\equiv t_0y_0+3^l(\sigma y_0+t_0c)\pmod{3^d}.$$

Subtracting the conditional mean at depth $d-1$ retains precisely the unit frequencies in $\sigma$, even when $d$ lies strictly inside a block.

<!-- page -->

## 25   The two tests for the supremum

Use (13) with the following inputs and outputs. Write $\gamma_n=|\widehat W_6(n)|$.

| Test | $h$ | Input weights | Output $F$ |
|---|---|---|---|
| TA | 6 | $b_n$ of Section 22 | $W_6$ |
| TB | 6 | $\gamma_n$ | $\vert P_+\vert$ |

For $r=b+hm'$ with $0\leq b<h$, set $E_b(x)=|P_+(x/3^b)|$ when $b>0$ and $E_0(x)=1$. Define

$$D_r(x)=E_b(x)\prod_{j=1}^{m'}|P_+(x/(3^b Q^j))|.$$

In Section 18 the high input produced the multiplier $P_r(t_0 k)$ at frequency $k$ of $f_{x_{y_0}}$. In (26) summing the terms of $c$ with their weights instead gives a multiplier with absolute value $D_r(t_0 k)$, since $\sum_n b_n e(nx)=P_+(x)$. The additional $E_b$ accounts for the last partially used block.

### The two vectors

Put $\Delta^*_{d,N}=F^*_{d,N}-\mathbb E[F^*_{d,N}\mid\mathcal F_{d-1}]$. Formula (19) applies with

$$X^*_{t_0}(u)=\sum_{y_0\equiv u\bmod q}\eta_{y_0}P_l(t_0 y_0),
\qquad Y^*_{t_0}(k)=\omega_{r,N}(k) D_r(t_0 k).$$

The sum on the left counts each low path with the product $\eta_{y_0}$ of its weights, even if several paths give the same $y_0$. The argument giving (20) now gives

$$\|\Delta^*_{d,N}\|_3\leq
\left\|\|X^*_{t_0}\|_s\right\|_6
\left\|\|Y^*_{t_0}\|_s\right\|_6. \tag{27}$$

Test TA groups the $b_n$ modulo $Q$ to bound one step. Test TB evaluates $P_+$ at a real argument with its original frequencies. Reducing those frequencies modulo $Q$ would change the output.

<!-- page -->

## 26   The two vector bounds

First group the low paths of $X^*$ modulo $3^l$. Use (14) with TA from depth $i=e_0+h$ after the first input block. The initial unit and the first block cost at most a fixed constant, by summing over the choices of $n_0$ using Minkowski. The resulting folded vector through depth $l$ has $L^6(\ell^s)$ norm $O(L_{\mathrm{TA}}^l)$.

For the vector in (27) we must group the coordinates again modulo $3^r$. This combines at most $3^{l-r}<3^{2h}$ entries per coordinate. By Hölder the norm increases by at most $3^{(l-r)(1-1/s)}$, which is bounded. This gives the desired estimate for $X^*$ even when many paths share an output.

### High frequencies

For $Y^*$ apply (22) with $h=6$ and the corresponding $\gamma_n$. Fix the initial frequency $M'$ from $W_b G_N$, retaining the entire integer. Take one additional full frequency block into the prefix, as in Section 21. Only units are needed and the first partial output and first full output in $D_r$ cost at most $\max(1,M)^2$.

All remaining factors are now the outputs in TB, at successive states of the frequency path. Apply (14) and sum the initial frequencies and first blocks by Minkowski. The resulting bound is $O(L_{\mathrm{TB}}^r)$, including the case of no full block by (16). The slope modulo $3^r$ is uniform on units since $l\geq r$.

### Summing the differences

By (26) and (27) each difference for $d>4h$ now has norm

$$\ll L_*^{D-d} L_{\mathrm{TA}}^l L_{\mathrm{TB}}^r
\ll L_*^{D-d}\left(\sqrt{L_{\mathrm{TA}}L_{\mathrm{TB}}}\right)^d.$$

The bounded difference $l-r$ was used here. The projection at the initial depth and the sum of these bounds are $O(T_0^D)$ for the $T_0$ in Section 23. Thus (25) has the required bound. Section 23 completes the proof of (3) subject to (23), the four tests in (13), and the stated rate comparisons.

<!-- page -->

## 27   Fourier coefficients for the two B tests

For RB and TB we need upper bounds for the sum of the absolute Fourier coefficients of $W_h$ in each residue modulo $Q=3^h$. Let $J=Q/3$, $K=(Q-1)/4$ and $\mathcal A=C_h-K$. We have

$$F(x)=\prod_{i=0}^{h-1}2\cos(\pi3^i x)=\sum_{a\in\mathcal A} e(ax),
\qquad W_h=|F|.$$

The frequencies $a$ are integers or half-integers. All sign changes are among $x_j=(2j+1)/(2J)$ for $0\leq j<J$. Take $s_j$ to be the sign of $F(j/J)$ for $0\leq j\leq J$. These are nonzero and can be computed from

$$\operatorname{sgn}\cos(\pi m/n)=(-1)^{\lfloor m/n+1/2\rfloor}$$

away from zeros. Write $d_j=s_j-s_{j+1}$ and define

$$b(u)=\frac{1}{2\pi}\sum_{j=0}^{J-1}d_j\sin(2\pi u x_j),
\qquad c_*=\frac{s_0/2+\sum_{j=1}^{J-1}s_j+s_J/2}{J}.$$

### Integration over sign intervals

For $u\ne0$ put $I(u)=b(u)/u$ and put $I(0)=c_*$. We claim

$$\widehat W_h(n)=\sum_{a\in\mathcal A} I(a-n),\qquad n\in\mathbb Z. \tag{28}$$

The coefficient is real by periodicity and reflection. On each interval cut out by the $x_j$ integrate the real part of $\operatorname{sgn}F(x)e((a-n)x)$. The boundary terms at the successive sign cuts give the indicated differences $d_j$. The two outer sine terms vanish even when $a$ is a half-integer. At frequency zero the integral of the sign function is exactly $c_*$.

An integer or half-integer $u$ needs only the residue of $2u$ modulo $4J$ to evaluate $b(u)$. The program calculates that finite table with enclosures before summing the integrals.

<!-- page -->

## 28   Bounding the omitted frequencies

For a centered representative $|k|\leq(Q-1)/2$ set

$$B_a=b(a-k),\qquad D_1=\left|\sum_{a\in\mathcal A}a B_a\right|,
\qquad D_2=\sum_{a\in\mathcal A}a^2|B_a|.$$

If $n=k+lQ$ then $b(a-n)=(-1)^l B_a$ since $Q x_j=3(2j+1)/2$. Also $\sum_a B_a=0$ since $F(x_j)=0$ at every cut. For $L=64$ our upper weights $p(k\bmod Q)$ are upward enclosures of

$$\sum_{|l|\leq L}|\widehat W_h(k+lQ)|
+\frac{2D_1}{Q^2(L-1/2)}
+\frac{D_2}{Q^3(L-1/2)^2(1-1/(4L+2))}. \tag{29}$$

### The cancellation in the tail

For $|l|>L$ use

$$\frac{1}{a-n}=-\frac{1}{n}-\frac{a}{n^2}
-\frac{a^2}{n^2(n-a)}.$$

The first term cancels before taking an absolute value. The other two cost at most

$$D_1/|n|^2+D_2/(|n|^2(|n|-K)).$$

Now $|n|\geq Q(|l|-1/2)$ and $K/|n|<1/(4L+2)$. Compare the two decreasing sums to their integrals from $L$ to infinity and include both signs. This proves (29).

### Interval arithmetic

The bounds for $b(u)$ are obtained by using cosine enclosures at rational multiples of $\pi$, then dividing by the interval for $2\pi$. In (28) we sum the signed lower and upper bounds separately before taking the larger absolute endpoint. The factor $(-1)^l$ can be discarded from this absolute value. A term $a=n$ can occur only for $l=0$ and is included separately. We use the same sign-aware arithmetic for $D_1$.

The finite bounds on the trigonometric functions appear in the next section.

<!-- page -->

## 29   Elementary function enclosures

All comparisons in the verification programs use integers or rational numbers. Let $S=10^{15}$. On reduction to $0\leq m/n\leq1/2$, the cosine at $\pi m/n$ is represented by an integer divided by $S$, with an error at most $2/S$.

### Bounds for cosine and exponential

Using Machin's identity

$$\pi=16\arctan(1/5)-4\arctan(1/239)$$

and 32 alternating terms for each arctangent, with the first omitted term as error, gives

$$3141592653589793<S\pi<3141592653589794.$$

Use the lower endpoint divided by $S$ for $\pi$ in the cosine polynomial through degree 24. This contributes at most $1/(2S)$ error in the cosine. The Taylor remainder is bounded by $(11/7)^{26}/26!<1/(2S)$. Evaluating the polynomial exactly and rounding down in units of $1/S$ gives the asserted $2/S$ bound. Reflections and signs give the bound in every quadrant.

For $|x|\leq1/16$ use the exponential polynomial through degree ten. Its error is at most

$$\frac{16}{15}\frac{(1/16)^{11}}{11!}<1/S.$$

Rounding the rational polynomial down in units of $1/S$ and adding two such units thus gives an upper bound.

### Bounds for logarithms

In the exponents of Sections 7 and 12 we need $\log_3 y$ only for arguments between 1 and 4 after separating products and quotients. For $t=(y-1)/(y+1)$ use

$$\log y=2\sum_{j=0}^{63}\frac{t^{2j+1}}{2j+1}+E,\qquad
0\leq E\leq\frac{2t^{129}}{129(1-t^2)}.$$

Take ratios with the enclosure for $\log3$ and round outwards to multiples of $10^{-23}$. The program `exponents.py` checks the strict comparisons in the window argument, including the two geometric ratios, before checking the final rounded exponents.

<!-- page -->

## 30   Verifying the signed envelope

Use the real coefficients of Section 22. Let $H(x)=g_*(x)-g_*(Qx)$ with $Q=729$ and put

$$A_j=(2\pi)^j(1+Q^j)\sum_{k=1}^6 k^j|g_k|\qquad (j=0,1,2).$$

These are bounds for $H$ and its first two derivatives. We have $A_0<1/17$ and hence $\exp H<16/15$. The extra error in evaluating the upper bound on $H$ using Section 29 keeps its magnitude below $1/16$, as checked at every endpoint.

With $F(x)=\prod_{i=0}^{5}2\cos(\pi 3^i x)$ it suffices to prove nonnegativity of both functions $V\pm F\exp H$. For each, a bound on the absolute second derivative is

$$(2\pi)^2\sum_{k=1}^{602} k^2|v_k|+
64\cdot\frac{16}{15}\left((364\pi+A_1)^2+A_2\right).$$

Indeed the derivative costs of the cosine factors sum to $\pi\sum_{i=0}^5 3^i=364\pi$ after extracting the factor $64$. Use the product rule twice. Replacing $\pi$ by $22/7$ and rounding upward gives $D_2=234\,772\,384$.

### Adaptive subdivision

By evenness start on $[0,1/2]$ with cells of length $2^{-14}$. At each endpoint evaluate a lower bound for $V-|F|\exp H$. In particular use the sign of each $v_k$ when propagating cosine errors. On a cell of length $1/n$, subtract $D_2/(8n^2)$ from the smaller endpoint bound. This is a valid lower estimate for both smooth functions by linear interpolation.

If the estimate is positive accept the cell. Otherwise bisect. The program `rigor.py` covers the half interval by 47,134 accepted cells with finest denominator $2\,097\,152$. The smallest certified margin was $768\,598/10^{15}$. Thus (23) holds on the whole circle, including the sign changes of $F$.

<!-- page -->

## 31   From endpoint checks to all states

For each of the four tests we give a separate positive potential. In `parameters.json` the 33 numbers for each test are values at $i/64$, $0\leq i\leq32$, scaled by $10^9$. Reflect them to the other half. First interpolate linearly to the mesh of denominator $m$, then round those values up to multiples of $10^{-9}$. Define $g$ by linear interpolation of this final list. The program checks $0.8\leq g\leq1.1$ and slopes of magnitude at most one.

For $0\leq y<Q$ the function to bound for the child is

$$F((x+y)/Q)g((x+y)/Q).$$

Every child knot occurs at a parent mesh boundary since $x=Q i/m-y$. For the first three tests the output $F$ is $W_h$, for the last it is $|P_+|$. In each case interpolate the **signed** product first. By the triangle inequality its absolute value is bounded by the interpolated absolute endpoint values plus the usual second derivative remainder. No zero of the signed product needs to be located.

### Bounds for the remainder

On an open cell the absolute second derivative of the signed product is bounded for RA, RB and TA by

$$2^h\left(1.1(\pi/2)^2+\pi/Q\right),$$

since in the parent variable the sum of the cosine rates is $\pi\sum_{i=1}^h 3^{-i}<\pi/2$. For TB use

$$Q^{-2}\left(1.1(2\pi)^2\sum_n n^2 b_n+4\pi\sum_n |n|b_n\right).$$

The bound uses the original signed indices of the frequencies, with the absolute weights $b_n$. Both inequalities follow directly from the product rule since $g$ is affine on the child cell. We again use $22/7$ for an upper bound on $\pi$.

At each mesh endpoint $x_i$ use the upper value of the absolute product enlarged by the applicable derivative bound divided by $8m^2$. Denote this corrected value by $X_i(y)$. All product bounds and corrections here are rounded up to multiples of $1/S$.

<!-- page -->

## 32   Exact finite rotation sums

Divide the interpolated upper estimates of Section 31 by the parent potential $g(x)$. If the two ordinary interpolation coefficients are $\theta_i$, the new coefficients are $\theta_i g(x_i)/g(x)$. These sum to one and do not depend on the child index. Minkowski first in the inner $\ell^{6/5}$ norm and then in the outer $L^6$ norm shows that it suffices to check (13) at the mesh endpoints using $X_i(y)$.

### Rounding the powers

Let $C=10^{10}$. Use the directed integers

$$u_a=\lceil C p(a)^{6/5}\rceil,\qquad z_y=\lceil C X_i(y)^{6/5}\rceil.$$

All the $p$ are supplied as multiples of $1/S$. Test RA uses the indicator of $C_4$. Test TA aggregates the $b_n$ modulo 729. The remaining two tests use (29). For each required root the program uses integer arithmetic and checks the adjacent powers.

For every unit $v$ form

$$R_j=\sum_{a=0}^{Q-1} u_a z_{(j+va)\bmod Q}.$$

The required upper ratio at this endpoint is

$$\frac{\sum_{j=0}^{Q-1}R_j^5}{Q C^{10}g(x_i)^6}\leq L^{6h}. \tag{30}$$

### One multiplication per rotation table

Choose a power $B$ of 256 strictly greater than $\max_y z_y\sum_a u_a$. Multiply the integers with base-$B$ digits $z_y$ at position $y$ and $u_a$ at position $-va\bmod Q$. Add the part starting at position $Q$ back to the low $Q$ digits. The bound on $B$ prevents carries even after folding. The digits now give exactly the $R_j$.

For each test negating $v$ just permutes rotations. The weights are even except for RA, where reflection about the midpoint of $C_4$ is a permutation of the inputs. Also $x\mapsto1-x$ reflects the children after negating $v$ and replacing $j$ by $-1-j$. Thus one half of the slopes and $0\leq x_i\leq1/2$ suffice.

<!-- page -->

## 33   Four numerical inequalities

The table gives the mesh denominator, number of unit slopes up to sign, maximizing pair $(v,i)$ for the corrected upper ratio, and a rate rounded up to a multiple of $10^{-10}$. For each row we take the $(6h)$-th root in (30).

| Test | $m$ | Slopes | $(v,i)$ | $L$ |
|---|---|---|---|---|
| RA | 128 | 27 | $(1,57)$ | 2.5324074114 |
| RB | 128 | 81 | $(1,1)$ | 2.6544892114 |
| TA | 256 | 243 | $(1,2)$ | 2.5840417410 |
| TB | 256 | 243 | $(1,2)$ | 2.6603144325 |

For clarity the maximizing pair refers to the corrected finite estimate. The exact location of the largest value in the original continuous test is not needed. The numerator and denominator of every maximal upper ratio are recorded in `moments/records.txt`.

### The fixed translation

At $U=2.593261$ and $\lambda=1.296630$ we have

$$2\lambda<U,\qquad L_{\mathrm{RA}}L_{\mathrm{RB}}<U^2.$$

These are the two strict comparisons in Section 21.

### The supremum over translations

For the polynomial of Section 22 one has

$$10^{12} b_0=5\,072\,432\,154\,515,\qquad
10^{12}M=68\,340\,008\,566\,054.$$

At $T=2.62198$ the required comparisons are

$$2^6 b_0<T^6,\qquad \lambda^6 M<T^6,\qquad
L_{\mathrm{TA}} L_{\mathrm{TB}}<T^2.$$

All comparisons are rational. Thus (13) holds at rates sufficient for Sections 21 and 23–26. Together with (23) and the scalar check, this proves both third-moment bounds in (3). By Sections 1–12 it also proves Theorems A, B and C, subject to the stated finite calculations.

<!-- page -->

## 34   How to verify the computation

The folder `moments` contains the finite data, integer programs and a short guide. From the root of the repository run

`python -B moments/verify.py --full`

This uses Python 3.12 and its standard library. The full run checks the scalar polynomial, verifies (23) by subdivision and reconstructs all four tests. It compares each exact upper ratio and its maximizing indices with the record. This checks all numerical premises of the proof apart from the cited logarithmic estimate.

### Components of the check

* `rigor.py` gives rational bounds on elementary functions, evaluates (23) at endpoints and verifies the interpolation margins between them.
* `weights.py` checks the scalar mean and evaluates (28) and (29), including the tails.
* `transfer.py` interpolates the supplied potentials, forms each rotation sum and checks all slopes up to sign. Some folded sums are also compared against direct evaluation.
* `exponents.py` checks the polynomial in Section 5, combines the rates, bounds the logarithms and verifies the two final counting exponents.
* `parameters.json` gives the actual cosine coefficients and potential knots. The verification concerns the supplied choices. It does not require any assertion about optimality of a search for parameters.

### What the shorter command does

Without `--full` the script reads the four maxima from the record and checks the arithmetic from those bounds to the claimed exponents. It also checks the scalar and tree polynomials. The short run does not verify the envelope or the coverage of all rotations.

The optional `moments/crosscheck.py` compares small examples directly, including a separate numerical Fourier computation. Its floating-point checks are diagnostic only. The reductions from the interval problem, the application of the logarithmic estimate and the two moment arguments are written mathematical proofs. We make no claim of formal verification of this note.

[Source, parameter files and reproduction guide](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/tree/main/moments)

<!-- page -->

## A.1   A limit theorem for two fixed translations

The two tests RA and RB have a further consequence. Here we identify the growth rate of the first norm in (3) and give a quantitative bound on small values. This appendix is independent of the proof of Theorems A–C.

Let $\mathcal U=\mathbb Z_3^\times$ have probability measure $\mu$ uniform on the units at every depth. Write $x_i(u)=(u\bmod 3^i)/3^i$ using least nonnegative representatives, and put $x_0=0$. For $u\in\mathbb Z_3$ take $P_d(u)=\prod_{i=1}^d w(x_i(u))$. Fix $z\in\mathcal U$, $b\in\mathbb Z_3$ and define

$$R_d^b(z,t)=\sum_{y\in B_d(z)}P_d(ty+b),\qquad t\sim\mu,\qquad d\geq1.$$

Both translations are fixed before the slope is drawn. The case $b=0$ gives $R_d(z,t)$ from Section 3. In this appendix $\rho$ denotes the growth rate of the scalar operator in Section 15.

> **Theorem D.** There is a number $1.296629<\rho<1.296630$ and an absolute $0<\xi<1$ such that, for every fixed pair $z,b$, the variables $V_d=(2\rho)^{-d} R_d^b(z,t)$ converge in $L^3(\mu)$ and almost surely to a positive random variable $Z_{z,b}$. The error in $L^3$ is $O(\xi^d)$ uniformly in the pair.

The limit is nonconstant on each of the two classes of $t$ modulo three. With $p=3/10000$ we have the uniform bound

$$\sup_{d,z,b}\mathbb E_\mu[V_d^{-p}]+\sup_{z,b}\mathbb E_\mu[Z_{z,b}^{-p}]<\infty.\tag{31}$$

In particular $\|R_d^b(z,\cdot)\|_s\asymp (2\rho)^d$ for $1\leq s\leq3$. The null sets in the theorem can depend on the pair. A supremum inside the expectation, as needed in the other half of (3), is a different problem.

<!-- page -->

## A.2   The exact scalar rate

Put $f_n=\mathcal L^n1$ and $B_n^*=\max f_n$. Reflection commutes with $\mathcal L$. For $0\leq x\leq1/2$ put $a=\pi x/3$. At the three child arguments the sum of $w$ and the sum of the absolute values of its derivatives in their own arguments are respectively

$$4\cos a,\qquad 2\pi(\sin a+\sqrt{3}\cos a)\leq4\pi.$$

The derivative formula holds off the corner. Each branch is absolutely continuous, so a derivative bound almost everywhere suffices. Reflection gives the bounds on the other half. In particular $\mathcal L1\geq2\sqrt{3}/3$. On applying the product rule to the branches we get

$$\operatorname{Lip}(\mathcal L f)\leq
\frac{4}{9}\operatorname{Lip}(f)+\frac{4\pi}{9}\|f\|_\infty.\tag{32}$$

The values at the endpoints agree for periodic $f$ since the three arguments are permuted modulo one. Thus (32) holds on the circle. Positivity gives $f_{n+1}\geq(2\sqrt{3}/3) f_n$. Divide (32) by $B_{n+1}^*$ and sum the geometric series to get

$$\operatorname{Lip}(f_n)/B_n^*\leq\frac{4\pi}{6\sqrt{3}-4}<2.$$

### From comparison to a limit

The circle has diameter $1/2$. Thus $\delta B_n^*\leq f_n\leq B_n^*$ where $\delta=1-2\pi/(6\sqrt{3}-4)>0$. Apply $\mathcal L^m$ and take maxima to get

$$\delta B_n^*B_m^*\leq B_{m+n}^*\leq B_n^* B_m^*.$$

Subadditivity of $\log B_n^*$ gives $\rho=\lim_n (B_n^*)^{1/n}$ and $B_n^*\geq\rho^n$. Iterating the lower estimate at multiples of $n$ gives $B_n^*\leq\rho^n/\delta$. Hence the functions $J_n=\rho^{-n} f_n$ are uniformly Lipschitz and bounded above and away from zero.

<!-- page -->

## A.3   Enclosing the rate and finding an eigenfunction

For the lower comparison use exactly the function $g_0$ of Section 16. Replace $3.1415926$ in $P$ by $3.1415927$ and sum through $j=7$ in place of 6. By Section 29 we have used an upper bound on $\pi$, and the alternating Taylor remainder is now positive. Thus this new polynomial bounds $\cos(\pi y)$ from below throughout $[0,1/2]$.

In the polynomial identity of Section 16 use $1.296629$ in place of $\lambda$ and extend both upper indices 10 to 11. Rational substitution gives

$$c_0<-4\cdot10^{-7},\qquad \sum_{i=1}^{11}|c_i|<2\cdot10^{-7}.$$

The check is included in `moments/weights.py`. Since $4x^2\leq1$ on the reflected interval, we have, together with Section 16,

$$1.296629\,g_0<\mathcal L g_0<1.296630\,g_0.$$

The continuous ratio $\mathcal Lg_0/g_0$ therefore has both its minimum and maximum strictly inside this interval. Iterating the comparison with those extrema and using the bounds $0.87\leq g_0\leq1$ proves the stated enclosure of $\rho$.

### Normalization

By Arzelà–Ascoli, a subsequence of the averages $n^{-1}\sum_{j=0}^{n-1} J_j$ converges uniformly to a positive symmetric Lipschitz function. Applying $\rho^{-1}\mathcal L-I$ to the averages gives $(J_n-J_0)/n$, uniformly tending to zero. The operator is bounded in the supremum norm.

Normalize the limiting function to have maximum one and call it $H$. Applying (32) to it gives

$$\mathcal L H=\rho H,\quad 0<\min H\leq H\leq1,\quad
\operatorname{Lip}(H)\leq\frac{4\pi}{9\rho-4}<1.7.\tag{33}$$

We next show that the original functions $J_n$ themselves converge to a positive multiple of $H$, at an exponential rate.

<!-- page -->

## A.4   Convergence of the scalar averages

For real Lipschitz functions on the closed interval $[0,1]$ define

$$\mathcal P F(x)=\sum_{a=0}^2p_a(x)F((x+a)/3),\qquad
p_a(x)=\frac{w((x+a)/3)H((x+a)/3)}{3\rho H(x)}.$$

The coefficients are nonnegative, sum to one and are Lipschitz on the interval. Moreover $p_0(x)\geq\eta$ for some $0<\eta<1$ since $w(x/3)\geq1$. We use the interval here because a single branch need not be periodic.

Write $\operatorname{osc}F=\max F-\min F$. This cannot increase under $\mathcal P$. Subtract $\min F$ when comparing coefficients at two points and apply the contraction $1/3$ to the matching function values. This gives

$$\operatorname{Lip}(\mathcal P F)\leq
\frac{1}{3}\operatorname{Lip}(F)+\sum_a\operatorname{Lip}(p_a)\operatorname{osc}F.$$

Hence $\operatorname{Lip}(\mathcal P^k F)\leq3^{-k}\operatorname{Lip}F+C_0\operatorname{osc}F$ with a fixed $C_0\geq1$. For two starting points $x,y$ separate mass $\eta^k$ from the path of $k$ consecutive zero branches for each. The corresponding arguments are $x/3^k,y/3^k$. The remaining masses each equal $1-\eta^k$. Thus

$$\operatorname{osc}(\mathcal P^k F)\leq
(1-\eta^k)\operatorname{osc}F+\eta^k3^{-k}\operatorname{Lip}F.$$

Choose $k$ with $(1+2C_0)3^{-k}<1$. In the seminorm $\operatorname{osc}F+\eta^k\operatorname{Lip}F/(2C_0)$, the contraction factor for $\mathcal P^k$ is at most the larger of $1-\eta^k/2$ and $(1+2C_0)3^{-k}$. Intermediate powers are bounded.

The ranges of $\mathcal P^n(1/H)=J_n/H$ lie in nested intervals shrinking exponentially to a point $c>0$. We obtain for some $0<\kappa<1$

$$\|J_n-cH\|_\infty+\operatorname{Lip}(J_n-cH)\ll\kappa^n.\tag{34}$$

<!-- page -->

## A.5   Differences with a terminal Fourier factor

For a periodic function $F$ with absolutely summable Fourier coefficients set $\|F\|_{\mathrm{abs}}=\sum_n|\widehat F(n)|$, using its continuous representative. Define

$$A_d^b(F)=\sum_{y\in B_d(z)}P_d(ty+b)F(x_d(ty+b)),\qquad
D_d^b(F)=A_d^b(F)-\mathbb E[A_d^b(F)\mid\mathcal F_{d-1}].$$

For $d\geq2$ we claim the following uniform estimate, with $\theta=0.9998$.

$$(2\rho)^{-d}\|D_d^b(F)\|_3\ll\theta^d\|F\|_{\mathrm{abs}}.\tag{35}$$

This norm of $F$ is unchanged by multiplying by a character of any integer frequency. That invariance will be important for small values.

### Changes to Sections 17–21

Take $r=\lfloor d/2\rfloor$ and $l=d-r$ as before. At precision $d$ choose an integer representative of $b$. The split in Section 18 now has $x_{y_0}=(t_0 y_0+b)/3^l$. The part involving $\sigma$ and the upper input $c'$ is still $\sigma y_0+t_0c'$ modulo $3^r$. Thus the same unit-frequency filter, product identity and convolution apply.

In the low vector replace $P_l(t_0y_0)$ by $P_l(t_0y_0+b)$. Test RA still applies. In the proof of (14) take the child outputs at $(t a_{\rm fin}+b)/3^{i+jh}$. The fresh rotation now has parent state $\{(t_i u+b)/3^i\}$ and index

$$j=\lfloor(t_i u+b)/3^i\rfloor+u\sigma\bmod Q.$$

It is still uniform. This gives the same rate, at any offset. In the high vector the only change to (22) is the initial factor $W_{b'}F$ with $0\leq b'<5$. Its absolute Fourier sum is $O(\|F\|_{\mathrm{abs}})$ by convolution and Section 15. Thus (20) costs $O((L_{\mathrm{RA}}L_{\mathrm{RB}})^r\|F\|_{\mathrm{abs}})$. From Section 33,

$$1<\sqrt{L_{\mathrm{RA}}L_{\mathrm{RB}}}<0.9998\cdot2\cdot1.296629<\theta\,2\rho,$$

which proves (35).

<!-- page -->

## A.6   Convergence of the weighted and unweighted sums

Define $M_d^b=(2\rho)^{-d} A_d^b(H)$ for $d\geq1$. Each word $y$ has two lifts, $y$ and $y+3^d$. For either lift separately the next trit of the product plus $b$ is uniform conditional on $\mathcal F_d$, since $y$ is a unit. The mean of the new weight times the terminal factor is $\mathcal LH=\rho H$ at the parent state. Thus

$$\mathbb E[M_{d+1}^b\mid\mathcal F_d]=M_d^b.$$

The first variable $M_1^b$ is a positive constant on each slope class modulo three and is bounded below by an absolute $a_0>0$, by (33). By (35) and Section 15 the sum of the $L^3$ norms of the differences converges. It follows that $M_d^b$ has a nonnegative limit $M_\infty^b$ in $L^3$ and almost surely, with

$$\|M_\infty^b-M_d^b\|_3\ll\theta^d,\qquad
\mathbb E[M_\infty^b\mid\mathcal F_d]=M_d^b.\tag{36}$$

Indeed the sum of the absolute differences is integrable, and we can take limits of the conditional expectations in $L^1$.

### Removing the eigenfunction

The same lifting argument over $D-d$ steps gives

$$\mathbb E[V_D\mid\mathcal F_d]=(2\rho)^{-d}A_d^b(J_{D-d}).$$

Sections A.2 and 15 bound $\|J_n\|_{\mathrm{abs}}$ uniformly. By (35), consecutive projections differ by $O(\theta^d)$ in $L^3$ at step $d\geq2$. The first projection is bounded, so $\|V_D\|_3\ll1$.

The last display differs from $cM_d^b$ pointwise by $O(\kappa^{D-d})V_d$ by (34). Summing the remaining differences and using (36) gives

$$\|V_D-cM_\infty^b\|_3\ll\theta^d+\kappa^{D-d}.$$

Take $d=\lfloor D/2\rfloor$ for $D\geq2$. This gives the claimed exponential convergence to $Z_{z,b}=cM_\infty^b$, also almost surely since the $L^1$ errors are summable.

<!-- page -->

## A.7   Nonconstancy and dependence on the parameters

Fix one of the two residue classes of $t$ modulo three. At depth two the three possible lifts of $t$ give all three two-element subsets in the corresponding output class $tz+b\bmod3$. In fact $tz+b$ runs over that class modulo nine, and the second element differs by the fixed nonzero step $3t$ modulo nine.

The first weight is constant within this component. If the output is a unit the three possible second states are, up to reflection, $1/9,2/9,4/9$. A maximizer of the symmetric $H$ lies in $[0,1/2]$ at distance at most $7/18$ from $1/9$. By (33),

$$H(1/9)\geq1-1.7\cdot7/18>1/3.$$

The bounds $\cos u\geq1-u^2/2$ and $\sin u\leq u$ for $u\geq0$ give $w(1/9)>1.8$ and $w(4/9)=2\sin(\pi/18)<0.35$. Thus $wH$ takes different values at these states.

If the output is zero modulo three, the states are $0,1/3,2/3$. At zero the eigenfunction equation reads

$$3\rho H(0)=2H(0)+2H(1/3).$$

Hence $H(1/3)<H(0)$, and again the three values of $wH$ cannot agree. The pair sums therefore vary in both cases. This makes $M_2^b$ nonconstant on the chosen slope class. By (36) the same holds for the limit.

### Uniformity

The positive lower bound for $M_1^b$ gives a uniform lower bound for the mean of $V_d$, since $H\leq1$. This proves the assertion about the norms for $1\leq s\leq3$. Further, if two parameter pairs agree modulo $3^d$, their martingales agree at depth $d$. Equation (36) gives

$$\|Z_{z,b}-Z_{z',b'}\|_3\ll\theta^d
\qquad(z\equiv z',\ b\equiv b'\bmod3^d).$$

To prove (31) we will compare the same sum at many output translations. This needs quantitative control of small factors in the product.

<!-- page -->

## A.8   Keeping low words of controlled cost

Take integers $d\geq r\geq6$. For $u\in\mathbb Z_3$, let $m_i(u)$ count the consecutive ones starting at position $i-1$ and reading down toward the units digit, stopping at the first different digit or the end. Define

$$C(u)=\sum_{i=1}^r m_i(u),\qquad
\Phi(u)=1-1_{\{m_r(u)\geq5\}}-\frac{16}{17r}C(u).$$

Call a low word good if $m_r<5$ and $C\leq17r/16$. The signed function $\Phi$ is at most the indicator of good words.

### A lower bound at each slope

Fix $t$ and take a uniform $y\in B_r(z)$. Put $u=ty+b$. At every step above the first digit, the two possible inputs give distinct output trits, since $t$ is a unit. Thus $\operatorname{Pr}(m_i\geq j)\leq2^{-j}$ for $j<i$ and $\operatorname{Pr}(m_i=i)\leq2^{1-i}$. Summing gives $\mathbb E_y m_i\leq1$. The probability of $m_r\geq5$ is at most $1/32$. We get

$$\mathbb E_y\Phi(ty+b)\geq1-1/32-16/17>1/40.\tag{37}$$

### Fourier cost of the restriction

Use the discrete Fourier transform with normalized coefficients as in Section 18. As a function of $u\bmod3^i$, the indicator of $m_i\geq j$ is the indicator of an interval. The first $j$ digits read from the top of this word are prescribed to equal one.

For any interval modulo $q$, the coefficient at $k\ne0$ has absolute value at most $1/(2\min(k,q-k))$ for $1\leq k<q$, by the geometric sum. The absolute Fourier sum is thus $O(1+\log q)$. Lifting from $3^i$ to $3^r$ preserves the sum, inserting zeros. Since $m_i=\sum_{j=1}^i1_{\{m_i\geq j\}}$, it follows that

$$\sum_{f\bmod3^r}|\widehat\Phi(f)|\ll r^2.\tag{38}$$

<!-- page -->

## A.9   Averaging translations

Let $h$ range uniformly over $0\leq h<3^{r-1}$, write $u=ty+b$ and $v=u+3h$. For $d\geq r$ define

$$Y_d^h=(2\rho)^{-d}\sum_{y\in B_d(z)}
\Phi(u)P_d(v)H(x_d(v)),\qquad \overline{Y}_d=\mathbb E_h Y_d^h.$$

For fixed $t,y$ at depth $r$, the shifted output $v$ is uniform in its class modulo three. The class is the same for every $y$ in the sum. Its first weight is fixed. The mean of the remaining weights times $H$ is $\rho^{r-1}H(x_1(v))$. There are $2^{r-1}$ choices of $y$. Therefore (37) gives

$$\overline{Y}_r=M_1^b\,\mathbb E_y\Phi(ty+b)\geq a_0/40.$$

### Controlling the new digits

For each fixed $h$, $Y_d^h$ is a martingale starting at $r$. The factor $\Phi(u)$ depends only on the low word and the slope through depth $r$, so the proof in Section A.6 still applies. For $d>r$ expand $\Phi$ as in (38). Each character can be written as

$$e(fu/3^r)=e(-3hf/3^r)e(3^{d-r}f x_d(v)).$$

Consequently at depth $d$ we have a linear combination of the sums $A_d^{b+3h}$ with terminal factors $H(x)e(3^{d-r}fx)$. All these factors have exactly the same absolute Fourier sum as $H$.

Subtract the conditional mean at depth $d-1$ and use (35) term by term. This gives $\|Y_d^h-Y_{d-1}^h\|_3\ll r^2\theta^d$ uniformly in $h$. Minkowski and summation imply $\|\overline{Y}_d-\overline{Y}_r\|_3\ll r^2\theta^r$. Hence

$$\mu\{\overline{Y}_d<a_0/80\}\ll r^6\theta^{3r}.\tag{39}$$

Since $\Phi$ is bounded above by the indicator of the good words, outside this exceptional set the shifted sum on good words has mass at least $a_0/80$.

<!-- page -->

## A.10   A bound for visits near a zero

To compare the shifted and original weights far beyond position $r$, we first discard a small part of the shifted sum. Give each word $v\bmod3^d$ mass

$$\nu_d(v)=\frac{P_d(v)H(x_d(v))}{3^d\rho^d H(0)}.$$

At depth zero we have unit mass. The three child masses add to the parent mass by (33), so the distributions are consistent. Put $\gamma=2/(3\rho)<1$. Conditional on any prefix, the probability of any specified sequence of $k$ further digits is at most $\gamma^k/\min H$, by canceling the prefix factors.

Call $v$ exceptional if for some $i=r+j\leq d$ with $j>r/128$ one has

$$|x_i(v)-1/2|\leq3^{-j/2}.$$

When $j$ is large this forces the last $\lfloor j/2\rfloor-1$ newly exposed trits to equal one. Indeed the central interval specified by $k$ leading ones in $x_i(v)$ has radius $3^{-k}/2$. Consequently the total $\nu_d$ mass of these words is $O(\gamma^{r/256})$, by the geometric series in $j$, enlarging the constant for small $r$.

### The distribution seen by the slope

Let $B_d^h$ denote the sum defining $Y_d^h$ with $\Phi(u)$ replaced by the indicator of exceptionality of $v$. For fixed $y,h$, the random variable $v=ty+b+3h$ is uniform on two residue classes modulo three, lifted to depth $d$. Its point probabilities are at most $3/(2\cdot3^d)$.

Summing over $2^{d-1}$ inputs thus gives

$$\mathbb E_t B_d^h
\leq\frac{3H(0)}{4}\sum_{v\ \mathrm{exceptional}}\nu_d(v)
\ll\gamma^{r/256}.$$

Average in $h$ and use Markov's inequality. Except for a set of slopes of measure $O(\gamma^{r/256})$ we have $\mathbb E_h B_d^h\leq a_0/160$. Combining with (39) leaves shifted mass at least $a_0/160$ on pairs with good $u$ and nonexceptional $v$.

<!-- page -->

## A.11   Comparing the two products

Fix a pair of words retained at the end of Section A.10. Recall $v=u+3h$, $0\leq3h<3^r$. First, $w(3x)\leq3w(x)$ by the triple-angle identity. If $m_i(u)=0$ we have $w(x_i(u))\geq1$ since the top digit is 0 or 2. Applying the triple-angle estimate through the run of ones, and using $w(x_0)=2$ if it reaches the end, gives

$$w(x_i(u))\geq3^{-m_i(u)}.$$

For $i\leq r$ the ratio of all shifted to original factors is therefore at most $2^r3^{17r/16}$ by goodness.

### The intermediate positions

Write $i=r+j$, $j>0$. The circle distance between the two new states is at most $3^{-j}$. Starting with $m_r(u)\leq4$, the triple-angle inequality gives $w(x_i(u))\geq3^{-4-j}$. Thus, using the Lipschitz constant $2\pi$ of $w$,

$$\frac{w(x_i(v))}{w(x_i(u))}\leq1+2\pi\cdot3^4<1024.$$

Use this estimate only for $j\leq r/128$. These factors together cost at most $1024^{r/128}$.

### The remaining factors

For $j>r/128$ use nonexceptionality at $v$. The distance of $x_i(u)$ from $1/2$ is at least $3^{-j/2}-3^{-j}\geq(1-1/\sqrt{3})3^{-j/2}$. Since $w(x)\geq4|x-1/2|$ on $[0,1]$ by concavity of sine on $[0,\pi/2]$, the ratio is at most $1+O(3^{-j/2})$. The product of these bounds is bounded absolutely.

The terminal ratio of eigenfunctions is at most $1/\min H$. We have proved

$$P_d(v)H(x_d(v))\ll 7^r P_d(u)H(x_d(u)),\tag{40}$$

since $2\cdot3^{17/16}1024^{1/128}<7$ by raising to the power 128. This comparison holds for each retained term.

<!-- page -->

## A.12   Small values and a negative moment

By (40) the average shifted mass retained in Section A.10 is at most a constant times $7^r M_d^b$. Each comparison uses exactly the original input $y$, so no multiplicity factor is needed when averaging over $h$. By (39) and Section A.10, there is an absolute $c_1>0$ such that for $d\geq r\geq6$

$$\mu\{M_d^b<c_1 7^{-r}\}\ll r^6\theta^{3r}+\gamma^{r/256}.\tag{41}$$

This also holds for $1\leq d<r$, decreasing $c_1$ if necessary. Choose one input path. The first weight is at least one. At each later digit at least one of the two choices gives a trit different from 1 and hence a weight at least one. Thus $M_d^b\geq(\min H)(2\rho)^{-d}$.

### Summing the tail

The two comparisons required to sum (41) are

$$\gamma^{1/256}<\theta^3,\qquad 7^{3/10000}\theta^3<1.$$

For the first, use $\gamma<2/3$ and $(1-1/5000)^{768}\geq1-768/5000>2/3$. For the second use $7<\exp(2)$ and $(1-1/5000)^{10000}<\exp(-2)$.

With $p=3/10000$, split at the consecutive thresholds $c_1 7^{-r}$. The bound is uniform in $d,z,b$ and gives

$$\mathbb E_\mu (M_d^b)^{-p}\ll1+\sum_{r\geq6}7^{p(r+1)}r^6\theta^{3r}<\infty.$$

Since $V_d\geq M_d^b$, the same holds for $V_d$. Almost sure convergence and Fatou's lemma give (31), interpreting the negative power at zero as infinity. This proves strict positivity almost surely for each fixed $z,b$, completing Theorem D.

The argument uses only the scalar estimate and the two transfer tests RA and RB from the computational part. Its conclusion concerns a family of weighted products, without any claim that the digit-omission count stays bounded.

<!-- page -->

## References and attribution

**[1]** Per Ullberg (lead), Mika and Nyx (AI), *Counting powers of two with missing ternary digits*, research draft, 3 December 2026. This work supplies the moment method and the use of a trigonometric majorant.

[Versioned manuscript and programs](https://github.com/hmzakat-byte/erdos-406-research/tree/bea86bbbffd70a8f499f5c34ff2cd1e1efa949e3/counting)

**[2]** Jorge Camarero Vera (research direction and supervision), *Counting missing ternary digits of scaled powers of two on intervals*, Result IX, 2026. The interval reduction, choice of low and leading tests, and the tree estimate are adapted from this work under CC BY 4.0, via [3]. See its account of earlier work and AI contributions.

[Result IX and verification material](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/009-interval-counts)

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)

**[3]** OpenAI Codex, *Ternary digit omissions in intervals of exponents*, Note III of this series. Sections 1–6 here retain the translated targets and much of the initial argument of that note. The estimates for the two moments, the small-denominator summation and the numerical inputs have changed.

[Earlier note with its own numerical checks](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/02d353398cd15ba5071d012cf7bb091d7716cab2/paper/intervals.pdf)

**[4]** I. V. Bondareva, M. Yu. Luchin and V. Kh. Salikhov, Chebyshevskii Sbornik 19 (2018), no. 1, 15–25. We apply Theorem 1 on p. 18 in (10).

[Article and original text at Math-Net.Ru](https://www.mathnet.ru/eng/cheb619)

### Scope

This is a partial result on Erdős problem 406. OpenAI Codex (GPT-6) developed the changes, calculations and text for the publishing account holder. The note has not been independently refereed. No claim of priority, endorsement or human verification is made.

[Statement of the original question](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0406)
