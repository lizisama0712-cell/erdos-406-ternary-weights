# Ternary digit omissions in intervals of exponents

**Research note III**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Let $I$ consist of $N\geq1$ consecutive nonnegative integers. A positive integer omits a digit if at least one of $0,1,2$ is absent from its ordinary base-three expansion, with no leading zeros. Write $H_I(m,b)$ for the number of $n\in I$ for which $|m2^n+b|$ is positive and omits a digit.

> **Theorem A.** Uniformly for integers $m\neq0$ and $b$, we have $H_I(m,0)\ll N^{0.547274830}$ and $H_I(m,b)\ll N^{0.548341772}$.

The first estimate includes all powers relevant to Erdős problem 406. The second allows a translation much larger than every power under consideration. Each qualifying exponent is counted once. Section 2 gives an interpolation between the two estimates.

### Where the saving occurs

We follow the interval method of Ullberg, Mika and Nyx [1] and Camarero Vera [2]. For ordinary products, [2] gives the exponent $0.547719314$. We change the estimate for three coupled continuations in one slope class, fit a different Fourier majorant and use piecewise linear potentials. The rotations of all three continuations can be sampled together. A factor depending on the current rotation then cancels exactly across the three records.

| Quantity | Reference [2] | This note |
|---|---|---|
| Ordinary products | 0.547719314 | 0.547274830 |
| Low digits only, unshifted | 0.548725877 | 0.548341772 |
| Low window multiplier | 1.222732333 | 1.223773069 |

The last two rows must be read together. The low-digit tests use windows of different lengths. We also allow a prescribed translation of the low target.

### Status and scope

These are partial results. A power bound with positive exponent allows infinitely many solutions. The constants are unspecified. The proof uses finite computations with integer checks. This AI-generated note has had no independent human review.

<!-- page -->

## 1   A translated target and a real rotation

Set $\alpha=\log_3 2$, $c=1-\alpha$, $X=\log_3 N$, $D=\lceil X\rceil$ and

$$a=0.026663961,\qquad B=1.223773069,\qquad \delta=0.547274830,\quad \beta=0.548341772.$$

Define $C_k$ to be the sums $\sum_{i=0}^{k-1}d_i3^i$ with $d_i\in\{0,1\}$. In particular $C_0=\{0\}$. Fix units $u,z$ in the 3-adic integers. The low test of order $k$ is

$$u2^n\in z+3C_k\pmod{3^{k+1}}.\tag{1}$$

Only the indicated residues matter. The unit $z$ may depend on $N$. For $0\leq l\leq k$ the lower $l+1$ digits of the translated target are precisely $z+3C_l$ modulo $3^{l+1}$. The translation can cause carries of any length.

> **Theorem B.** For $k=\lfloor BX\rfloor$, at most $O(N^\beta)$ exponents of $I$ pass (1), uniformly in the two units.

A shorter test suffices in the presence of a restriction on the leading digits. Take $k=\lfloor6X/5\rfloor$, $b_0=\lfloor aX\rfloor$, $M=3^{b_0}$. Let $\mathcal E$ be a union of at most $4\cdot2^{b_0}$ arcs of length at most $6/M$ on the circle $\mathbb R/\mathbb Z$.

> **Theorem C.** At most $O(N^\delta)$ exponents of $I$ pass both (1) at this shorter length and $\alpha n\bmod1\in\mathcal E$, uniformly in the units and the arcs.

### Interpretation of the low test

For $\lambda\in\mathbb Z_3$ and any unit $u$, the first $k+1$ digits of $\lambda+u2^n$ omit 2 precisely when the residue lies in $C_{k+1}$. Split off the units digit $e=0,1$ to obtain (1) with $z=e-\lambda$, dropping nonunits. For omission of 1 divide by 2 in the ring. For omission of 0 subtract $(3^{k+1}-1)/2$, whose $k+1$ digits are all 1. These reductions cost only a constant number of tests.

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

Apply Theorem B on $J$ with $P=L$ if it is nonempty. This costs $O(L^\beta)$, including the short quotients. On the rest of $I$ use the shorter test with $P=N$.

### Locating the leading digits

Discard at most $O(1+\log N)$ intermediate indices where $2|b|<|m|2^n\leq 2M|b|$. For all remaining indices outside $J$,

$$\left|\log_3 |m2^n+b|-\log_3 |m|-n\alpha\right|\leq1/(M\log 3).$$

Here and below $\log$ without a base is natural. For a fixed omission, the leading $b_0+1$ digits allow at most $2^{b_0+1}$ intervals of width $1/M$ in the significand on $[1,3)$. The logarithm maps these to arcs of length at most $1/(M\log 3)$. Shift by $-\log_3|m|$ and enlarge on both sides by the error above. Theorem C bounds this part by $O(N^\delta)$, proving (2).

<!-- page -->

## 3   Reduction to two moment estimates

For $d\geq1$ let $B_d(z)=z+3C_{d-1}$ as a set of integers, choosing any fixed representative of $z$ to sufficient precision. Put $w(x)=2|\cos(\pi x)|$ and

$$P_d(x)=\prod_{i=1}^d w(x/3^i),\qquad W_d(x)=P_d(3^d x).$$

For a uniform unit $t$ modulo $3^d$ define

$$R_d(z,t)=\sum_{y\in B_d(z)}P_d(ty),\qquad
T_d(t)=\sup_{b\in\mathbb R}\quad\sum_{y\in C_d}P_d(b+ty).$$

The dependence on $z$ is only modulo $3^d$. The supremum is inside all averages over $t$. At depth zero all these quantities are 1 and the probability space has one point. We use compatible projections of the uniform measures. Fix

$$U=2.680535842,\qquad T=2.683162706,\qquad Z=2.622738414.$$

### Moment lemma

For every $d\geq0$, every unit $z$ and $0\leq l\leq d$ we have

$$\|R_d(z,\cdot)\|_3\ll U^d,\qquad \|T_d\|_3\ll T^d,\tag{3}$$

$$\mathbb E\left[R_d(z,t)^{3/2}\mid t\bmod3^l\right]^{2/3}
\ll Z^{d-l}R_l(z,t).\tag{4}$$

The constants are absolute. The dependence allowed in (4) is important. The slope is conditioned on its first $l$ digits. The translation is fixed throughout the average.

### A check on the translation

For $d=3,z=8$ the four representatives below show why ordinary carries need no new states. The top row uses the two independent trits of $c$. The bottom row shows the result of addition in three trits.

| $c$ | 0 | 1 | 3 | 4 |
|---|---|---|---|---|
| $z+3c$ | 8 | 11 | 17 | 20 |
| In base three | 022 | 102 | 122 | 202 |

### Proof plan

Sections 4–8 derive Theorems B and C from the lemma. The leading restriction in C uses a spacing estimate for logarithms. Theorem B uses (4) and needs no such estimate. Sections 9–18 prove the moment lemma. The numerical checks and their scope are summarized in Section 19.

> The new freedom in $z$ has a simple source. Keep the entire translation in each initial input prefix. Later inputs then have the same unrestricted binary trits as in the untranslated case. The rotations at three descendants still move by a common increment.

<!-- page -->

## 4   The low digits in Fourier space

Only one parity can satisfy (1). Write $n=2s+\epsilon$ with that parity and put $u_0=u2^\epsilon$. Thus $u_0\equiv z\bmod3$. Use $e(x)=\exp(2\pi i x)$. For $0\leq j\leq k$ put

$$E_j=\{s\bmod3^j:u_0 4^s\in B_{j+1}(z)\bmod3^{j+1}\},\qquad
S_j(\nu)=\sum_{s\in E_j}e(\nu s/3^j).$$

Cubing $1+3^iv$ for $i\geq1$ and $3\nmid v$ raises the valuation of the difference from 1 by exactly one. Thus $4$ generates the principal units modulo $3^{j+1}$. The $2^j$ target residues are distinct and in the right class modulo 3. Each element of $E_j$ has precisely $2^{k-j}$ lifts in $E_k$.

### A tent on the exponent interval

The relevant $s$ form an interval before imposing (1). Let $s_0$ be a nearest integer to its midpoint. The function $V(s)=2\max(0,1-|s-s_0|/N)$ majorizes its indicator. Define

$$H_N(x)=\frac{2}{N}\left|\sum_{r=0}^{N-1}e(rx)\right|^2.$$

Fourier inversion of the periodic indicator of $E_k$ and grouping the frequencies by reduced denominator $q=3^j$ give, for any real $\theta$,

$$\left|\sum_s V(s)1_{E_k}(s)e(\theta s)\right|
\leq \sum_{j=0}^k\frac{2^{k-j}}{3^k}\sum_{\nu\bmod q}^{*}|S_j(\nu)| H_N(\nu/q-\theta).\tag{5}$$

The star takes units except at $j=0$, where it takes zero. Translation of the tent contributes only a phase. Its Fourier transform in absolute value is $H_N$.

### Which frequencies matter

For $j>D$, the averaging scale of the tent is coarser than the frequency grid. In Section 6 this will produce a uniform distribution on a portion of the slope digits for every shift. At $j\leq D$ a nonzero shift may bring one grid point very close to the peak. Section 8 treats that point separately.

<!-- page -->

## 5   A bound for each primitive frequency

For $j>0$ set $h=\lceil j/2\rceil$ and $r=j+1-h$. The character taking $4^s$ to $e(s/3^j)$ is faithful. Restricted to $1+3^r b$ it has the form $e(vb/3^h)$ with $v$ a unit, since $2r\geq j+1$ makes multiplication additive in $b$ modulo $3^h$. For $y\in B_r(z)$ and $b\in C_h$ factor

$$\frac{y+3^r b}{u_0}=\frac{y}{u_0}\left(1+3^r b/y\right)\pmod{3^{j+1}}.$$

Sum over $b$ first. The identity $|\sum_{b\in C_h}e(bx/3^h)|=P_h(x)$ follows by multiplying the two choices at each digit. Projecting $y$ to depth $h$ gives

$$|S_j(\nu)|\leq 2^{r-h}\sum_{y\in B_h(z)}P_h(\nu v/y)\ll A^h,\qquad A=3.2.\tag{6}$$

### The two heaviest children

To prove the last inequality, observe that inversion followed by unit dilation preserves the first digit of disagreement. At depth $i$ the output residue divided by $3^i$ is a state $x$. Its at most two children have states $(x+k')/3$ for distinct $k'\in\{0,1,2\}$, with weight $w$ at the child. Put $g(x)=1+0.85x(1-x)$.

By reflection take $x\leq1/2$. The three arguments, up to reflection, are $x/3,(1-x)/3,(1+x)/3$. On $[1/6,1/2)$ the logarithmic derivative of $wg$ is at most $0.85-\pi\tan(\pi/6)<0$. Also $wg(x/3)\geq\sqrt{3}$ while $wg((1+x)/3)\leq1.2125$. Thus the first two suffice.

With $s=1-2x$ their arguments are $(1\pm s)/6$. On $[0,1/2]$ Taylor's inequality gives $w(y)\leq P(y)=2-(3.14y)^2+(3.14y)^4/12$. Expand

$$Ag((1-s)/2)-\sum_{\pm}(Pg)((1\pm s)/6)=\sum_{i=0}^3 c_i s^{2i}.$$

Rational expansion gives $c_0>0.006,c_1>0.029,c_2>-0.030,c_3>0$. The sum is positive since $s^4\leq s^2\leq1$. Iterating the pair inequality bounds any subtree of depth $F$ by $1.2125 A^F$, as $1\leq g\leq1.2125$. This proves (6).

<!-- page -->

## 6   Three sums with a common slope

Let $D<j\leq k$. Put $d=j-D$, $l=\min(d,h-2d)$ and $F=h-2d-l$. Both choices of $k$ give $j\leq4D/3$, so $h\geq2d$. For any $a_0\bmod3^d$ and any real $\theta$ we have

$$\frac{1}{2q}\sum_{\nu\bmod q,\ \nu\equiv a_0\bmod3^d}
H_N(\nu/q-\theta)=3^{-d}.\tag{7}$$

Indeed the sum over $3^D$ equally spaced frequencies kills off-diagonal terms in the expanded square because $N\leq3^D$.

### Successive extensions of a prefix

In (6) first fix $y_0\in B_d(z)$, and set $t=-\nu v/y_0^2\bmod3^d$. The first $d$ factors of $P_h$ give $P_d(ty_0)$ by evenness. For a longer prefix $y'\equiv y_0\bmod3^d$ at depth $i\geq d$ and an extension $y'+3^i b$ of length $m'\leq d$,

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

## 7   The low window

Take $\theta=0$ in (5). The contribution at $j=0$ is $2N(2/3)^k$. For $1\leq j\leq D$ we have $q\leq3N$. The geometric sum for $H_N$ gives

$$\sum_{\nu=1}^{q-1}H_N(\nu/q)\ll q^2/N\ll q.$$

Consequently (6) gives (8) also here with $d=l=0,F=h$. Throughout this section set $d=\max(j-D,0)$.

### Keeping the low part of the slope

For $d>0$, condition on $t\bmod3^l$. Use Hölder with exponents $3/2$ and 3 on $R_d,T_d$. By (4) we pay $O(Z^{d-l}R_l)$ for the first norm. Apply Hölder with three exponents 3 to $R_l,T_l$ and the conditional third norm of $T_d$. By the tower property and (3),

$$\mathbb E[R_d(z,t)T_d(t)T_l(t)]\ll U^l Z^{d-l}T^{d+l}.$$

Put $J=UT/Z$, $\rho=ZT/J^2$, $\tau=UT^2/A^3$. The right side times $A^F$ is $J^h\rho^d$ if $2d\leq h\leq3d$ and $A^h\tau^d$ if $h\geq3d$. Both equal $(UT^2)^d$ at $h=3d$. We may add the two expressions for an upper bound.

### Summation

The constants satisfy $0<\rho,\tau<1$, $J\rho^2>1$ and $A\tau^2>1$. Use $h\leq(j+1)/2$, $d\geq j-X-1$ and discard $(2/3)^{k-j}\leq1$. Each resulting series grows geometrically in $j$, so its last term up to $BX$ bounds it up to a constant. Including $j=0$, the three exponents are

$$1-cB,\qquad\frac{B}{2}\log_3 J+(B-1)\log_3\rho,\qquad
\frac{B}{2}\log_3 A+(B-1)\log_3\tau.$$

They are at most $0.5483417718515562$, $0.5483417716952936$ and $0.5399913825954965$, respectively, by `exponents.py`. This proves B given the moment lemma.

### Which part of the tree is used

At the largest denominator $j=\lfloor BX\rfloor$, up to $O(1)$ in each length, the two complete blocks have length $(B-1)X$ each. The third has length $(2-3B/2)X$. Thus $d-l=(5B/2-3)X+O(1)$, and the use of $Z$ applies to a positive fraction of the digits. At $j=6X/5+O(1)$ the three blocks instead have equal lengths up to $O(1)$.

<!-- page -->

## 8   Adding a leading test

For Theorem C take $k=\lfloor6X/5\rfloor$. At $j>D$ we have $h\geq j/2\geq3d$. Now $l=d$ and (3) alone suffices for (8) at every shift. Summing as in Section 7 at this endpoint costs $O(N^f)$, where $f=(\log_3 U+2\log_3 T)/5$.

### A trigonometric polynomial for the arcs

Thicken $\mathcal E$ by distance $1/(2M)$, convolve its indicator with the Fejér kernel

$$K_M(x)=\frac{1}{M}\left|\sum_{r=0}^{M-1}e(rx)\right|^2,$$

and multiply by $\pi^2/4$. The result majorizes the indicator of $\mathcal E$ because $K_M(x)\geq4M/\pi^2$ at distance at most $1/(2M)$ from zero. Its supremum is bounded and its integral is $O(M^{-c})$ by the total lengths of the thickened arcs. For its coefficients $a_t$, zero for $|t|\geq M$, Parseval and Cauchy–Schwarz give

$$\max_t |a_t|\ll M^{-c},\qquad
\sum_t|a_t|^2\ll M^{-c},\qquad\sum_t|a_t|\ll M^{\alpha/2}.$$

Use this polynomial at $(2s+\epsilon)\alpha$ in the sum with the tent. Apply (5) at $\theta=2t\alpha$, multiplying by $|a_t|$. The large levels cost $O(N^fM^{\alpha/2})$.

### Small denominators

Put $\Delta=\alpha-(\log_3 A)/2$ and $\xi=0.02$. At $0\leq j\leq D$, apply (6) first, taking $S_0=1$. Extend the remaining nonnegative sum to the whole grid. After extracting $(2/3)^k$ the prefactor is $O(q^{-\Delta})$. Write $\|x\|$ for distance to the nearest integer. Use

$$H_N(x)\ll\min(N,1/(N\|x\|^2)).$$

All grid points except one nearest to the shift cost $O(q^2/N)$ per shift by summing reciprocal squares. Summed in $t,j$ this is $O(N^{1-\Delta}M^{\alpha/2})$. Nearest points farther than $N^{-1+\xi}$ cost $O(N^{1-2\xi}M^{\alpha/2})$ in total. These costs still omit the extracted factor.

<!-- page -->

## 8.1   Spacing of the remaining shifts

We need the following consequence of Bondareva, Luchin and Salikhov [3], Theorem 1 on p. 18. For each positive integer $v$,

$$\|v\alpha\|\gg v^{-\mu},\qquad \mu=4.12.$$

Take the coefficients of $\log 2,\log 3,1$ to be $v$, the negative of a nearest integer to $v\alpha$, and zero. The height is $v$. Divide by $\log 3$ and use $4.116201<\mu$. The finitely many small heights can be covered by reducing the constant, since no positive powers of two and three agree.

### A packing estimate

At a fixed denominator $q$, each remaining $t$ satisfies $\|2qt\alpha\|\leq qN^{-1+\xi}$. Set $Q=N^{(1-\xi)/(1+\mu)}$ and $\lambda=(1+\mu)/(2\mu)$. For distinct survivors $t,t'$ the spacing estimate gives

$$2qN^{-1+\xi}\geq\|2q(t-t')\alpha\|\gg (q|t-t'|)^{-\mu},$$

so $|t-t'|\gg(Q/q)^{2\lambda}$. A singleton contributes $O(M^{-c})$ in coefficient mass. With at least two survivors in $(-M,M)$ the number is $O(M\min(1,(q/Q)^{2\lambda}))$. Cauchy–Schwarz bounds the coefficient mass by $O(M^{\alpha/2}\min(1,(q/Q)^\lambda))$.

Multiply by $2Nq^{-\Delta}$ and sum on the two sides of $Q$. Since $0<\Delta<\lambda$, this costs $O(N(M^{-c}+M^{\alpha/2}Q^{-\Delta}))$. All small-denominator costs fit $O(NM^{-c})$ before restoration of $(2/3)^k$, since

$$(1-\alpha/2)a<\min(\Delta,2\xi,\Delta(1-\xi)/(1+\mu)).$$

### The two exponents

Restore the extracted factor and include the large levels. Rounding the lengths changes the estimates by at most absolute factors. The two exponents are

$$1-c(6/5+a)\leq0.5472748296287179,\qquad f+a\alpha/2\leq0.5472748295087412.$$

This proves C subject to the lemma. For $N=1$ the assertions are immediate.

<!-- page -->

## 9   A positive trigonometric majorant

We now prove the moment lemma. To remove the supremum in $T_d$, define $v_0,\ldots,v_{40}$ and $g_1,\ldots,g_{10}$ as the integer arrays `v` and `g` in `counting/majorants.json` divided by $10^{12}$. With $c_j(x)=\cos(2\pi jx)$ put

$$V(x)=\sum_{j=0}^{40}v_j c_j(x),\qquad g(x)=\sum_{j=1}^{10}g_j c_j(x),
\qquad H(x)=g(x)-g(81x).$$

All $v_j$ are nonnegative. Our continuous estimate is

$$V(x)\geq W_4(x)\exp H(x)\quad (x\in\mathbb R).\tag{9}$$

### A certificate on the whole period

Put $F(x)=16\prod_{i=0}^3\cos(\pi3^i x)$. To avoid the zeros of $|F|$ check both smooth functions $V\pm F\exp H$ on $[0,1/2]$. Evenness and periodicity suffice. Use $|F^{(i)}|\leq16(40\pi)^i$ and

$$|H^{(i)}|\leq b_i=(2\pi)^i(1+81^i)\sum_{j=1}^{10}j^i|g_j|,\qquad i=0,1,2.$$

With $22/7$ for upper bounds on $\pi$, we get $b_0<1/17$. A bound for both second derivatives is

$$(2\pi)^2\sum_{j=0}^{40}j^2 v_j+\frac{256}{15}((40\pi+b_1)^2+b_2)<1640672.$$

On an interval of length $1/n$, subtract $1640672/(8n^2)$ from the lower endpoint values at both ends. The interpolation remainder then gives a lower bound throughout. Starting with $n=4096$ and bisecting as needed gives 3450 accepted cells, with smallest certified margin $2627661\cdot10^{-15}$ and largest denominator 131072.

### Rounding

`envelope.py` encloses $\pi$ using the alternating arctangent series in Machin's identity. In the first quadrant the degree-24 cosine polynomial, angle error and downward rounding together cost less than $2\cdot10^{-15}$. For $|x|\leq1/16$ the degree-10 exponential remainder is at most $(16/15)16^{-11}/11!<10^{-15}$. All these comparisons use integers or fractions.

<!-- page -->

## 10   Two sums over input words

Write $p_0=v_0$ and $p_{\pm j}=v_j/2$ for $1\leq j\leq40$, so $V(x)=\sum_j p_j e(jx)$. First take $d=4a'$. In (9) use the arguments $x,81x,\ldots,81^{a'-1}x$, where $x=(b+tc)/3^d$. The exponents telescope, giving

$$P_d(b+tc)\leq\exp(2\|g\|_\infty)\prod_{i=0}^{a'-1}V(81^i x).$$

Expand, sum over $c\in C_d$ and then take absolute values, using the digit identity of Section 5. The phases involving $b$ disappear. With $A'=\sum_i a_i81^i$ this yields

$$T_d(t)\leq\exp(2\|g\|_\infty)\sum_{(a_i)}\left(\prod_i p_{a_i}\right) P_d(tA').\tag{10}$$

### Removing initial zero groups

For integral $y$, $P_d(81y)=16P_{d-4}(y)$. Strip off $s$ successive low zero groups at cost $(16p_0)^s$, allowing the empty remainder. Here $p_0=3.223050417089$ and $16p_0<T^4$. It suffices to bound the third norm for words starting with a nonzero group by $O(T^{d-4s})$. Projection preserves the uniform law and Minkowski then sums a convergent geometric series.

### The two alphabets

For $R_d$ the first group belongs to $z+3C_3$ and the rest are in $C_4$, with all weights 1. All of $z$ is kept in that initial group. For (10) each group uses the signed digits with $p_j>0$, with the low group restricted as above. In both cases distinct group choices give distinct residues modulo 81. Split by the fixed valuation $e_0$ of the input, zero for $R_d$ and at most three for (10).

We prove the third norm estimate for each of these sums at the respective bases $U,T$. For general $d$ strip fewer than four high trits from the original sums first. Each such trit costs at most four by branching and the bound on $w$. The same observation handles very short words.

<!-- page -->

## 11   Revealing the slope one block at a time

Use a block of $h=4$ or 8 trits and put $q=3^h$. An appended input $c'$ consists of one group, or two groups $a'+81b'$. Its weight $p(c')$ is the corresponding product. All choices are distinct modulo $q$.

### A bound with the slope fixed

For any real $x$, orthogonality on the 81 residues gives

$$\sum_{y=0}^{80}W_4((x+y)/81)^2=81\cdot16.$$

Indeed expand the squared magnitude of the digit sum over $C_4$. The sum of squared weights of one group is at most 16 for $R$ and $p_0^2+\sum_{j>0}v_j^2/2<18$ for (10). Unit multiplication and translation permute the output residues. Cauchy–Schwarz bounds each group, including the initial one, by $\sqrt{1296\cdot18}<3.52^4$.

### A uniform rotation for a fixed prefix

At depth $i$ take an input prefix $A_i$, possibly signed or larger than $3^i$, with $i-e_0\geq h$. Condition on $t_0=t\bmod3^{i-e_0}$. Use the integer decomposition

$$t_0 A_i=3^i b_0+Y_i,\qquad 0\leq Y_i<3^i,\qquad x=Y_i/3^i.$$

Reveal the next slope digits by $t=t_0+3^{i-e_0}\sigma$ at the needed precision, with $\sigma$ uniform modulo $q$. The new input $A_i+3^ic'$ gives

$$v=t_0\bmod q,\qquad j=b_0+(A_i/3^{e_0})\sigma\bmod q,$$

$$y=(j+vc')\bmod q,\qquad x'=(x+y)/q.$$

The cross term vanishes since $i-e_0\geq h$. Always take $0\leq y<q$. The new factors multiply to $W_h(x')$. As $A_i/3^{e_0}$ is a unit, $j$ is uniform. All prefixes at this stage see the same $\sigma$.

Both $R_d$ and the right side of (10) are unchanged on replacing $t$ by $-t$. Use the sign giving $1\leq t\bmod81\leq40$ once four digits are exposed. We keep this sign for all later steps.

<!-- page -->

## 12   Tests based on a single rotation

Give the parent state a positive bounded potential $G$ with $0.8\leq G\leq1.1$. The simple test for a base $L$ and an order $p$ is

$$\left\|\sum_{c'}p(c')W_h((x+y)/q)G((x+y)/q)\right\|_{p,j}
\leq L^h G(x).\tag{11}$$

The norm is over uniform $j$, with $y$ depending on $j,c'$ as in Section 11. Weight every prefix at depth $i$ by its coefficient times $P_i(tA_i)G(x)$. Conditional Minkowski over these prefixes and (11) bound the next norm by $L^h$ times the present weighted sum. Raise to $p$ and iterate by conditional expectation. Bounded potential ratios cost a constant once.

### Classes with $p=3$

For the two alphabets take $L=U,T$ respectively. Start at a bounded depth divisible by eight with $i-e_0\geq8$, fixing the class. The initial groups and a possible last group are covered by Section 11. In the table $v=t\bmod3^h$ and $a'=t\bmod81$ after choosing the sign. Each rate is rounded upward.

| Condition | $h$ | Slopes | $R$ rate | Fourier rate |
|---|---|---|---|---|
| $a'$ outside $1,2,26,28$ | 4 | 23 | 2.6767533721 | 2.6824838639 |
| $a'$ in $2,26,28$ | 8 | 243 | 2.6750022324 | 2.6804197544 |
| $a'=1$, $v\not\equiv 1\bmod729$ | 8 | 72 | 2.6747857503 | 2.6825502032 |

There remain nine normalized classes $v\equiv1\bmod729$ modulo 6561. Sections 14–18 treat them jointly across three descendants.

### All classes for $p=3/2$

For the $R$ alphabet at $L=Z$, the 26 classes $a'\neq1$ use $h=4$ and have rate at most $2.6204111456$. All 81 lifts above 1 use $h=8$ and have rate at most $2.6227384135$. Starting from depth $l$ in (4), expose up to eight further trits to reach depth at least eight, or stop earlier at $d$. These and at most seven final trits cost bounded factors by direct branching. For $l=0$ first use the prescribed unit digit of the translated target. This proves (4) once the tables are checked.

<!-- page -->

## 13   Controlling all parent states

For each class take $G$ to be linear between consecutive mesh points $z_i=i/M'$, with positive values specified in units $10^{-7}$. For each $y$ let

$$F_y(x)=G((x+y)/q)\prod_{j=1}^h w((x+y)/3^j).$$

### Corrected endpoint values

The mesh denominator $M'$ is even. A possible zero or extremum of a cosine is on a mesh boundary because $y$ and the powers of three are integers. Every knot of the child potential is also on a boundary. On each open cell use one-sided smooth extensions and bound the second derivative by repeated product rules.

For the child potential use the larger endpoint value, $1/q$ and zero as bounds on orders zero, one and two, since the slopes of $G$ are checked to be at most one in magnitude. For each $w$ factor use the larger endpoint value, $2\pi/3^j$ and $2\pi^2/9^j$. All operations on these bounds round upward on a scale of $10^7$.

At each endpoint $z_i$ add the larger adjacent allowance $\sup|F_y''|/(8M'^2)$ to the upper value. Call the result $X_i(y)$. For linear interpolation weights $b_i$ at $x$ on that cell we have

$$\frac{F_y(x)}{G(x)}\leq\sum_i \omega_i\frac{X_i(y)}{G(z_i)},\qquad
\omega_i=\frac{b_iG(z_i)}{G(x)},\qquad\sum_i\omega_i=1.\tag{12}$$

The weights are independent of the output $y$. Minkowski reduces (11) to the corrected endpoints.

### Computing the simple tests

`grid.py` and `regular.py` generate the three rows of Section 12 on meshes 128, 24 and 40. The parent values are the upward rounding of $1-\lambda\min(x,1-x)^2$ at the knots. The pairs of $\lambda$ for the two alphabets are $(0.203,0.235)$ in the first two rows and $(0.201,0.237)$ in the third. For (4) the meshes are 128 and 64 with values in `knots.json`. Both group convolutions use full cyclic shifts modulo $q$. The $3/2$ powers of integer sums $s$ are bounded above by $\lfloor\sqrt{s^3}\rfloor+1$.

<!-- page -->

## 14   Recording three continuations

Consider one of the nine remaining slopes $v$, with $h=8$ and $q=6561$. Fix an initial prefix of depth $i_0$ and low slope digits through depth $i_0-e_0\geq8$, determining $r=v_3(t-1)<i_0-e_0$. Cube the continuation sum to depth $d'$ with $8\mid(d'-i_0)$. This gives three descendants with a common slope. A path specifies each fresh block of slope digits and all three appended inputs.

The three current input prefixes agree modulo $3^{i_0}$. Their coefficients of $\sigma$ in Section 11 therefore agree modulo $q$. As $\sigma$ varies, the three rotations $j_1,j_2,j_3$ translate together, with fixed differences for this one step.

### The record for anchor $i$

Take the other two indices $k,l$ in a fixed order and put $a_i=j_k-j_i$, $b_i=j_l-j_i$ modulo $q$. At each step use the following conditional probability laws.

| Recorded data | Law | Information used |
|---|---|---|
| $(j_i,a_i,b_i)$ | $\Pi_{x_i}$ | Current anchor state |
| Input $c'_i$ | $\pi_{x_i,j_i}$ | Anchor state and rotation |
| Two labels $\lambda_k,\lambda_l$ | $\rho_{j_k},\rho_{j_l}$ | Respective rotations |

For a child with output $y$ and input $c'$ the label is the **integer** $y-c'$. Its probability depends on the rotation and the fixed class data. Generate the steps in order. The anchor rotation recovers $\sigma$ and hence the new slope prefix. The input updates the anchor. The total probability of all records, including inconsistent ones, is one. Write $B_i$ for the product of these probabilities along a path.

### Multiplicity

A realizable record recovers the slope through depth $d'-e_0$. Extend it arbitrarily. For either nonanchor, add the recorded differences $3^j(y-c')$ over step depths $j$ to the known initial output minus input. This determines $(t-1)A_{d'}\bmod3^{d'}$ even with signed inputs. The extension of $t$ is immaterial by the input valuation. There are at most $3^r$ possibilities for the input residue. Its first differing group distinguishes any two words. Hence

$$\sum_{\mathrm{paths}} B_i\leq3^{2r}.\tag{13}$$

<!-- page -->

## 15   A sufficient local inequality

Let $m\geq9$ be a parameter of the class. Set

$$p=1+\frac{1}{3m},\qquad s=\frac{1}{9m},\qquad
\gamma=\frac{p}{1+s}=\frac{9m+3}{9m+1}.$$

Thus $p-3s=1$. For base $L=U$ or $T$ and a parent state $x$, choose positive upper bounds $u_x(j,c')\geq p(c')F_y(x)/(G(x)L^8)$ on supported inputs. Here $p(c')$ is the input weight. With positive label probabilities on the support, put

$$d_x(j,c')=u_x(j,c')\rho_j(y-c')^{-2s/p},\qquad
f_x(j)=\left(\sum_{c'}d_x(j,c')^\gamma\right)^{1/\gamma}.$$

Take $\pi_{x,j}(c')=d_x(j,c')^\gamma/f_x(j)^\gamma$. Then $\sum_{c'}d_x(j,c')^p\pi_{x,j}(c')^{-s}=f_x(j)^p$. We seek a joint law on the three rotations such that, for every triple of states and any fixed rotation differences,

$$q^{-p}\sum_{\sigma\bmod q}\quad\prod_{i=1}^3
\frac{f_{x_i}(j_i)^p}{\Pi_{x_i}(j_i,a_i,b_i)^s}\leq1.\tag{14}$$

### Why the test suffices

For a path let $D_*$ be the product over steps of $q^{-1}\prod_i u_{x_i}(j_i,c'_i)$. Only one $q^{-1}$ appears for the common slope refresh. In $D_*^p/(B_1B_2B_3)^s$ every label probability occurs twice in the denominator. This converts $u^p$ into $d^p$. Sum the new inputs and then $\sigma$ to obtain the left side of (14) at the last step. Repeating backwards gives a total at most one.

Apply Hölder with powers $p,p/s,p/s,p/s$ and use (13). We get

$$\sum D_*\leq\left(\sum\frac{D_*^p}{(B_1B_2B_3)^s}\right)^{1/p}
\prod_i\left(\sum B_i\right)^{s/p}\leq3^{2r(p-1)/p}.\tag{15}$$

Telescoping the potentials bounds the conditional third moment of the continuation by $(\max G/\min G)^3 L^{3(d'-i_0)}$ times the left side of (15).

<!-- page -->

## 16   A joint law for all three rotations

At mesh endpoints use $u_x(j,c')=p(c')X_x(y)/(G(x)L^8)$, indexing the corrected values by the endpoint. Put $H_x(j)=f_x(j)^{3/2}/\sqrt{q}$. Form the correlations

$$M_{xz}(a)=\sum_j H_x(j)H_z(j+a),\qquad M_{zx}(-a)=M_{xz}(a).$$

Take positive arrays $C_x(a)$, $D(a)=D(-a)$ and $A_x(a)$ with

$$C_x(a)C_z(-a)\geq M_{xz}(a)^2,\qquad A_x(a)^2D(a)\geq C_x(a)^{3m}.\tag{16}$$

The first constraint permits assigning different costs to the two ends of the same pair. Let $\psi$ be any common positive function on rotations. Use the mass

$$P_x(j,a,b)=H_x(j)^2 A_x(a) A_x(b) D(b-a)
\frac{\sqrt{\psi(j+a)\psi(j+b)}}{\psi(j)}.\tag{17}$$

Suppose for each $x$ the sum of (17) over all triples is at most one. Add any missing mass uniformly to obtain $\Pi_x$.

### Cancellation of the rotation factors

Multiply (17) for the three anchors at a fixed rotation triple. Every value of $\psi$ occurs twice to power $1/2$ and once to power $-1$. For each pair of rotations at difference $a$, two anchors supply the factors $A_x(a),A_z(-a)$, while the opposite anchor supplies $D(a)$. Their product is at least $M_{xz}(a)^{3m}$ by (16).

In (14) use these bounds with $p-3s=1$ and $3ms=1/3$. Its left side is at most

$$\frac{\sum_\sigma\prod_i H_{x_i}(j_i)^{2/3}}
{\left(\prod_{i<k}M_{x_i x_k}(j_k-j_i)\right)^{1/3}}\leq1.$$

The inequality is Hölder applied to the three pair products. As $\sigma$ varies, each rotation visits every residue once. Thus each pair sum is exactly the stated correlation.

For example, take $a=j_2-j_1$. The entries from the three copies of (17) for this edge and for the tilt at the first rotation are as follows.

| Factor | Anchor 1 | Anchor 2 | Anchor 3 |
|---|---|---|---|
| Pair $1,2$ | $A_{x_1}(a)$ | $A_{x_2}(-a)$ | $D(a)$ |
| Power of $\psi(j_1)$ | $-1$ | $1/2$ | $1/2$ |

> The factor involving $\psi$ changes the mass paid at one anchor without changing the product for a realizable triple. This permits one joint law for the anchor rotation and the two differences.

<!-- page -->

## 16.1   Interpolation and a test for the total mass

For $x$ between two endpoints take $u_x$ and $\Pi_x$ to be the respective mixtures using exactly the weights $\omega_i$ of (12). The input law $\pi_{x,j}$ is formed anew from $u_x$. A single family $\rho_j$ is used at all endpoints, so Minkowski gives $f_x(j)\leq\sum_i\omega_i f_{z_i}(j)$.

The function $(a,b)\mapsto a^p b^{-s}$ is increasing in $a$ and jointly convex on positive arguments. Indeed the two diagonal entries of the Hessian are positive and the determinant is $ps(p-1-s)a^{2p-2}b^{-2s-2}\geq0$. Thus each factor of the product in (14) is bounded by the mixture of its endpoint factors. Expand independently for the three states. The differences are fixed and the interpolation weights do not depend on $\sigma$, so (14) follows for all states.

### Reducing the mass to correlations

At one endpoint $x$ define

$$B_x(a)=\sum_j H_x(j)^2\frac{\psi(j+a)}{\psi(j)}.$$

AM–GM on the square root in (17), followed by exchange of $a,b$ in one half of the sum, gives

$$\sum_{j,a,b}P_x(j,a,b)\leq
\sum_a A_x(a) B_x(a)\sum_b A_x(b)D(b-a).\tag{18}$$

Symmetry of $D$ makes the two halves equal. The right side can be computed using just two cyclic correlations per endpoint.

### Reference base

The checks use $L_0=2.69$. If $L_0$ is changed to $L$, put $r_0=L_0/L$. Then $H$ scales by $r_0^{12}$ and $M$ by $r_0^{24}$. Scale $C$ by $r_0^{24}$ and both $A,D$ by $r_0^{24m}$, keeping $\psi$ fixed. This preserves (16). The right side of (18) scales by $r_0^{24(3m+1)}$. For a certified upper bound $S$ at $L_0$ we therefore need only

$$L_0 S^{1/(24(3m+1))}\leq L.\tag{19}$$

<!-- page -->

## 17   From labels to the endpoint vectors

For each of the nine normalized slopes use the same $v$ for all steps. The input is $c'=a'+81b'$ and the output $y$ is unsigned. For a prescribed rotation $j$ the integer difference satisfies

$$\lambda=y-c',\qquad \lambda\equiv j+(v-1)c'\pmod q.$$

Thus the low residue $a'\bmod m_0$, where $m_0=q/\gcd(q,v-1)\in\{1,3,9\}$, and the integer label determine $j$. Conversely $j,\lambda$ determine this low residue on the support.

### One probability for each label

Put $d=9m+1$ so $\gamma=(d+2)/d$. For each endpoint $x$, group the values

$$\left(p_{a'}p_{b'}X_x(y)\right)^\gamma$$

by $(j,\lambda)$, using weights 1 on $C_4$ for the $R$ alphabet. Call the resulting upper sums $Z_x(j,\lambda)$. The program rounds $X^\gamma$ upward on scale $10^6$ and $p_{a'}^\gamma,p_{b'}^\gamma$ on scale $10^7$. Shift first by $-81b'$ and then by $-a'$, grouping the latter by its residue modulo $m_0$. Round upward to scale $10^6$ after each sum. Both shifts are on the integer line. The array offset is $3280=40\cdot82$.

For each rotation choose $\rho_j(\lambda)$ proportional to $\sum_x Z_x(j,\lambda)$, over all endpoints. Zero columns have no supported inputs. Form

$$Z_x(j)=\sum_\lambda Z_x(j,\lambda)\rho_j(\lambda)^{-2/d},$$

rounding the last factor upward to scale $10^6$. Since $2s\gamma/p=2/d$, the scaled integer vector

$$E_x(j)=\left\lceil\frac{10^8 Z_x(j)^{d/(2(3m+1))}}
{\sqrt{q}\,(G(x)L_0^8)^{3/2}}\right\rceil$$

dominates $10^8 H_x(j)$ at the reference base. The labels may be unlikely. Their inverse probabilities enter only through the small power $2/d$. Integer power comparisons certify each root rounding.

<!-- page -->

## 17.1   Directed bounds for pairs

Use $E/10^8$ in place of $H$ and round each correlation $M_{xz}(a)$ up to scale $10^9$, giving $\widehat{M}_{xz}(a)$. Initialize $C_x(a)=\max_z\widehat{M}_{xz}(a)$. To distribute the cost in (16) perform the simultaneous update

$$C'_x(a)=\frac{1}{2}\left(C_x(a)+\max_z
\frac{\widehat{M}_{xz}(a)^2}{C_z(-a)}\right).$$

For each pair this preserves the product constraint by AM–GM. Round both the quotient and the average upward at scale $10^9$. Use five updates for $v=1$ and one elsewhere. Check (16) directly for every ordered endpoint pair and shift after these updates.

Take $D(a)$ to be $(\max_{x,z}\widehat{M}_{xz}(a))^m$ rounded up at scale $10^{12}$. It is even. Round $\sqrt{C_x(a)^{3m}/D(a)}$ upward at the same scale for $A_x(a)$. Finally take

$$\psi(j)=1+\left\lfloor\sqrt{\sum_x E_x(j)^2}\right\rfloor.$$

This is positive and independent of the anchor. In $B_x(a)$ use $\lceil E_x(j)^2/\psi(j)\rceil\psi(j+a)$ divided by $10^{16}$. The inner sum in (18) is the correlation $\sum_t D(t)A_x(t+a)$. These bounds give a numerator for (18) over $10^{52}$.

### Exact cyclic correlations

All sequences in these correlations are nonnegative integers after scaling. Reverse the first argument modulo $q$, pack both into integers in radix $2^{64}$ or $2^{128}$ and multiply. Fold the coefficients at indices differing by $q$. Before multiplication the program checks that the product of Euclidean norms is less than the radix. By Cauchy–Schwarz this prevents carries even after folding. For the endpoint matrix a common bound on all squared norms suffices.

In `joint.py` all roots use explicit integer inequalities. Floating point supplies only starting guesses. Fixed-width additions and products have size checks. The final powers in (19) and the mass accumulation use arbitrary precision integers.

<!-- page -->

## 18   Completing the moment bounds

The table gives upper bounds in (19) at the worst endpoint for each slope. The meshes have the specified denominators, including both endpoints. The parent knots for each alphabet are in `knots.json`. Within a row the two $m$ values are for the $R$ and Fourier alphabets respectively.

| $v$ | Mesh | $m_R$ | $m_T$ | $R$ rate | Fourier rate |
|---|---|---|---|---|---|
| 1 | 72 | 11 | 9 | 2.6805358418 | 2.6831627054 |
| 2188 | 36 | 14 | 12 | 2.6791809648 | 2.6826708546 |
| 4375 | 36 | 14 | 12 | 2.6791839929 | 2.6826748113 |
| 730 | 20 | 18 | 14 | 2.6760258676 | 2.6807142632 |
| 5833 | 20 | 18 | 14 | 2.6760406662 | 2.6807334985 |
| 1459 | 20 | 18 | 14 | 2.6751983448 | 2.6799824751 |
| 5104 | 20 | 18 | 14 | 2.6751888444 | 2.6799682713 |
| 2917 | 20 | 18 | 14 | 2.6746906130 | 2.6792216960 |
| 3646 | 20 | 18 | 14 | 2.6747014563 | 2.6792375908 |

### Paying for a common prefix

After the sign choice take $r=\min(d,v_3(t-1))$, with $r=d$ for $t\equiv1\bmod3^d$. This stratum has measure $O(3^{-r})$. Put

$$i_0=8\left\lceil\frac{\max(8,r+1)+e_0}{8}\right\rceil,\qquad d'=8\lfloor d/8\rfloor.$$

If $i_0\leq d$, condition on $i_0-e_0$ low slope digits. They fix the class, $r$ and the weights of all initial prefixes. For each such prefix use (15), take cube roots and apply conditional Minkowski. Section 11 pays for $i_0=r+O(1)$ initial digits and at most one final group. The third norm on this fiber is

$$\ll L^d(3.52/L)^r3^{2r(p-1)/(3p)}.$$

If $i_0>d$, the bound follows directly from $3.52^d$ since $d-r=O(1)$. Cube and sum over strata. Their geometric ratio is at most $3^{-1+2/28}(3.52/U)^3<1$ since $m\geq9$. Including all classes, valuations and the zero groups of Section 10 proves (3).

<!-- page -->

## 19   Verification and prior work

Run the following commands from the root of the accompanying repository. The first requires only Python. The second also uses NumPy.

`python -B counting/verify.py`

`python -B counting/verify.py --full`

Both commands check the tree polynomial, the periodic inequality on a continuum, coverage of the slope classes, the 26 comparisons from `records.txt` and the final exponents. The second command rebuilds all endpoint and correlation computations, comparing each maximum and auxiliary record with the supplied data.

For $\log x$ with $1\leq x\leq4$, set $t=(x-1)/(x+1)$. We sum $2\sum_{j=0}^{63} t^{2j+1}/(2j+1)$ with remainder bounded by $2t^{129}/(129(1-t^2))$. Taking ratios of these intervals with the one for $\log3$ certifies all logarithmic comparisons.

For a further check, `counting/crosscheck.py` sums directly over the inputs at selected rotations and tests interior points of the mesh. The programs check finite inequalities. The use of those inequalities in the infinite argument and the external theorem in Section 8.1 require mathematical review.

### Sources and attribution

**[1]** Per Ullberg (lead), Mika and Nyx (AI), Counting powers of two with missing ternary digits, research draft, 3 December 2026. We use their moment method and construction with three paths.

[Versioned paper and computation for the original method](https://github.com/hmzakat-byte/erdos-406-research/tree/bea86bbbffd70a8f499f5c34ff2cd1e1efa949e3/counting)

**[2]** Jorge Camarero Vera (research direction and supervision), Counting missing ternary digits of scaled powers of two on intervals, Result IX, 2026. The interval argument, including the normalization of the low target and the two separate counts, is adapted from this work under CC BY 4.0. Changes include translations, new weights, the joint probabilities (17), and new calculations.

[Result IX with verification materials and AI disclosure](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/009-interval-counts)

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)

**[3]** Bondareva, Luchin and Salikhov, Chebyshevskii Sbornik 19 (2018), no. 1, 15–25. Theorem 1 on p. 18 supplies the logarithmic estimate.

[Article and original text at Math-Net.Ru](https://www.mathnet.ru/eng/cheb619)
