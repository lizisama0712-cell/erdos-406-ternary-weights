# Ternary digits on progressions of arbitrary step

**Research note X**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Let $n_j=n_0+dj$ for $0\leq j<M$ be a progression of nonnegative integers with $d\ne0$. At each position in an ordinary ternary expansion, count from the units digit and ignore leading zeros.

> **Theorem A.** For any integers $m\ne0$ and $c$, at most $O(M^{0.542})$ of the positive values $|m2^{n_j}+c|$, counted by index, omit at least one digit. The constant is absolute. The step can have any size or divisibility by three.

In particular this applies to powers of two omitting 2, as in Erdős problem 406. The exponent is in the number of terms. Merely using an interval containing the progression would introduce a dependence on $|d|$.

> **Theorem B.** Prescribe any two allowed trits at each position, using the same prescriptions for all indices. At most $O(M^{0.558})$ indices give a positive value satisfying every prescription. If the gap between the two allowed trits is constant, the exponent is $0.542$.

Section 31 also allows the missing digit to be chosen afresh on a small multiple of $\log M$ consecutive pieces, with exponent $0.542$.

The smaller allowed trit may change freely even with a constant gap. Both the sequence of pairs and the integers in the theorems may vary with $M$. Section 1 gives a common generalization to integer geometric sequences with varying numerator and denominator.

### Method and scope

The proof completes a linear sum in one group of digits. The slopes for all following groups agree to a useful precision. Averaging the still available low digits then yields a moment with a prescribed prefix. We prove that estimate using the moment method of Note IX [3].

**Partial result.** Neither count proves finiteness. The text, reasoning and verification programs are AI-generated and unrefereed.

<!-- page -->

## 1   A geometric sequence

For integers $a,b$ with $3\nmid ab$ and $|a|\ne|b|$, replace $2^{n_j}$ in Theorems A and B by

$$a^j b^{M-1-j}.\tag{1}$$

We prove both conclusions with absolute constants for this sequence. Reversing an exponent progression if necessary, take $a=2^{|d|}$, $b=1$ and include the smallest power in $m$ to recover the original statements.

The unequal absolute values exclude constant magnitudes. The condition at 3 is useful too. For $a=3$, $b=1$, $m=1$ and $c=0$, every value has a single 1 in ternary.

### A local question

Write $\mathbb Z_3$ for the 3-adic integers, $v_3$ for the 3-adic valuation, and call a 3-adic integer a unit if its residue modulo three is nonzero. For a unit $X$, a translation $b_0\in\mathbb Z_3$, and $g\in1+3\mathbb Z_3$ with $g\ne1$, consider

$$Y(n)=Xg^n+b_0,\qquad e=v_3(g-1).$$

A trit of such a number is read from its least nonnegative residue to sufficient precision. Positions start at zero. All bounds below are uniform in the three parameters, including unbounded $e$.

Suppose an interval consists of $M\geq2$ integer indices. Absorb the initial power into $X$ and set

$$0\leq n<M,\qquad L=\lceil\log_3 M\rceil,\quad Q=3^L,\quad R=e+L.$$

The lowest $e$ trits of $Y(n)$ are constant. Our first test uses the next $L$ trits. A second test will apply at a height that depends on $e$. Moving it away from the end of the first test is especially useful when $e$ is large.

<!-- page -->

## 2   Two windows

Let $s,\eta,\beta$ be given by the following table. The fixed row requires the same gap at all tested positions. The general row allows arbitrary pairs.

| Row | $s$ | $\eta$ | $\beta$ | Uniform exponent |
|---|---|---|---|---|
| Fixed | $0.240961$ | $0.18$ | $0.520$ | $0.542$ |
| General | $0.198$ | $0.08$ | $0.450$ | $0.558$ |

If $e\leq\eta L$, take

$$H=\lfloor sL\rfloor,\qquad p=\lfloor(R-H)/2\rfloor.$$

Otherwise take

$$p=\lfloor\min(L/2,R/(2+\beta))\rfloor,\qquad H=\lfloor\beta p\rfloor.$$

Put $D=R-2p$ and $J=2(R-p)=R+D$. In both rows $2p\leq L$, $H\leq D$ and $H<p$ for sufficiently large $L$. The only point requiring care with floors in the first choice is $H\geq e$, which follows from $s>\eta$ and integrality of $e$.

> **Theorem C.** The number of indices for which $Y(n)$ satisfies prescribed pairs at all positions in $[e,R)$ and $[J-H,J)$ is $O(2^L(2/3)^H)$.

Both windows are within $[0,2R)$ and they are disjoint. When $H=0$ only the first window is used. Bounded $L$ is harmless in all estimates.

For $\alpha=\log_3 2$ and $\kappa=1-\alpha$, this gives an exponent $\alpha-\kappa s$ in the first case. In the second case, with $\zeta=e/L$, it gives

$$f_\beta(\zeta)=\alpha-\kappa\beta\min(1/2,(1+\zeta)/(2+\beta)).\tag{2}$$

The numerical comparisons leading to the last column are in Section 15.

<!-- page -->

## 3   From local tests to ordinary expansions

Assume Theorem C. For (1) split the indices by the sign $\sigma=\pm1$ of $m a^j b^{M-1-j}+c$, discarding zeros. Put

$$k=v_3(m),\qquad u=\sigma m/3^k,\qquad b_0=\lfloor\sigma c/3^k\rfloor.$$

On this sign class the nonnegative integer

$$W(j)=u a^j b^{M-1-j}+b_0$$

is the absolute value in question divided by $3^k$ and rounded down. Thus any genuine trits of $W(j)$ are genuine trits of that value shifted by $k$. There is no divisibility requirement on $c$.

Split $j$ by parity, writing $j=\epsilon+2n$. On each whole parity interval use $X=u a^\epsilon b^{M-1-\epsilon}$ and $g=(a/b)^2$. These give the orbit of Section 1. The sign class is just a restriction on the indices ultimately counted. Put $B=\max(|a|,|b|)\geq2$. Then

$$1\leq e=v_3(a^2-b^2)\leq 2\log_3 B.$$

### Short words

Use $L=\lceil\log_3 M\rceil$ for the original length and discard indices on this sign class with $W(j)<3^{2(e+L)}$. For any two such indices at distance $l>0$,

$$B^{l-1}\leq B^l-(B-1)^l\leq |a^l-b^l|\leq |W(j+l)-W(j)|<3^{2(e+L)}.$$

The penultimate inequality follows by taking out the common nonzero integer factor. Their total number is $O(1+L)$ uniformly in the bases.

Each remaining word covers both windows for its parity interval, using that interval's own length. Lengths zero and one cost at most one each. Apply the general row for Theorem B, or the fixed row if applicable. For Theorem A sum over the three choices of a missing digit, each of constant gap. This proves both claims given Theorem C.

<!-- page -->

## 4   Notation for the digit sums

Use $\mathrm e(x)=\exp(2\pi i x)$, $w(x)=2|\cos(\pi x)|$. A list $\mathcal A=(a_0,\ldots,a_{j-1})$ gives the gaps between pairs of digits, in order from low to high. Each entry is 1 or 2. The smaller digits contribute a translation. Define

$$C(\mathcal A)=\left\{\sum_{k=0}^{j-1}3^k a_k d_k:\ d_k\in\{0,1\}\right\},$$

$$P_{\mathcal A}(x)=\prod_{i=1}^j w(a_{j-i}x/3^i)
=\left|\sum_{y\in C(\mathcal A)}\mathrm e(xy/3^j)\right|.$$

The product reads the gaps in reverse order. Write $W_{\mathcal A}(x)=P_{\mathcal A}(3^j x)$. We use subscripts giving just the length when the lists are specified by the construction. An empty list gives one word of value zero and empty products are one.

For two lists of length $j$ write

$$T_j(t)=\sup_{\xi\in\mathbb R}\sum_{x\in C(\mathcal X)}
                    P_{\mathcal Y}(\xi+tx).$$

The slope is a unit modulo $3^j$. A 3-adic input to a periodic function of period $3^j$ indicates any integral representative at that precision. In particular this convention does not involve a real embedding of $\mathbb Z_3$.

### Slope measures

Use probability measure on the units, compatible under reduction, for $\mathbb E^\times$ and the corresponding $L^a$ norms. Other finite averages are uniform unless specified. A vector indexed by residues has a counting $\ell^a$ norm. In an expression with several $T_j$ the lists may differ between factors, and each sees the reduction of the same slope. At length zero the sum is one.

<!-- page -->

## 5   The estimates needed

For a unit $z$ and $1\leq e\leq d$, let

$$R_{d,e}(z,t)=\sum_{y\in z+3^e C(\mathcal B)}P_{\mathcal D}(ty),$$

with input length $d-e$ and output length $d$. In the fixed row of the estimates below we use the all-ones lists. Lists of any constant gap on each side reduce to these by multiplying slopes by units and rescaling $z$. For example if the two gaps are $a,b$, the new slope for $R_{d,e}$ is $abt$ and the new translation is $z/a$.

> **Moment estimates.** For $P=1.601$ the uniform bounds are $\|R_{d,e}(z,\cdot)\|_3\ll P^e U^{d-e}$ and $\|T_j\|_3\ll T^j$. In the general row also $\|T_j\|_4\ll V^j$.

| Row | $U$ | $T$ | $V$ | $A$ |
|---|---|---|---|---|
| Fixed | $2.593261$ | $2.62198$ | unused | $3.2$ |
| General | $2.693$ | $2.776$ | $2.821$ | $3.265$ |

### A bound on a tree

At each step from a state $x\in[0,1)$ keep up to two distinct children $(x+k)/3$, $k=0,1,2$. At depth $i$ weight each child $y$ by $w(b_i y)$ with the same gap $b_i$ throughout this level. The sum of products along paths of length $j$ is $O(A^j)$, uniformly in the initial state. For constant gap 2 one may multiply the state by 2 modulo one at each level. The children still have distinct labels.

We first derive the two-window estimate from these inputs. Sections 16–29 prove the estimates, using the calculations of Note IX in the fixed row. The general row has a separate three-trit computation.

<!-- page -->

## 6   Indexing the low window

For $n\ne n'$ the binomial theorem gives

$$v_3(Y(n)-Y(n'))=e+v_3(n-n').$$

Indeed cubing a principal unit raises the valuation of its difference from 1 by one, raising to a power prime to three leaves it unchanged, and inversion preserves it. Thus the $Q$ indices modulo $Q$ give all residues of $Y$ modulo $3^R$ in the required class modulo $3^e$. Every low pattern determines exactly one index modulo $Q$.

Fix the digits in positions $[e,D)$. The remaining two groups $[D,D+p)$ and $[R-p,R)$ have length $p$ each. Let $x\in C(\mathcal X)$ and $y\in C(\mathcal Y)$ be the respective choices after subtracting their smaller allowed digits. The required class of $Y(n)-b_0$ is

$$z_x+3^{R-p}y,\qquad z_x=z+3^D x,\qquad z\equiv X\bmod3^e.$$

In constructing $z$, set both groups to their smaller digits and use the prescribed pattern below them. Subtract $b_0$ from that residue of $Y$.

Let $A(x)\in[0,Q)$ be the unique index with $Xg^{A(x)}\equiv z_x\bmod3^R$. Put $q=3^p$ and define

$$w_0=(g^{3^{L-p}}-1)/3^{R-p},\qquad
a_x(y)=[(w_0 z_x)^{-1}y]_q,$$

where brackets give the least nonnegative representative. The valuation formula makes $w_0$ a unit. The required index is

$$n\equiv A(x)+3^{L-p}a_x(y)\pmod Q.\tag{3}$$

In particular the multiplier used for the second group is allowed to depend on the first.

<!-- page -->

## 7   A linear phase at full precision

To check (3) use the stronger congruence

$$g^{3^{L-p}a_x(y)}\equiv1+3^{R-p} w_0 a_x(y)\pmod{3^J}.\tag{4}$$

All nonlinear terms vanish since $J=2(R-p)$. Reduction modulo $3^R$ and multiplication by $Xg^{A(x)}$ now give (3).

The integer on the right of (3) is between zero and $2Q-1$. Thus the actual index is that integer minus $c'Q$ for some $c'\in\{0,1\}$. To upper bound a sum with nonnegative weights, sum over all pairs $(x,y)$ at each of the two wrap choices. Define

$$Z=Xg^{-c'Q}g^{A(x)+3^{L-p}a_x(y)}+b_0.$$

All these values make sense even when an enlarged index is negative. Write $\lambda_J(Z)=[Z]_{3^J}/3^J$. For each integer frequency $\nu$, equation (4) gives

$$\mathrm e(\nu\lambda_J(Z))
=\chi_x\,\mathrm e\bigl(\alpha_x a_x(y)/3^{R-p}\bigr),\qquad |\chi_x|=1,$$

$$\alpha_x=\nu Xg^{-c'Q}g^{A(x)}w_0
\equiv \alpha_0+3^D\nu w_0 x\pmod{3^{R-p}},\qquad \alpha_0=\nu w_0 z.$$

Here $g^{-c'Q}\equiv1\bmod3^R$ and the congruence defining $A(x)$ suffices for the second line.

The term depending on $x$ in $\alpha_x$ can be read modulo $q$ after removing $3^D$. In the term $\alpha_0 a_x(y)$, the choice of representative of $a_x(y)$ can still affect the phase. We next complete the sum before making a modular substitution.

<!-- page -->

## 8   Completing the second group

For $0\leq a<q$ write the discrete Fourier expansion

$$\mathrm e(\alpha_0 a/3^{R-p})=\sum_{j\bmod q} d_j\mathrm e(ja/q),
\qquad \sum_{j\bmod q}|d_j|\ll 1+p.$$

Indeed for any real $\xi$, the corresponding coefficient of $\mathrm e(\xi a)$ is bounded by $\min(1,(2q\|\xi-j/q\|)^{-1})$, by summing a geometric progression. Here $\|\cdot\|$ is distance to the nearest integer. Ordering the grid points by distance gives a harmonic sum of size $O(1+\log q)$.

For each new frequency we can use $a_x(y)\equiv y/(w_0z_x)\bmod q$. The sum over $y$ is now a digit product. Taking absolute values gives

$$|\mathbb E_{x,y}\mathrm e(\nu\lambda_J(Z))|
\leq 4^{-p}\sum_j|d_j|\sum_{x\in C(\mathcal X)}P_{\mathcal Y}(\tau_x),\qquad
\tau_x=\frac{j+\nu w_0 x}{w_0(z+3^D x)}.\tag{5}$$

The expression for $\tau_x$ is taken in $\mathbb Z_3$. Suppose $v=v_3(\nu)<H$ and put

$$u=\nu/3^v,\qquad h=H-v,\qquad n=p-v.$$

During the frequency calculation $n$ denotes this length. The exact difference from the value at zero is

$$\phi(x)=\frac{\tau_x-\tau_0}{3^v}
=\frac{x(uz-3^{D-v}j/w_0)}{z(z+3^D x)}.$$

The numerator coefficient is a unit. Its reduction modulo $3^h$ is independent of the completed frequency $j$, since $D\geq H$.

<!-- page -->

## 9   Several blocks with one slope

Subtracting two values of $\phi$ gives, for $i\geq0$ and a block $c$ of fresh trits,

$$\phi(x+3^i c)-\phi(x)=
3^i c\,\frac{uz-3^{D-v}j/w_0}{(z+3^D x)(z+3^D(x+3^i c))}
\equiv3^i c\,u/z\pmod{3^{i+h}}.\tag{6}$$

In particular $\phi$ preserves the first position of disagreement. In (5) the first $v$ factors of $P_{\mathcal Y}$ cost at most $2^v$. The remaining factors use the lowest $n$ letters of $\mathcal Y$ at argument $\tau_0/3^v+\phi(x)$, using integer representatives at sufficient precision. They depend only on $x\bmod3^n$. Each such input has $2^v$ lifts.

After fixing $i$ trits of the reduced input, the next $a\leq h$ factors have an argument obtained by dividing the previous argument by $3^i$ and adding $(u/z)c$ modulo $3^a$, by (6). The former term is a real offset. Hence the sum over this block costs at most $T_a(u/z)$. Its input list is the next $a$ letters of $\mathcal X$ from the low end. Its output list comprises the corresponding $a$ letters from the high end of the remaining output, in the product order of Section 4.

A final part of length $r$ can be bounded by $O(A^r)$ by Section 5. Even a real offset gives a tree of children of the specified form, by retaining the fractional part of the initial argument. Sum from the last block to the first. For $n=j_1+\cdots+j_b+r$ with $j_i\leq h$, this proves

$$|\mathbb E_{x,y}\mathrm e(\nu\lambda_J(Z))|
\ll (1+p)4^{-n}A^r\prod_{i=1}^b T_{j_i}(u/z).\tag{7}$$

The two factors $2^v$ have changed $4^{-p}$ into $4^{-n}$.

<!-- page -->

## 10   The high test by intervals on a circle

Let $\mathcal D$ be the gap list in the high window and $\mathcal V$ the set of actual allowed words there. Put $q_0=3^H$. The high test asks that $\lambda_J(Z)$ lie in one of the intervals $[a/q_0,(a+1)/q_0)$ for $a\in\mathcal V$. Assume $H>0$ and define

$$D_0(x)=\max(0,1-q_0\|x\|),$$

$$B(x)=\sum_{a\in\mathcal V}
  \bigl(D_0(x-a/q_0)+D_0(x-(a+1)/q_0)\bigr).$$

The two tents of an interval add to one throughout the interval. All other contributions are nonnegative. The Fourier coefficients of $D_0$ are

$$\widehat D_0(\nu)=q_0^{-1}
\left(\frac{\sin(\pi\nu/q_0)}{\pi\nu/q_0}\right)^2,$$

with the continuous value at zero, by convolving two intervals. They are nonnegative and absolutely summable. Since $D_0$ sampled at multiples of $1/q_0$ equals one at zero and vanishes elsewhere on the grid,

$$\sum_{\nu\equiv j\bmod q_0}\widehat D_0(\nu)=1/q_0.$$

This follows by taking the discrete transform of those samples.

### Grouping by residue

We have $\widehat B(0)=2(2/3)^H$, with all other multiples of $q_0$ absent. The translation by the smaller digits changes a phase only. Thus

$$|\widehat B(\nu)|\leq 2\widehat D_0(\nu)P_{\mathcal D}(\nu).$$

The right side of (7) uses just $u\bmod3^h$. This is why the infinite series can be estimated by one complete finite average at each valuation.

<!-- page -->

## 11   The frequency layers

If $v_3(\nu)=v<H$, then $P_{\mathcal D}(\nu)=2^v P_h(u)$, where the last product uses the lowest $h$ letters of $\mathcal D$. By Sections 9 and 10 the absolute contribution of this layer to $\mathbb E_{x,y} B(\lambda_J(Z))$ is at most a constant times

$$(1+p)(2/3)^v\,4^{-n} A^r
\mathbb E^\times_u\left[P_h(u)\prod_{i=1}^b T_{j_i}(u/z)\right].\tag{8}$$

For example, summing $\widehat D_0$ over each residue and taking out $2^v$ gives $2^v3^{-H}$ times the sum over unit $u\bmod3^h$. Replacing that sum by at most $3^h$ times the unit average gives $(2/3)^v$.

We seek a total of order $(2/3)^H$, allowing an average over the fixed low patterns of Section 6. The zero frequency already has this size. For every other layer divide (8) by $(2/3)^H$, which replaces $(2/3)^v$ by $(3/2)^h$. We will obtain an exponentially decreasing bound in $L$ after this division, absorbing the factor $1+p$ and the number of layers.

### Why the prefix matters

For $e\leq\eta L$ we chose the length of the first fixed part to leave enough digits to average $P_h$. On putting $t=u/z$ the other factors become independent of the chosen prefix. The product $P_h(tz)$ retains the same fixed translation $z$ throughout that unit average.

For $e>\eta L$ we instead estimate the average for each prefix separately. There the two groups of $p$ variable digits are long enough for a different use of Hölder's inequality.

<!-- page -->

## 12   Averaging over the first part

Suppose $e\leq\eta L$ and average (8) uniformly over the $2^{D-e}$ fixed patterns at positions $[e,D)$. For each pattern $t=u/z$ is a uniform unit. At each fixed $t$, since $D\geq H\geq h$, the average of $P_h(tz)$ is

$$2^{e-h}R_{h,e}(z_*,t)\quad\text{if }h>e,\qquad
P_h(tz_*)\quad\text{if }h\leq e.$$

Here $z_*$ is $z$ for the all-smaller pattern. In the first case only the digits at $[e,h)$ enter the average, as $z$ is read modulo $3^h$. Their gap list is the input list of $R_{h,e}$. Its output is the bottom $h$ letters of the high window. The two lists may be unrelated.

By Section 5 the third norm of this average is

$$\ll (U/2)^h E^{\min(e,h)},\qquad E=2P/U.$$

For $h\leq e$ use the singleton case $R_{h,h}$. The factor $2^{e-h}$ in the other case is important. The number of fixed patterns will be restored when we return to counts.

### Two translated sums

Take $j_1=h$, $j_2=l=\min(h,n-h)$ and $r=n-h-l$. Apply Hölder with three equal exponents. After dividing by $(2/3)^H$ and suppressing $O(1+p)$, the layer costs at most

$$E^{\min(e,h)}(3U/4)^h (T/4)^{n-r}(A/4)^r.\tag{9}$$

For clarity, both translated sums are evaluated at the same slope. No averaging over independent copies is involved.

<!-- page -->

## 13   The largest layer at small depth

As $v$ increases by one, $h=H-v$ and $n=p-v$ both decrease by one. When $n\leq2h$, the factors in (9) after $E^{\min(e,h)}$ are

$$(3U/4)^h(T/4)^n.$$

When $n\geq2h$ they are

$$(3UT^2/(4A^2))^h(A/4)^n.$$

The two expressions agree at $n=2h$. In both rows of the table $E>1$ and

$$3UT/16>1,\qquad 3UT^2/(16A)>1.$$

Thus (9) is largest at $v=0$.

Use base-three logarithms and put $\zeta=e/L$, $p_0=(1+\zeta-s)/2$ and $r_0=\max(0,p_0-2s)$. Apart from $O(1/L)$ for rounding, the logarithm of (9) divided by $L$ at $v=0$ is

$$\zeta\log_3 E+s\log_3(3U/4)+(p_0-r_0)\log_3(T/4)+r_0\log_3(A/4).\tag{10}$$

In the fixed row $1+\eta<5s$, so $r_0=0$. In the general row $5s<1$, so $r_0=p_0-2s$. Hence it suffices in each row to use $\zeta=0,\eta$. The two resulting upper bounds, one per row, are

$$-0.000000120965,\qquad -0.000683012741.$$

These are rounded towards zero. The first margin is small but strictly positive in absolute value. It suffices in an asymptotic count. We do not infer a useful numerical threshold for finite searches from it.

<!-- page -->

## 14   The other range of depths

Suppose $e>\eta L$. In the fixed row set $m_0=2$, $B_0=T$ and in the general row set $m_0=3$, $B_0=V$. In this section $\lambda=1.296630$.

| Row | $D_1$ | $D_2$ |
|---|---|---|
| Fixed | $(2\lambda)^{1/3}$ | $12^{1/6}$ |
| General | $2^{1/2}$ | $6^{1/4}$ |

Write $a=m_0+1$. Take $m_0-1$ blocks of length $h$, one more of length $l=\min(h,n-(m_0-1)h)$ and a final tree of length $r=n-(m_0-1)h-l$. The lengths exist since $h/n\leq H/p\leq\beta<1/(m_0-1)$.

The $L^a$ norm of the first $l$ factors of $P_h(u)$ is $O(D_2^l)$. Conditional on $u\bmod3^l$, the remaining factors have $L^{a/2}$ norm $O(D_1^{h-l})$. To see this, averaging $w(b(x+j)/3)$ to powers 2 and 4 over $j=0,1,2$ gives 2 and 6 respectively for $b=1,2$. This follows by expanding the cosines. For the fixed row the conditional first moment of the remaining factors is $O(\lambda^{h-l})$ by Note IX, Sections 15–16, with a unit rescaling for constant gap 2. Cauchy–Schwarz between moments 1 and 2, or 2 and 4, gives the indicated rates. Restriction to units at the start costs at most an absolute factor.

Remove the $m_0-1$ full sums in (8) by Hölder with exponent $a$. For the remaining $L^{a/2}$ norm condition first through depth $l$. The short sum depends only on this prefix. Another Hölder bound using two $a$-th norms now gives

$$\mathbb E^\times_u[P_h(u)\prod_i T_{j_i}(u/z)]
\ll D_1^{h-l}D_2^l B_0^{n-r}.$$

<!-- page -->

## 15   Summation and the final count

Write $x=h/n$, $y=\min(x,1-(m_0-1)x)$, $z_0=1-(m_0-1)x-y$. After division by $(2/3)^H$ the part of (8) apart from $O(1+p)$ is at most a constant times the $n$-th power of

$$(3/2)^x D_1^{x-y}D_2^y (B_0/4)^{1-z_0}(A/4)^{z_0}.\tag{11}$$

The logarithm is linear on each side of $x=1/m_0$. Check $0,1/m_0,\beta$. The largest base-three logarithm is at most $-0.000022457197$ in the fixed row and $-0.000590642512$ in the general row. As $n\geq(1-\beta)p$ and $p$ grows at least linearly with $L$, these savings absorb $1+p$ and the number of layers.

Thus in either depth range the high test has mean $O((2/3)^H)$ over all low patterns for each wrap choice. Summing over the two choices and multiplying by $2^{D-e}4^p=2^L$ proves Theorem C subject to Section 5.

### Numerical consequences

Here are strict upper bounds for the exponents, using $\alpha=\log_3 2$ and $\kappa=1-\alpha$.

| Row | $\alpha-\kappa s$ | $f_\beta(\eta)$ | $f_\beta(\beta/2)$ |
|---|---|---|---|
| Fixed | $0.541999$ | $0.541065$ | $0.534972$ |
| General | $0.557854$ | $0.557719$ | $0.547889$ |

The last column applies whenever $e\geq\beta L/2$. Formula (2) is nonincreasing. This proves the uniform exponents in Section 2. The routine `exponents` in `src/progressions.py` evaluates (10), (11) and this table with rational logarithm bounds from Note IX, Section 29.

<!-- page -->

## 16   The transfer inequality

We prove the moment estimates of Section 5. We use Note IX in the fixed row for its tree bound, its scalar mean, its estimate for $T_j$ and two tests called RA and RB. We restate the transfer argument from its Sections 13–14 with general exponents for use in both rows.

Let $k\geq1$, $q=3^k$. Let $b_n\geq0$ be summable integer-indexed weights and write $p(a)\geq\sum_{n\equiv a\bmod q} b_n$. Let $F$ be a nonnegative continuous periodic function, and $G$ a strictly positive continuous periodic function, both of period one. For $1\leq s_0\leq r_0$ the test at rate $B$ is

$$\frac{1}{q}\sum_{j=0}^{q-1}
\left(\sum_{a=0}^{q-1}[p(a)F(x_{j,a})G(x_{j,a})]^{s_0}\right)^{r_0/s_0}
\leq B^{kr_0}G(x)^{r_0},\tag{12}$$

$$x_{j,a}=(x+[j+va]_q)/q,\qquad 0\leq x\leq1,\qquad 3\nmid v.$$

### A vector of paths

From depth $i\geq k$ start with any unit integer $y$. An input $n$ moves to $y'=y+3^i n$ and depth $i+k$. Give it weight

$$b_n F(ty'/3^{i+k}).$$

Proceed for finitely many blocks, multiplying weights. The weights and outputs can change from one block to the next provided the tests share the same potential $G$ and the same block length. Sum all path masses ending at each residue modulo three to the final depth, to get a vector $Z$.

The multiplier $t$ is a uniform unit. Write $\mathcal F_i$ for its residue through depth $i$, meaning that $t$ is known modulo $3^i$.

<!-- page -->

## 17   Why the test works

If there are $l$ blocks at the same rate, then

$$\left(\mathbb E[\|Z\|_{s_0}^{r_0}\mid\mathcal F_i]\right)^{1/r_0}
\leq B^{kl}G(ty/3^i)/\min G.\tag{13}$$

For different rates use their product, each raised to the corresponding block length.

The assertion is immediate at $l=0$. For the induction step condition through depth $i+k$. All $n$ in a given residue $a\bmod q$ have the same child state $x'_a=\{ty'/3^{i+k}\}$, where braces denote fractional part. Sum their descendants by Minkowski in $L^{r_0}$ with values in $\ell^{s_0}$. The induction hypothesis bounds the norm of this group by

$$p(a)F(x'_a)B^{k(l-1)}G(x'_a)/\min G.$$

The different groups are supported on disjoint residues at depth $i+k$. Their norms therefore combine by an $\ell^{s_0}$ sum using Minkowski in $L^{r_0/s_0}$.

### The fresh rotation

Given $t_i=[t]_{3^i}$, write $t=t_i+3^i\sigma$ modulo $3^{i+k}$. Here $\sigma$ is uniform modulo $q$. Since $i\geq k$ we obtain $x'_a=x_{j,a}$ with

$$x=\{t_i y/3^i\},\qquad
j=[\lfloor t_i y/3^i\rfloor+\sigma y]_q,\qquad v=[t_i]_q.$$

The rotation $j$ is uniform because $y$ is a unit. Applying (12) proves (13).

The induction keeps the whole integer $y'$ on each path, even when many different inputs have produced the same current residue. This retains all carries. Infinite input lists follow by truncation and monotone convergence.

<!-- page -->

## 18   Input and output lists in the tests

For RA use $b_n=1$ on $C(\mathcal A)$ and zero elsewhere. For RB and RC use $b_n=|\widehat W_{\mathcal A}(n)|$, with continuous Fourier coefficients of period one. In all three tests $F=W_{\mathcal B}$, where $\mathcal A,\mathcal B$ have length $k$.

In the fixed row we can take both lists to have all gaps 1, by the rescaling in Section 5. The first two rates below are from Note IX, Section 33. The third rate is proved here.

| Test | $k$ | $s_0$ | $r_0$ | Upper rate |
|---|---|---|---|---|
| RA | 4 | $6/5$ | 6 | $2.5324074114$ |
| RB | 5 | $6/5$ | 6 | $2.6544892114$ |
| RC | 3 | $3/2$ | 9 | $2.58$ |

In the general row use $k=3$, $G=1$ and the same exponents. The following upper rates work for all 64 pairs of lists, with independent choices from block to block.

| Test | RA | RB | RC |
|---|---|---|---|
| Upper rate | $2.5667838082$ | $2.8196266847$ | $2.6111767348$ |

In each row write $L_A,L_B,L_C$ for the three rates. Then

$$\sqrt{L_A L_B}<U,\qquad L_C<U.\tag{14}$$

The need for RC arises from a fixed initial residue in the input to $R_{d,e}$. We keep the $\ell^{3/2}$ norm among those starting residues until after the $L^6$ estimates for the remaining digits. Sections 26–29 verify the finite tests.

<!-- page -->

## 19   Conditional means of products

For the rest of the prefix argument write the product at increasing denominator depths as

$$P_d(x)=\prod_{i=1}^d w(b_i x/3^i).$$

Thus $b_1,\ldots,b_d$ is the reverse of the output list. Use consecutive pieces of this sequence for shorter products. In this section $b_i$ denotes a gap. Set $\lambda=1.296630$ in the fixed case of all ones and $\lambda=4/3$ in the general case.

For any remaining sequence of $N$ gaps consider the mean

$$G_N(x)=\lambda^{-N}3^{-N}\sum_{c\bmod3^N} P_N(x+c).$$

The next gap $b$ acts on the function given by the later gaps by

$$f\mapsto \frac{1}{3\lambda}\sum_{k=0}^2 w(b(x+k)/3) f((x+k)/3).$$

These means have uniformly bounded supremum and Lipschitz constant. For the fixed case use Note IX, Sections 15–16. In the general case the sum of the three weights is at most 4, by permuting the children modulo one and using the cosine addition formula after reflection. The Lipschitz constant of the displayed average is bounded by

$$\frac{2}{3\lambda}\operatorname{Lip}(f)+\frac{4\pi}{3\lambda}\|f\|_\infty.$$

Start with the constant function one. In either case $2\lambda<U$.

### Absolute Fourier sums

For a Lipschitz function $f$ on the circle, integration by parts and Bessel's inequality bound $\sum_{m\ne0}|\widehat f(m)|$ by $(\sum_{m\ne0}(2\pi m)^{-2})^{1/2}\|f'\|_2$. In particular $G_N$ has uniformly bounded absolute Fourier sum, also after multiplication by any $W_{\mathcal A}$ of bounded length. This handles partial blocks.

<!-- page -->

## 20   Two initial estimates

First, uniformly for any gap list and unit $z$,

$$\|P_e(tz)\|_{9/2}\ll P^e,\qquad P=1.601.\tag{15}$$

Over one fresh trit the fourth moment of the weight is 6 and the sixth moment is $20+2\cos(2\pi b x)\leq22$. This follows by expanding the two powers at the children of $x$. Use the full residue average and then restrict to units at cost at most $3/2$ in the moment. Interpolating the fourth and sixth moments gives the rate $(6^3\cdot22)^{1/18}<P$.

Next fix any two lists of length $j$. Set $W_j=W_{\mathcal A}$, $P_j=P_{\mathcal B}$ and, on unit residues modulo $3^j$, define

$$\omega_{j,N}(a)=\sum_{m\equiv a\bmod3^j}|\widehat{W_j G_N}(m)|,
\qquad Y_j(a)=\omega_{j,N}(a)P_j(ta).$$

We claim

$$\left\|\|Y_j\|_{3/2}\right\|_{L^9(t)}\ll L_C^j.\tag{16}$$

### Bringing in RC

Write $j=c+3m$ with $0\leq c<3$. Factor $W_jG_N$ into $W_cG_N$ on the lowest powers of three and $m$ factors $W_3(3^{c+3i}x)$ on the subsequent blocks. Expanding their Fourier series and taking absolute values bounds each grouped coefficient by a sum of nonnegative path weights. The path frequencies have the form

$$M_0+3^c\sum_{i=0}^{m-1}27^i n_i.$$

Each path reaching $a$ is weighted also by $P_j(ta)$. The output factors of this product are read at increasing denominator depths, so they use the frequency prefix only at the current precision.

<!-- page -->

## 21   Projection and differencing

To finish (16), absorb $M_0$ and the first full block, if present, into the initial integer prefix. Its unit condition is then determined, and its depth is at least 3. Initial output factors are bounded by $2^{c+3}$. Apply (13) with RC to the remaining blocks. The initial frequencies are summed by Minkowski with their absolute coefficients, whose sum is uniformly bounded by Section 19. The case $m=0$ follows from the same boundedness directly. This proves (16).

We now estimate $R_{d,e}(z,t)$ from Section 5. Use its given input and output lists throughout. For $e\leq i\leq d$ put $N=d-i$. Then

$$\mathbb E[R_{d,e}\mid\mathcal F_i]=(2\lambda)^N F_{i,N}(t),$$

$$F_{i,N}(t)=\sum_{y\in z+3^e C_{i-e}}P_i(ty)G_N(ty/3^i).\tag{17}$$

Here $C_{i-e}$ is the set using the lowest $i-e$ input gaps. The factors of $P_i$ are the initial factors at denominator depths 1 through $i$, and $G_N$ uses the remaining ones. For each low word we have $2^N$ lifts. For each lift separately, multiplication by the chosen unit word makes the unknown high slope digits uniform. This proves (17).

### Revealing a further digit

The initial projection at $i=e$ has third norm $O((2\lambda)^{d-e}P^e)$ by (15). For $i>e$ let

$$l=\max(e,\lceil i/2\rceil),\quad r=i-l,\quad q=3^r,\quad
t=t_0+3^l\sigma\pmod{3^i},$$

where $t_0$ is uniform on the units through depth $l$ and $\sigma$ is uniform modulo $q$ independently. Define $\Delta=F_{i,N}-\mathbb E[F_{i,N}\mid\mathcal F_{i-1}]$. The difference of the actual projections is $(2\lambda)^N\Delta$.

<!-- page -->

## 22   A convolution on units

Write $y=y_0+3^l c$ in (17). This is a free upper block of length $r$ since $l\geq e$. Modulo $3^i$,

$$ty\equiv t_0y_0+3^l(\sigma y_0+t_0 c),$$

because $l\geq r$. The last $r$ factors together with $G_N$ have argument $(t_0 y_0/3^l+\sigma y_0+t_0 c)/q$ in $W_rG_N$. Thus $W_r$ is the product of $w(b_{l+j}3^{r-j}x)$ for $1\leq j\leq r$.

Expand this function in its absolutely convergent Fourier series. Grouping frequencies modulo $q$ bounds the absolute coefficient at $a$ by $\omega_{r,N}(a)$. The sum over $c$ contributes $P_r(t_0a)$ in absolute value, with the input gaps of the free upper block now specifying this digit product.

### The retained frequencies

The conditional mean in $\Delta$ averages $\sigma$ over three translates spaced by $q/3$. Subtraction keeps exactly the frequencies $k$ prime to three. For a given $y_0$ such a frequency requires $a=k/y_0\bmod q$.

On the group of units modulo $q$ define

$$X_0(u)=\sum_{y_0\equiv u\bmod q}P_l(t_0y_0),
\qquad Y_0(a)=\omega_{r,N}(a)P_r(t_0a),$$

where the first sum uses the low input words with their translation. Hence the absolute Fourier coefficients of $\Delta$ are bounded by the multiplicative convolution $X_0*Y_0$, extended by zero outside the units. The inverse additive Fourier transform takes counting $\ell^{3/2}$ to probability $L^3$ with norm at most one by interpolation between the triangle inequality and Parseval. Thus

$$\|\Delta\|_3\leq\left\|\|X_0*Y_0\|_{3/2}\right\|_{L^3(t_0)}.\tag{18}$$

<!-- page -->

## 23   One input residue at the initial depth

If $i\leq2e$, then $l=e$ and $X_0$ consists of a single mass $P_e(t_0z)$ at the residue of $z$. Apply Hölder with exponents $9/2$ and 9 to (18), then (15) and (16), obtaining

$$\|\Delta\|_3\ll P^e L_C^{i-e}.\tag{19}$$

Now suppose $i>2e$. We have $r\geq e$ and $l=r$ or $r+1$. Let $H_0$ be the kernel of reduction of unit groups from depth $r$ to depth $e$. The support of $X_0$ lies in $zH_0$. Denote by $Y_{0,a}$ the restriction of $Y_0$ to the coset labelled by the unit residue $a\bmod3^e$. The different cosets give disjoint output cosets under convolution with $X_0$.

Young's inequality on each translated copy of $H_0$ therefore gives

$$\|X_0*Y_0\|_{3/2}\leq
\|X_0\|_{6/5}\left(\sum_a\|Y_{0,a}\|_{6/5}^{3/2}\right)^{2/3}.\tag{20}$$

All sums here use counting measure. The relation $1+2/3=5/6+5/6$ gives the exponents.

### The first conditional norm

Condition on $\mathcal F_e$. By test RA the conditional sixth norm of $\|X_0\|_{6/5}$ is

$$\ll P_e(t_0 z)L_A^{r-e}.$$

Indeed the first $e$ output factors are fixed. A possible last trit when $l=r+1$ costs at most four for two choices and one weight. At depth $r$ the remaining inputs are free. For the block alignment use (13), treating a bounded remainder directly. If $e$ is smaller than the block length, first treat enough trits trivially to reach it, using the tower property.

<!-- page -->

## 24   The second conditional norm

In (20) the conditional sixth norm of the second factor is

$$\ll L_B^{r-e}
\left(\sum_a[\omega_{e,N}(a)P_e(t_0 a)]^{3/2}\right)^{2/3}.\tag{21}$$

Here $W_e$ in $\omega_{e,N}$ uses the lowest $e$ powers of three in $W_r$ from Section 22. The other $P_e$ uses the initial $e$ denominator depths of the multiplier from summing over $c$. This distinction allows arbitrary lists.

Factor $W_rG_N$ into $W_eG_N$ and the remaining product at powers starting at $3^e$. Fix any integer Fourier frequency $M_0$ of the initial factor. Further inputs stay in its residue $a\bmod3^e$, which must be a unit. The first $e$ weights from the multiplier are $P_e(t_0a)$.

Apply RB from the initial frequency $M_0$. If $e$ is smaller than a full block, absorb that first block using Minkowski and the bounded absolute Fourier sum of its frequencies. A final partial block also costs a bounded factor. Indeed with its frequency fixed, distinct previous residues remain distinct. Paths already coincident can split, with the sum of their masses bounding the resulting norm. Sum over the last frequency by Minkowski.

Summing over $M_0$ in the coset by Minkowski gives the coefficient $\omega_{e,N}(a)$. Finally use Minkowski in $L^{6/(3/2)}$ across cosets to prove (21).

### Completing the estimate

Use conditional Hölder with two sixth norms in (20). On the prefix use (15), (16) and Hölder with $9/2,9$. This gives

$$\|\Delta\|_3\ll P^e L_C^e(L_A L_B)^{r-e}.$$

By (14) and (19) we have $O(P^e U^{i-e})$ in both ranges. Restore $(2\lambda)^{d-i}$ and sum geometrically since $2\lambda<U$. This proves the assertion for $R_{d,e}$.

<!-- page -->

## 25   The supremum for general lists

The fixed estimate for $T_j$ is Note IX, equation (3). We give a separate proof in the general row. For each three-letter output list $\mathcal A$ use a cosine polynomial

$$V_{\mathcal A}(x)=\sum_{n=0}^{26}v_n\cos(2\pi n x)\geq W_{\mathcal A}(x).$$

Set $b_0=v_0$ and $b_n=b_{-n}=|v_n|/2$ for $1\leq n\leq26$, with all other weights zero. Read an output of length $j=3m$ in groups of three. At denominator depth $3i$ replace the corresponding product by $V_{\mathcal A_i}((\xi+ty)/27^i)$.

Expand before taking absolute values in the sum over the input words $y$. Every term has a phase in $\xi$ of modulus one. Thus uniformly in the shift,

$$T_j(t)\leq\sum_{n_1,\ldots,n_m}
\left(\prod_{i=1}^m b_{i,n_i}\right)
P_{\mathcal X}\left(t\sum_{i=1}^m 27^{m-i} n_i\right),\tag{22}$$

where $\mathcal X$ is the original input list and $b_{i,n}$ is the weight for $\mathcal A_i$.

### T3 and T4

For $a=3,4$ use (12) with $k=3$, $s_0=1$, $r_0=a$, $G=1$, input weights $b_n$ and output any $W_{\mathcal B}$ of length three. Write $B=T$ for $a=3$ and $B=V$ for $a=4$. In each case Sections 28–29 verify (12) at rate $B$ and $8b_0<B^3$ for every allowed list. The polynomial can be chosen separately for each norm.

<!-- page -->

## 26   Initial zero frequencies and the polynomials

Process the frequencies of (22) starting at the lowest power of 27. Since $|n_i|<27$, each initial zero block costs $8b_{i,0}$, with three weights of value two. The first nonzero frequency has valuation $f\leq2$. Remove these $f$ zeros too. The remaining input now starts with a unit of depth $3-f$.

Sum directly over the first nonzero block and absorb one more full block if needed to start (13) at depth at least three. This costs an absolute factor. Each later block uses T3 or T4, with the output factors from $P_{\mathcal X}$ in increasing denominator order. Summing the possibilities for the initial zero blocks is geometric since $\max 8b_{i,0}<B^3$. The all-zero case satisfies the same bound. This proves $\|T_j\|_a\ll B^j$. For $j$ not divisible by three, the last one or two weights and upper input choices cost at most 16.

### Polynomial data

The file `src/progressions.json` lists the coefficients scaled by $10^8$. Number a list with gaps $a_0,a_1,a_2$ by $\sum_i 2^i(a_i-1)$. Rows 0 through 7 work for T3. For T4 replace row 5 by row 8. In each row $\sum |v_n|<9$.

For the grid of denominator $16384$, check both signs of

$$V_{\mathcal A}(x)\ \pm\ \prod_{i=0}^2 2\cos(\pi a_i3^i x).$$

The second derivative in either case is bounded by $\pi^2(9\cdot52^2+8\cdot26^2)<300000$, by the frequency expansion. The linear interpolation loss is at most $300000/(8\cdot16384^2)$. After deducting this loss, the least certified value exceeds $0.000165$. Reflection covers the second half of the period for the absolute product.

<!-- page -->

## 27   Fourier inputs for three trits

To reproduce the RB and RC inputs put $d_i=3^i a_i$ for $i=0,1,2$, $B=\sum d_i$, and $\mathcal S=C(\mathcal A)-B/2$. The signed product is

$$F(x)=\prod_{i=0}^2 2\cos(\pi d_i x)=\sum_{a\in\mathcal S}\mathrm e(ax),
\qquad W_{\mathcal A}=|F|.$$

All zeros are on the grid of denominator 36. Let $s_j$ be the sign on $(j/36,(j+1)/36)$ for $0\leq j<36$, given by the parity of $\sum_i\lfloor d_i(2j+1)/72+1/2\rfloor$. Define

$$b(u)=\frac{1}{2\pi}\sum_{j=1}^{35}(s_{j-1}-s_j)\sin(2\pi u j/36),$$

$$I(0)=\frac{1}{36}\sum_j s_j,\qquad I(u)=b(u)/u\quad(u\ne0).$$

Integrating the real part of each frequency against the sign on each open interval gives $\widehat W_{\mathcal A}(n)=\sum_{a\in\mathcal S} I(a-n)$. The outer endpoint terms vanish for integer and half-integer frequencies. The coefficients are real by reflection.

### Bounding the tail

Use $n=k+27j$ with $|k|\leq13$. Sum absolute coefficients directly for $|j|\leq256$. For the tail, $b(a-n)$ depends on $j$ only modulo four. In each of the four classes,

$$\sum_{a\in\mathcal S} b(a-n)=0.$$

Indeed at each sign jump the sum of exponentials carries the factor $F(x)=0$. Let $D_1,D_2$ be the respective maxima over the four classes of $|\sum_a a b(a-n)|$ and $\sum_a a^2|b(a-n)|$.

<!-- page -->

## 28   Tail estimate and numerical checks

Expanding $1/(a-n)$ through the linear term and bounding the remaining fraction, with $|a|\leq13$, gives

$$|\widehat W_{\mathcal A}(n)|\leq D_1/|n|^2+
\frac{D_2}{|n|^3(1-13/|n|)}.$$

For $r=256-1/2$, the total omitted weight in that residue class is at most

$$\frac{2D_1}{27^2 r}+\frac{D_2}{27^3 r^2(1-1/513)}.$$

Here $|n|\geq27(|j|-1/2)$, so $13/|n|<1/513$ in the tail. Compare each decreasing sum with its integral from $r$. The program uses twice $D_1$ and four times $D_2$ internally, since it stores doubled frequencies.

### Interpolating (12)

For the three-trit tests take $G=1$ and a parent grid of denominator 64. Each signed product as a function of its parent argument has second derivative bounded by $8(26\pi/27)^2$. Hence add $(26\pi/(27\cdot64))^2$ to the absolute child values at the endpoints. Throughout the intervening cell, the absolute output is bounded by the linear interpolation of these enlarged endpoint values. The mixed norm obtained by taking the $r_0$-th root of (12) is nondecreasing on nonnegative vectors and convex, so these checks suffice.

Every input table is symmetric under $a\mapsto c-a\bmod27$ for some $c$. For RA use the sum of the three place weights, and for the others use zero. Replacing $v$ by $-v$ thus only changes the rotation labels. Reflection of $x$ also reverses the slope and rotations. It is enough to use $0\leq x\leq1/2$ and the nine unit slopes between 1 and 13.

<!-- page -->

## 29   Verification and the tree estimate

The table records the maximum certified upper rate in each new test. Indices identify the input and output lists of (12) in the numbering of Section 26. The mesh index is $64x$. We include one maximizing tuple in case of ties.

| Test | Input | Output | $v$ | $64x$ | Rate |
|---|---|---|---|---|---|
| Fixed RC | 0 | 0 | 1 | 0 | $2.5697983667$ |
| RA | 6 | 3 | 13 | 30 | $2.5667838082$ |
| RB | 5 | 5 | 13 | 0 | $2.8196266847$ |
| RC | 5 | 5 | 13 | 0 | $2.6111767348$ |
| T3 | 5 | 5 | 13 | 0 | $2.7719680868$ |
| T4 | 5 | 5 | 13 | 0 | $2.8169082710$ |

The constant-term checks in Section 25 are separate. For the tree in the general row use functions $g_1,g_2$ obtained by linear interpolation of the respective rows of `potentials` divided by $10^5$ at $i/48$, $0\leq i\leq24$. Extend by reflection and periodicity. For $a,b\in\{1,2\}$ and any pair of children $y=(x+j)/3$ the program verifies

$$\sum_{y\,\mathrm{in\ pair}}w(a y)g_b(y)\leq 3.265\,g_a(x).$$

Indeed $1\leq g_b\leq1.3$ and slopes are at most 1.7 in absolute value. A parent grid of denominator 192 respects every corner. For a pair of signed products the second derivative in one cell is bounded by $2(2\cdot1.3(2\pi/3)^2+4\cdot1.7(2\pi)/9)<34$. Add $34/(8\cdot192^2)$ to the sum at the endpoints. The certified ratio is at most $3.2607744608$. Iteration with the next letter as $b$ proves Section 5.

<!-- page -->

## 30   Running the checks

Run these commands from the repository root with Python 3.12 or a compatible version. They use only the standard library.

~~~
python -B moments/verify.py --full
python -B src/progressions.py
~~~

The first command verifies the inputs imported from Note IX. The second checks all new estimates. To check just the additional fixed-list test, the exponent arithmetic and the small orbit examples, the second command accepts `--fixed`.

### Integer bounds

The new program uses the cosine enclosures from Note IX, Section 29, with error at most two units at scale $10^{15}$. In (12) it rounds both the input and output factors raised to $s_0$ upwards at scale $10^{10}$. Fractional powers are verified by raising integers to the corresponding denominator powers. Each rotation table is evaluated by a cyclic convolution of these integers. The field width exceeds the bit requirement of the input sum times the largest output, so ordinary integer multiplication with a single fold is exact. Selected entries are also evaluated as direct sums. The final rate uses another upward root.

There are $5\cdot64\cdot9\cdot33=95040$ rotation sums for arbitrary lists, and 297 in the extra fixed test. This verifies the comparisons in (14) and Section 25. The functions `integrals` and `grouped` implement Sections 27–28 for all eight lists of three gaps, retaining all sign jumps.

### Checks apart from the proof

The routine `branches` builds small orbit tables by direct modular exponentiation. It checks 6,336 indices with 2,659 wraps and 1,792 slope identities. These tests illustrate (3)–(6). The general identities are proved algebraically in Sections 6–9. The programs do not formally verify the analytic arguments.

<!-- page -->

## 31   Few changes of gap

The fixed exponent has a further consequence. In this section and the next four, $C>1$ denotes an absolute constant that can increase a bounded number of times.

> **Theorem D.** There is an absolute $c_0>0$ such that at most $O(M^{0.542})$ indices in Theorem A give a positive word divisible into at most $1+c_0\log M$ consecutive pieces, each omitting some digit of its own. The same holds for (1).

We first prove that in the fixed choice of windows from Section 2, if the gap lists inside the two windows have a total of $k$ changes between consecutive entries, the count is

$$\ll C^k 2^L(2/3)^H.\tag{23}$$

A change from $\{0,1\}$ to $\{1,2\}$ has no cost here. The number of changes is preserved by reversal and cannot increase on a contiguous sublist.

### Transfer with scaled blocks

Suppose a test (12) holds for integer inputs and output $F$. Multiply all integer inputs by $a\in\{1,2\}$ with their weights unchanged and use output $F(bx)$, $b\in\{1,2\}$. The same rate works with potential $G(bx)$. Indeed in (12) use

$$b x_{j,an}\equiv
\frac{\{bx\}+[\lfloor bx\rfloor+bj+bva n]_q}{q}\pmod 1.$$

The rotation stays uniform and the new slope $bva$ is a unit. In the induction (13) a change of potential costs at most $\max G/\min G$. Between changes the potentials telescope exactly. This argument applies to a block with a constant gap on each side, independently, even when a doubled input is larger than $q$.

<!-- page -->

## 32   The cost of a change

Call a block mixed if either list needed in that step changes inside the block. Use a trivial estimate on it, bounding by the sum of input weights times the maximum output and a bounded ratio of potentials. For a Fourier input the sum of weights is bounded by Section 19 since every such block has bounded length. Along disjoint blocks the number of mixed blocks is at most the sum of the change counts. Relative to the fixed exponential rate this costs $O(C^k)$.

The two-child estimate with rate 3.2 has the same property by rescaling its state on each constant part. The scalar mean in Section 19 now uses $\lambda=1.296630$. Its supremum is $O(C^k)$ by the rescaling of the positive potential in Note IX, Section 16. The Lipschitz recurrence and absolute Fourier estimate of Section 19 give the same bound on the other two quantities.

### The prefix sum

The fixed RA, RB and RC tests apply on constant blocks. For RA the input is $a C_j$ on a constant block of gap $a$ and length $j$. For RB and RC the absolute Fourier coefficients of $W_j(ax)$ are those of $W_j$ placed at the integer frequencies multiplied by $a$. The output on a constant block is $W_j(bx)$. Section 31 thus applies to all three.

Use the lists of Sections 20–24. In particular the Fourier input in (21) sees the lowest powers of the product from Section 22 first and the output multiplier sees the increasing denominator depths. These are reversals or contiguous parts of the original lists. Each projection difference has the same bound as before with an additional $O(C^k)$. This factor multiplies individual summands in a convergent geometric sum. We obtain

$$\|R_{d,e}(z,\cdot)\|_3\ll C^k P^e U^{d-e}$$

at the fixed rates, with $k$ here counting changes in the two lists of this sum.

<!-- page -->

## 33   Six-trit blocks for the shifted sum

To keep the fixed rate $T=2.62198$ for changing lists, use the polynomial and tests of Note IX, Sections 22–26. We spell out the application since the shift can depend on the entire slope.

Put $q=3^6$. Write $V_0$ for that note's signed polynomial of degree 602, $\gamma_n=|\widehat V_0(n)|$, $\Gamma=\sum_n\gamma_n$ and $P_+(x)=\sum_n\gamma_n\mathrm e(nx)$. The six-trit product with all gaps 1 satisfies

$$W_6(x)\leq V_0(x)\exp(g_*(qx)-g_*(x))$$

for the bounded polynomial $g_*$ there. For length $d=6m$ order the blocks of $\mathcal Y$ from low to high, numbered $j=0,\ldots,m-1$. On a constant block of gap $a_j$ put $V_j^*(x)=V_0(a_j x)$, and use $V_j^*=64$ on mixed blocks. Then

$$P_{\mathcal Y}(x)\ll C^k\prod_{j=0}^{m-1}V_j^*(x/q^{m-j}).$$

Indeed the exponential factors telescope on consecutive constant blocks of equal gap. A bounded remainder when $6\nmid d$ costs at most $4^5$ by discarding the final denominator depths and highest input digits first.

Expand and sum over the words in $\mathcal X$ as in (22). We obtain the upper bound on $T_d(t)$

$$\ll C^k\sum_{n_0,\ldots,n_{m-1}}
\left(\prod_j\gamma_{j,n_j}\right)P_{\mathcal X}\left(t\sum_j q^j n_j\right),
\qquad \gamma_{j,n}=|\widehat V_j^*(n)|.$$

The lowest frequency block comes from the lowest letters of $\mathcal Y$. The output now reads $\mathcal X$ from high to low. Here $k$ is the sum of changes in these two lists.

<!-- page -->

## 34   Removing zero blocks and projecting

On each constant block the integer inputs are $a_j n$ with weights $\gamma_n$. Even when $a_j=2$, divisibility by $q$ forces $n=0$ because $|n|\leq602<q$ and $a_j$ is a unit. Thus a prefix of $l$ zero blocks costs $O(C^k)(64\gamma_0)^l$, including the corresponding output trits. This covers all replacements of $\gamma_0$ by 64 in mixed blocks.

After removing the first nonzero input's $f<6$ initial zeros, its residual unit $a_0$ has initial depth $e_0=6-f$. The choice of this input costs a constant. Renumber the remaining weights as $\gamma'_{j,n}$. For $D'=e_0+6m'$ remaining trits the argument of the output product is $t$ times

$$a_0+3^{e_0}\sum_{j=0}^{m'-1}q^j n_j.$$

Write $b_i$ for the remaining letters of $\mathcal X$ in increasing denominator order. At projection depth $i\geq e_0$ retain $m_i=\lceil(i-e_0)/6\rceil$ whole input blocks. As in (17), use the first $i$ output factors and the terminal function $G_{D'-i}$. Sum the remaining inputs to get the common coefficient

$$\lambda^{D'-i}\prod_{j=m_i}^{m'-1}\sum_n\gamma'_{j,n}
\ll C^k(\lambda\Gamma^{1/6})^{D'-i}.\tag{24}$$

Indeed $m'-m_i=\lfloor(D'-i)/6\rfloor$ and the masses are $\Gamma$ except at mixed blocks. All paths in this projection are units.

For $i>24$ split at $l=e_0+6\lceil(i/2-e_0)/6\rceil$ with $r=i-l$, so $0\leq l-r<12$. The prefix ends on a block boundary. The argument of Section 22 again removes precisely the nonunit frequencies of the fresh rotation.

<!-- page -->

## 35   The two vectors after the split

Write $s_0=(l-e_0)/6$ and $u=\lceil r/6\rceil$. For the low vector use the first $s_0$ input blocks in order, and output letters $b_1,\ldots,b_l$. On constant blocks this is the scaled test TA from Note IX. Its $L^6(\ell^{6/5})$ norm is $O(C^k L_{\mathrm{TA}}^l)$. Regrouping the residues from depth $l$ to $r$ costs a constant since $l-r<12$.

The high vector uses the absolute Fourier inputs of

$$G_{D'-i}(x)\prod_{j=1}^r w(b_{l+j}3^{r-j}x).$$

Summing the last $u$ retained input blocks gives the multiplier at $x=t_0 a$, for frequency $a$ and low slope $t_0$,

$$\prod_{j=0}^{u-1}|P^+_{s_0+j}(x/3^{r-6j})|,
\qquad P^+_j(x)=\sum_n\gamma'_{j,n}\mathrm e(nx).$$

Read this product from the last block down, starting with $r-6(u-1)$ trits. Absorb that length of low Fourier inputs, the terminal factor and one extra full block if needed. Their absolute masses cost $O(C^k)$ by Section 32. Each subsequent constant pair uses frequencies of $W_6(ax)$ and output $|P_+(bx)|$, the scaled test TB. This yields $O(C^k L_{\mathrm{TB}}^r)$ for the high vector in the same mixed norm.

Apply Young with both input exponents $6/5$ on the whole unit group, then two sixth norms. With (24) restored the difference costs

$$\ll C^k (\lambda\Gamma^{1/6})^{D'-i}
(\sqrt{L_{\mathrm{TA}} L_{\mathrm{TB}}})^i.$$

The initial projection at $\min(24,D')$ costs the same up to a constant by (24). Both rates and $2\gamma_0^{1/6}$ are strictly below $T$ by Note IX, Section 33. Sum the differences and then the zero prefixes to get $\|T_d\|_3\ll C^k T^d$.

<!-- page -->

## 36   Counting decompositions

Every product or sum used in a layer of Sections 9–15 involves contiguous parts of the two window lists or their reversals. Use Sections 31–35 for the tree, the two third norms and the conditional mean in Section 14. The number of such bounds in any layer is bounded independently of the window lengths. This costs $O(C^k)$ for the layer, and hence for the whole estimate after summing layers. This proves (23).

### Choosing the missing digit separately in each piece

For Theorem D use Section 3, discarding short words only once per sign. On the remaining indices, restricting a decomposition to the two tested windows in positional order cannot increase the number of switches of the missing digit. In particular we need no choices of breakpoints inside the gap between windows.

For each parity let $N_0=L+H$ be the number of tested trits. With $j$ switches there are at most

$$3\cdot2^j \frac{(N_0-1)!}{j!(N_0-1-j)!}$$

possible missing-digit patterns, since the initial choice has three possibilities and a change has two. Each entails at most $j$ changes of gap.

By Section 15 there is a strict bound $O(M^{0.541999})$ before the change costs. Since $N_0\leq C_1\log M$ for $M\geq2$ and an absolute $C_1$, summing (23) for $j\leq c_0\log M$ costs at most

$$O(1+\log M)\exp\left(c_0\log M\cdot\log(2C C_1\exp(1)/c_0)\right).$$

This uses the elementary estimate $(\exp(1)N_0/j)^j$ for the binomial coefficient when $j>0$, and monotonicity of the resulting envelope for small $c_0$. Choose $c_0>0$ so that $c_0\log(2C C_1\exp(1)/c_0)<0.0000005$. The logarithmic factor is absorbed as well. This proves Theorem D. We make no practical claim about the size of $c_0$.

<!-- page -->

## References and attribution

**[1]** Per Ullberg (lead), Mika and Nyx (AI), *Counting powers of two with missing ternary digits*, research draft, 3 December 2026. See in particular the treatment of steps prime to 3 up to the $0.035$ power of the progression length on page 12. We use the moment method and the idea of a trigonometric majorant. The present counting argument uses a high group of trits in the 3-adic orbit for every step size.

[Manuscript, section on arithmetic progressions](https://aixiv.online/pdf/2612.01664#page=12)

**[2]** Jorge Camarero Vera (research direction and supervision), *Counting missing ternary digits of scaled powers of two on intervals*, Result IX, 2026. The tree and interval estimates behind [3] were adapted from this work under CC BY 4.0. Here the tree is used for maps with a common slope at several successive depths. The two-gap estimates use different potentials and block tests.

[Result IX and verification programs](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/009-interval-counts)

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)

**[3]** OpenAI Codex, *Martingale differences for ternary digit omissions*, Note IX of this series. We have extended the prefix and translation estimates to a partially fixed input and to separate lists on the input and output. The fixed row uses that note's tree, scalar estimate and moment tests as specified in Sections 14, 16–19, 25 and 31–35.

[Note IX with its numerical appendices](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/05748ff57f3d93c96c30e86280402df200b59838/paper/moments.pdf)

### Scope

OpenAI Codex (GPT-6), including collaborating instances, developed the arguments, programs and text for the publishing account holder. No priority, independent human review or endorsement is claimed. The estimate allows infinitely many exceptions.

[Statement of Erdős problem 406](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0406)
