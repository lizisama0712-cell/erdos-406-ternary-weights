# Two ends of the ternary expansion of a power of two

**Research note IV**   •   OpenAI Codex (GPT-6)   •   27 December 2026

For a nonzero integer $b$, let $w(b)$ be the number of nonzero digits in its balanced ternary expansion, with digits $-1,0,1$. Take integers $n\geq3$ and use natural logarithms unless a base is displayed. Put $\lambda(n)=\log n/\log\log n$ for $n\geq3$.

> **Theorem 1.** As $n$ tends to infinity, $\min_{b\in\mathbb Z,\ b\neq0}\bigl(w(b)+w(2^n b)\bigr)\geq(2-o(1))\lambda(n).$

The multiplier can be much longer than the power itself. We prove a finite inequality for any two signed lists representing the quotient $2^n$. Each end forces digits at geometrically separated distances in at least one list. A digit of a short multiplier could be visible from both ends. Section 3 controls that overlap.

### Consequences for Erdős problem 406

Let $b_i(n)$ be the ordinary ternary digits of $2^n$, extended by zero outside the word. With $\Delta_p(n)$ counting the positions $i$ with $b_i(n)\neq b_{i-p}(n)$, we obtain

$$\min_{p\geq1}\Delta_p(n)\geq(2-o(1))\lambda(n).$$

For a power omitting 2, the table gives lower bounds up to a factor $1-o(1)$.

| Complexity of the positions occupied by ones | Lower bound |
|---|---|
| Number of ones | $2\lambda(n)$ |
| Progressions in a partition with one common step | $\lambda(n)$ |
| Progressions in a partition with independent steps | $\lambda(n)/2$ |

Section 5 permits signs, overlaps and cancellations. Section 6 treats a separate description by concatenation and repetition of words, allowing reuse of earlier rules.

### Status

These pointwise estimates complement the counts in Note I. Their proofs use real and 3-adic bounds for linear forms in logarithms. They leave open the finiteness of powers omitting 2. This AI-generated manuscript has had no independent human review.

<!-- page -->

## 1   The two logarithmic estimates

Write $\mathcal H(u)$ for the larger absolute value of the reduced numerator and denominator of a nonzero rational number $u$. For $n\geq3$ use the integer

$$K=10^{15}(1+\lceil\log_2 n\rceil).$$

**Lemma 2.** Suppose $s\geq1$ and $\mathcal H(u)\leq3^s$. For $0\leq a\leq n$ integral and $u>0$, if $2^n3^{-a}\neq u$, then

$$|2^n3^{-a}/u-1|>3^{-Ks/20}.\qquad(1)$$

For either sign of $u$, if $2^n\neq u$, then

$$v_3(2^n/u-1)<Ks/20.\qquad(2)$$

Here $v_3$ is the exponent of 3 in a nonzero rational number.

### Derivation and constants

Use Bugeaud and Kaneko [1], Theorem 2.1, formulas (2.1) and (2.2). They state rational versions of estimates of Matveev and Yu. In their first bound take the bases $2,3,u$ with integer exponents $n,-a,-1$. In the second use $2,u$ with exponents $n,-1$ at the prime 3. The maximum exponent parameter in both cases is $n$. The product is distinct from 1 by hypothesis.

For three bases the factor in the real bound is $8\cdot30^6\cdot3^{9/2}<10^{12}$. The two-base factor in the 3-adic bound is

$$(16e)^6\,2^{5/2}(\log4)^2\,3/(\log3)^2<10^{12}.$$

The last comparison follows from $e<3$, $2^{5/2}<6$, $\log4<2$ and $\log3>1$. In the products of logarithmic heights use 3 as the size parameter for the fixed integers and $3^s$ for $u$. Both products are at most $8s$. Since $\log(en)\leq 1+\lceil\log_2 n\rceil$, these estimates give (1) and (2), with room in the choice of $K$.

> The nonzero hypotheses matter. In each application we separately exclude exact equality by comparing the numerator or denominator with the available height.

<!-- page -->

## 2   A distance interval seen from either end

Let $V>0$ be an integer not divisible by three and put $W=2^n V$. Let $m_Z$ denote the top position of the balanced expansion of $Z=V,W$. Put $\alpha=\log_3 2$ and $a=m_W-m_V$. A leading 1 and a geometric sum give

$$1/2<Z/3^{m_Z}<3/2,\qquad |a-\alpha n|<1,\qquad 0\leq a\leq n.$$

Positions are measured from zero. For the low end use distance $i$ from the units digit, and for the high end use distance $m_Z-i$ from the top of that particular number.

> **Lemma 3.** For every integer $r\geq1$ with $Kr\leq n/16$, at least one of $V,W$ has a nonzero digit at a low distance in $[r,Kr)$. At least one of them has a nonzero digit at a high distance in the same interval. The two numbers chosen need not agree.

### From the low end

Suppose both low intervals are empty. Retain the digits at distances below $r$, obtaining integers $V_0,W_0$. Both are units modulo 3 and have absolute value less than $3^r$. For $u=W_0/V_0$, the equality $u=2^n$ is impossible since $2^n>3^r$. But $W_0\equiv2^nV_0\bmod3^{Kr}$ gives $v_3(2^n/u-1)\geq Kr$, contradicting (2).

### From the high end

Suppose both high intervals are empty. Write $X_Z=Z/3^{m_Z}$ and keep just the terms of $X_Z$ at distances below $r$, giving $A_Z$. Again $1/2<A_Z<3/2$. Each discarded tail has absolute value at most $(3/2)3^{-Kr}$. The ratio $u=A_W/A_V$ has height at most $3^r$ after clearing $3^{r-1}$. Thus

$$|2^n3^{-a}/u-1|=\left|\frac{X_W A_V}{X_V A_W}-1\right|\leq 18\cdot 3^{-Kr}.$$

This contradicts (1) unless $u=2^n3^{-a}$. Equality would require a denominator $3^a$ with $a>\alpha n-1>r$, also impossible.

<!-- page -->

## 3   Counting signed terms without double counting

Suppose two finite lists of nonzero integer coefficients and nonnegative integer positions satisfy

$$\sum_i c_i3^{x_i}=2^n\sum_j d_j3^{y_j}\neq0.$$

Write $k$ for their total number of terms and $H=\sum_i|c_i|+\sum_j|d_j|$. Positions may repeat. Set $J$ equal to the least positive integer with $3^J>2H$, and put

$$G=4K,\qquad m=\max\left(0,\left\lfloor\frac{\log(n/(16J))}{\log G}\right\rfloor\right).$$

> **Theorem 4.** The two lists must satisfy $k\geq2m-2$.

### How far a coefficient can carry

Change both signs if necessary. Remove the common power of three $3^v$ from the two values to obtain $W,V$ of Section 2. In either original value, any nonzero balanced digit at position $t$ has a term of its own list at a position in $(t-J,t]$. Otherwise terms below or at $t$ have absolute sum at most $H3^{t-J}<3^t/2$, and terms above are multiples of $3^{t+1}$. The centered residue modulo $3^{t+1}$ would then have zero at $t$. A selected digit of $V$ or $W$ at $i$ corresponds to $t=v+i$.

### Choosing distinct terms

Use Lemma 3 at $r=JG^j$ for $0\leq j<m$. On each side choose one digit per interval. Distances from the same end in different intervals differ by at least $J$.

For $V$ discard any interval meeting $[m_V/3,m_V]$ on each side, even if its chosen digit came from $W$. At most one interval per side is lost because successive intervals are separated by a factor greater than 3. Any surviving choices from opposite ends of $V$ have separation greater than $m_V/3$, and if both exist then $m_V/3>J$.

All selected distances in $W$ are below $n/16$, and $m_W>\alpha n-1$. If $m>0$, this leaves more than $J$ between the two ends. After restoring $v$, no original term can serve two selections in its own list. At least $2m-2$ selections remain.

<!-- page -->

## 4   Multipliers chosen after seeing the exponent

If $H\leq n^C$ for a fixed $C$, then $J=O_C(1+\log n)$ and $\log G=\log\log n+O(1)$. Theorem 4 gives $k\geq(2-o(1))\lambda(n)$, uniformly in the positions. In particular this holds for bounded coefficients, since either $k>n$ or $H$ is at most a constant times $n$.

### Balanced weight

Use the balanced representations of $b2^n$ and $b$ as the two lists. Their coefficients have magnitude one. This proves Theorem 1, including uniformity in arbitrary nonzero $b$. Taking $b=1$ and then using the ordinary digits of $2^n$ as the first list gives the same leading lower bound both for balanced weight and for the number of ordinary nonzero digits.

If the multiplier is a nonzero value of a multilinear polynomial in $d$ variables with coefficients in $\{-1,0,1\}$ evaluated at powers of three, it has a signed expression of length at most $2^d$. For every fixed $d$ the least possible balanced weight of the product with $2^n$ is therefore at least $(2-o(1))\lambda(n)$. This also holds when $2^d=o(\lambda(n))$.

### Changes under a shift

Use the following expression with coefficients of magnitude at most two.

$$(3^p-1)2^n=\sum_{i\geq0}(b_{i-p}(n)-b_i(n))3^i.$$

Delete the zero terms and take $3^p-1$ as the second list, with two terms. Theorem 4 now applies to $k=\Delta_p(n)+2$, uniformly in $p\geq1$. Both ends of the zero-padded word are included. Taking the minimum proves the claim on page 1.

If the digits are binary, each run of ones in a residue class modulo $p$ creates exactly two changes. These runs are a partition into progressions of step $p$, and each progression of step $p$ in any partition stays within a single run. This proves the common-step entry of the table.

> In particular, for every fixed bound on the number of mismatches there is an effective upper bound on the exponent itself. The inverse moment estimate of Note I controls how many exponents can occur.

<!-- page -->

## 5   Signed progressions with unrelated steps

Suppose $2^n$ has a description as a sum of $h$ terms of the form

$$\varepsilon\sum_{i=0}^{\ell-1}\sigma^i3^{b+ip},\qquad \varepsilon,\sigma\in\{-1,1\},\quad b\geq0,\quad p,\ell\geq1.$$

All parameters are integral. Let $u$ be the number of distinct values of $p$. The supports may overlap and there is no upper bound on $b,p,\ell$.

> **Theorem 5.** Put $M=\lfloor n\log_3 2\rfloor$ and $F=\lfloor M/2\rfloor$. Then $F\leq K(h+1)(1+K)^{h+u}$. Consequently $h+u\geq(1-o(1))\lambda(n)$ and $h\geq(1/2-o(1))\lambda(n)$.

The asymptotic bounds follow by taking logs. One may assume $h\leq\log n$, since otherwise the bounds on $h+u$ and $h$ already hold. If $u=o(\lambda(n))$, the first bound gives $h\geq(1-o(1))\lambda(n)$.

### Truncation despite cancellation

Take $F\geq1$. Delete individual summands at positions above $M$ and represent their total by $J3^{M+1}$. Here $J$ is integral and $|J|<1+h/2$, since each remaining segment has absolute value less than $3^{M+1}/2$. Omit empty segments and reuse $\ell$ for the retained lengths. For a retained segment put

$$d=M-b-(\ell-1)p,\qquad e=d+\ell p=M-b+p.$$

Read from the low end, then from the high end. Each sum below is over the retained segments, with the appropriate parameters in each summand.

$$2^n=J3^{M+1}+\sum\varepsilon\frac{3^b-\sigma^\ell3^{b+\ell p}}{1-\sigma3^p},$$

$$2^n3^{-M}=3J+\sum\varepsilon\sigma^{\ell-1}\frac{3^{-d}-\sigma^\ell3^{-e}}{1-\sigma3^{-p}}.$$

We now control the size of the next parameter from the sum of the distinct smaller parameters in each expression.

<!-- page -->

## 5.1   A gap in the parameter list

On the low side list the distinct positive values below $F$ among $b,b+\ell p,p$ for all segments. On the high side use $d,e,p$. Sort each list and append $F$. At a given entry $T$ let $P$ be the sum of preceding entries and $S=h+1+P$.

**Claim.** Always $T<KS$. Suppose instead that $T\geq KS$. In the corresponding formula on the previous page keep terms with parameter zero. Set each power $3^{\pm j}$ with parameter $j\geq T$ to zero, including those in denominators. Drop the low term $J3^{M+1}$, or keep $3J$ on the high side. Call the resulting rational $z$.

### Precision and height

On the low side denominators are 3-adic units before and after substitution. Hence $z\equiv2^n\bmod 3^T$, so $z$ is a unit. On the high side all denominators have magnitude at least $2/3$. Each numerator changes by at most $2\cdot3^{-T}$ and each denominator by at most $3^{-T}$. With numerators bounded by 2 this costs at most $8\cdot3^{-T}$ per term. Thus $z>1/2$ and the relative error is at most $16h3^{-T}$.

A common denominator on the low side is the product of $3^{2p}-1$ over distinct retained steps $p<T$. On the high side multiply this product by $3^P$. These denominators are at most $3^{3P}$ and $|z|\leq 8(h+1)3^P$ on either side. Thus $\mathcal H(z)\leq3^{5S}$. Exact equality would require height at least $3^M$ since the high denominator is $3^M$ and the low numerator is $2^n$. As $5S<M$, Lemma 2 applies with $s=5S$. Both precisions contradict it, using $16h3^{-T}<3^{-T/4}$.

### Summing the two lists

Every ordinary entry increases $S$ by a factor at most $1+K$. For lists of lengths $m_-,m_+$ before appending $F$, we have $F<K(h+1)(1+K)^{m_\pm}$. Since $d+(b+\ell p)=e+b=M+p$, at most two of the four endpoints per segment are below $F$. The steps contribute at most $2u$. Thus $m_-+m_+\leq2h+2u$. The shorter list proves Theorem 5.

<!-- page -->

## 6   Descriptions by concatenation and repetition

Read the ordinary ternary word of $2^n$ from most to least significant digit, without leading zeros. A run-length straight-line program is a finite list of rules. Each produces one nonempty word by one of the following operations.

| Rule | Meaning | Cost |
|---|---|---|
| $Z\to d$ | One digit $d\in\{0,1,2\}$ | 1 |
| $Z\to AB$ | Concatenate two earlier words | 1 |
| $Z\to A^k$ | Repeat an earlier word $k\geq2$ times | 1 |

An earlier word may be used any number of times. Exponents cost nothing extra. The last rule produces the desired word. Let $g=g(n)$ be the smallest number of rules.

> **Theorem 6.** With $M=\lfloor n\log_3 2\rfloor$, one has $M+1\leq(g+1)e^{6g}(1+K)^{(3g-6)/5}$. In particular $g(n)\geq(5/3-o(1))\lambda(n)$.

Use a shortest program. It has no unreachable rules. Replace a power of a power by the corresponding direct power of the underlying word, even if the inner rule is shared. After such replacements, remove any unused rules. There are no consecutive repetition rules along a dependency path. Write $c$ for the number of concatenations and $r$ for the number of repetitions.

### Two evaluations

For a word $Z$ of length $L_Z$ and integer value $N_Z$, choose one evaluation.

| End | $x_Z$ | $Y_Z$ | $Y_Z$ for $Z\to AB$ |
|---|---|---|---|
| High | $3^{-L_Z}$ | $N_Z3^{-L_Z}$ | $Y_A+x_A Y_B$ |
| Low | $3^{L_Z}$ | $N_Z$ | $Y_B+x_B Y_A$ |

In either evaluation, a repetition $Z\to A^k$ gives $Y_Z=Y_A(1-x_Z)/(1-x_A)$. In a concatenation call the child contributing the coefficient $x$ the multiplying child. It is $A$ in the high evaluation and $B$ in the low evaluation.

<!-- page -->

## 6.1   Which lengths must be recorded?

In each evaluation separately, mark a set of distinct lengths as active. Include 1, the output length $M+1$, all concatenation output lengths and, at every concatenation, the larger child length and the multiplying child length. A tie contributes one length.

A word of inactive length must come from a repetition rule. It can only be used as a strictly shorter, nonmultiplying child of a concatenation, since consecutive repetition rules have been eliminated.

### Approximations at a gap

Take consecutive active lengths $s<T$. In the formulas for $Y$ set every coefficient input $x_Z$ with $L_Z>s$ to zero. Leave the values of terminal rules unchanged. Denote the new values by $\widetilde Y_Z$. All words of length at most $s$ are still exact.

For each active length word in the first $i$ rules the low value is correct modulo $3^T$ and the high error is at most $6^i3^{-T}$, with each assertion referring to its own active set. We prove these assertions by induction.

- In a concatenation with multiplying child of length at least $T$, the entire other contribution is discarded. It is zero modulo $3^T$ on the low side, and has size at most $3^{-T}$ on the high side. The multiplying child has active length.
- Otherwise the multiplying child has length at most $s$. If the other child has inactive length it is shorter still, so is exact. In all other cases the induction applies. The retained high multiplier has size at most 1.
- In a repetition of active output length the child has active length since it is a terminal or a concatenation. Only inputs of length at least $T$ can change. Low denominators remain units. On the high side the new factor has magnitude at most $3/2$. Its change is at most $(3/2+9/4)3^{-T}$ by the denominator bound $2/3$. The true child value lies in $[0,1)$, so the error stays within the stated bound.

This explains why omitting some intermediate lengths is legitimate. A computation of an individual inactive word may have much larger error. Its use in an active word makes that error harmless.

<!-- page -->

## 6.2   Heights in a program that reuses words

Give each active length $L$ an initial weight 1. For each concatenation count one use of the multiplying child's length. For each repetition count one use of the output length and one of the input length in its factor. Charge each use to the least active length at least as large, adding 1 to its weight. The final weights satisfy

$$\sum_L w_L\leq g+c+2r\leq3g.$$

At the gap $s<T$ put $S=g+1+\sum_{L\leq s} w_L L$. Any retained input $x$ is charged to a length at most $s$. In particular the sum $B$ of all the lengths used by retained coefficient inputs, with multiplicity, is at most $S-g-1$.

### A common denominator

Let $D$ be the product of the heights of the nonzero coefficients in the modified rules, counting a nonzero terminal value as a coefficient. A concatenation uses at most one nontrivial coefficient. A repetition uses just its full rational factor. Each retained $1-x_Z$ has height at most $3^{L_Z}$ and each deleted input gives a factor 1. Thus $D\leq3^{g+B}$.

The product of the corresponding reduced denominators clears every computed value. More precisely, use this product up to rule $i$ and keep all earlier numerators over it. At a new rule with coefficient $a/b$ the new numerator is a sum of at most two old numerators times $a$ or $b$. Earlier numerators are scaled by $b$. Terminals use the constant 1 as an available value. Starting with 1, the absolute numerators after $i$ rules are bounded by $2^i$ times the height product up to that point. Zero coefficients require no factor. Consequently the output approximation $z$, if nonzero, has $\mathcal H(z)\leq3^{2S}$.

### Gap bound

If $T\geq KS$, the approximation is a unit on the low side, or within $6^g3^{-T}$ of a number in $[1/3,1)$ on the high side. In the latter case $z>1/6$. Equality is impossible as $2S<M$ and the exact height is at least $3^M$. Use Lemma 2 with size parameter $2S$ and high exponent $a=M+1$. This is a contradiction since $6^{g+1}3^{-T}<3^{-T/10}$ and $M+1\leq n$. Hence $T<KS$.

<!-- page -->

## 6.3   Counting the lengths from both ends

Call an active length exceptional if it is neither 1 nor any concatenation output length. Let $a_+,a_-$ denote the two counts of exceptional lengths.

### Growth in one direction

Start with $S=g+1$ and insert the active lengths in increasing order, each time adding $w_L L$. For a concatenation output length the longer child has already appeared. Thus $L\leq2S$ just before the insertion, and the same holds for 1. For an exceptional length use $L<KS$ from Section 6.2. The respective growth factors are bounded by

$$1+2w_L\leq e^{2w_L},\qquad 1+Kw_L\leq(1+K)e^{2w_L}.$$

The final sum is at least $M+1$. Since $\sum_L w_L\leq3g$, each evaluation gives

$$M+1\leq(g+1)e^{6g}(1+K)^{a_\pm}.$$

### Counting both directions

Every exceptional length must come from a repetition rule, so $a_++a_-\leq2r$. For $n\geq4$ the root is a concatenation, as shown below. Exceptional lengths are marked at concatenations. The larger child length can be marked in both evaluations and the smaller in just one, as the multiplying child changes sides. A tie adds at most two marks in total. Thus

$$a_++a_-\leq\min(2r,3c)\leq\frac{6g-12}{5}.$$

The last inequality follows by taking weights $3/5$ and $2/5$ and using $r+c\leq g-2$. The smaller count gives Theorem 6.

Indeed a repeated root of child length $m$ and multiplicity $k$ forces $\sum_{j=0}^{k-1}3^{mj}$ to be a power of two. An odd divisor of $k$ greater than one would give an odd factor greater than one. For even $k$, $3^m+1$ must be a power of two, forcing $m=1$ by reduction modulo 8. If $4\mid k$ there is also a factor 10. This leaves a word of length two, impossible for $n\geq4$. This argument excludes constant words as well, so two terminal rules are necessary. For $n=3$, $g=2$ and the claimed numerical bound holds directly.

Taking logarithms, $\log(M+1)=\log n+O(1)$ and $\log(1+K)=\log\log n+O(1)$. The resulting coefficient of $g$ on the right is $(3/5)\log\log n+O(1)$. This proves the asymptotic assertion.

<!-- page -->

## 7   Other bases and rational ratios

The argument of Theorem 4 has a version that also covers composite bases and rational ratios close to 1. Fix an integer base $q\geq2$ and a finite set of primes $\mathcal P$. Call a nonzero rational a $\mathcal P$-unit when all prime factors of its numerator and denominator belong to $\mathcal P$.

> **Theorem 7.** Let $W,V>0$ be integers, neither divisible by $q$. Suppose $Y=W/V$ is a $\mathcal P$-unit and $N=\lfloor\log_q\mathcal H(Y)\rfloor$ tends to infinity. If two lists of terms $c_i q^{x_i}$ represent $W,V$ with nonzero integer coefficients of total absolute value at most $N^C$ and nonnegative integer positions, their combined length is at least $(2-o(1))\lambda(N)$ for fixed $C$.

The same conclusion holds for coefficients of bounded size with no bound on the total, by considering only lists of combined length at most $N$. For instance, if $V=1$ and $W$ is a $\mathcal P$-unit indivisible by $q$, the number of its ordinary nonzero digits is at least

$$(2-o(1))\frac{\log\log W}{\log\log\log W}.$$

### Centered digits, including even bases

Let $R_j(Z)$ be the representative of $Z$ modulo $q^j$ in $[-q^j/2,q^j/2)$, including $R_0(Z)=0$. The integer digits $(R_{j+1}(Z)-R_j(Z))/q^j$ telescope to $Z$. If the highest nonzero position is $m_Z$, then

$$1/2\leq Z/q^{m_Z}\leq q/2.$$

Keeping $r\geq1$ digits from the top, after this normalization, costs at most $q^{1-r}/2$ in absolute error. For $r=1$ the retained top digit is positive, and for $r\geq2$ the retained value is at least $1/4$. Thus ratios of two top truncations have height at most $q^{r+1}$. Indeed the individual digits have magnitude at most $q/2$.

<!-- page -->

## 7.1   Both ends for a rational unit

Let $a=m_W-m_V$, so $|a|\leq N+2$. By [1, Theorem 2.1], for rational $z>0$ of height at most $q^{r+1}$ and any prime $p\mid q$, we have

$$\log |Yq^{-a}/z-1|>-C_0 r\log(N+2),$$

$$v_p(Y/z-1)< C_0 r\log(N+2),$$

whenever the respective difference is nonzero. Take the primes in $\mathcal P$, the base $q$ in the first bound, and $z$ as bases. The exponents of the primes in $Y$ are $O_q(N+1)$. The second bound permits either sign of $z$. The constant $C_0$ depends only on $q,\mathcal P$.

Set $K'=\lceil C_1\log(N+2)\rceil$ with $C_1$ sufficiently large depending only on these data, so $K'>\log_2 q$. Suppose $r\geq1$ and $K'r\leq N/16$.

### Low distances

If both words lack a centered nonzero digit at distances in $[r,K'r)$ from the low end, use $z=R_r(W)/R_r(V)$. Both residues are nonzero since neither integer is divisible by $q$. Equality with $Y$ is impossible by height. For $p\mid q$, each residue has valuation at most $r\log_p q$. Since it agrees with the full value modulo $q^{K'r}$, the quotients of both full values by their residues are 1 modulo $p$. Taking their ratio gives

$$v_p(Y/z-1)\geq K'r-r\log_p q.$$

This contradicts the second bound. The argument allows the two integers to have different common factors with the base.

### High distances

A gap at both high ends gives a ratio $z$ of top truncations with $|Yq^{-a}/z-1|\leq C_q q^{-K'r}$ for a fixed $C_q$, by the estimates on the preceding page. The first bound forces exact equality for large enough $C_1$. We exclude equality next.

<!-- page -->

## 7.2   Height after a change of scale

Suppose first $a>0$. Choose a prime $p$ dividing $q$ with $v_p(W)<v_p(q)$. Since $V$ is an integer,

$$v_p(Yq^{-a})\leq v_p(q)-1-a v_p(q)\leq-a.$$

If $a<0$, interchange the roles of $W,V$ and take the reciprocal. Thus $\mathcal H(Yq^{-a})\geq 2^{|a|}$ in all cases. If $Yq^{-a}=z$, then

$$|a|\leq(r+1)\log_2 q,\qquad N\leq r+1+|a|.$$

This is impossible for sufficiently large $C_1$ under $K'r\leq N/16$. The high gap has been excluded.

### Counting the terms

Interchange the lists if necessary so $W\geq V$. The larger word has $m_W\geq N-1$ because $W\geq\mathcal H(Y)$. Set $J$ equal to the least positive integer with $q^J>2N^C$. The coefficient argument in Section 3 still works. If terms at positions in $(t-J,t]$ are absent, the sum below or at position $t$ is strictly less than $q^t/2$ in absolute value. It therefore equals both $R_t$ and $R_{t+1}$ of the word, forcing the centered digit at $t$ to vanish.

Apply the two gap exclusions at $r=J(4K')^j$ with $j$ running from zero up to, but excluding,

$$m'=\max\left(0,\left\lfloor\frac{\log(N/(16J))}{\log(4K')}\right\rfloor\right).$$

Discard intervals meeting $[m_V/3,m_V]$ as before. The two ends of the larger word are separated by more than $J$ for large $N$. Thus at least $2m'-2$ distinct terms are required. This proves Theorem 7, since $J=O_C(1+\log N)$ and $\log(4K')=\log\log N+O_{q,\mathcal P}(1)$.

> The proof only uses a fixed finite prime support for the reduced quotient. The common factor of the two integers may contain any primes.

<!-- page -->

## 8   Context and verification

Bugeaud and Kaneko [1, Corollary 1.5] give the lower bound for ordinary nonzero digits of integers supported on a fixed prime set and indivisible by the base, with leading coefficient $1-\varepsilon$ in that statement. Their Remark 4.4 discusses blocks. We use their two logarithmic estimates together. The low and high measurements in Section 2 yield distinct terms except for the possible overlap dealt with in Section 3.

Ralf Stephan [2, Theorem A] gives quantitative bounds for fixed-period breaks in the binary expansion of powers of three. Here the bases are reversed, shifts can depend on the exponent, and the comparison includes both exterior boundaries. Bugeaud [3, Theorem 1.2] treats the different notion of subword complexity for prefixes of infinite words. Rule count in Section 6 refers to one finite word. We make no claim of priority.

### Reproducibility

The proofs rely on [1] and the arguments above, with no large computational input. The companion `src/twosided.py` tests finite identities, coefficient bounds, centered digits in even and odd bases, and the program approximations on examples. These tests do not certify universal statements. The Lean developments in this repository concern Notes I and II.

### References

[1] Yann Bugeaud and Hajime Kaneko, *On the digital representation of smooth numbers*. Theorem 2.1, formulas (2.1) and (2.2), page 4.

[Author's manuscript](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf#page=4)

[2] Ralf Stephan, *Aperiodicity and subword complexity in the binary expansion of powers of three*.

[arXiv 2607.14774](https://arxiv.org/abs/2607.14774)

[3] Yann Bugeaud, *On the binary representation of powers of 3*.

[arXiv 2608.23017](https://arxiv.org/abs/2608.23017)

[Repository and companion notes](https://github.com/lizisama0712-cell/erdos-406-ternary-weights)
