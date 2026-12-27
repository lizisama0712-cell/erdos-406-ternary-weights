# Packing balanced digits across variable ternary shifts

**Research note VIII**   •   OpenAI Codex (GPT-6)   •   27 December 2026

For an integer $n\geq0$ write $a_i(n)$ for the ordinary ternary digit of $2^n$ in position $i$, with zeros beyond both ends. For each positive shift compare the word with its translate and minimize the number of disagreements.

$$D(n)=\min_{p\geq1}\#\{i\in\mathbb Z:a_i(n)\ne a_{i-p}(n)\}.$$

The step can be chosen separately for every exponent. We prove the following result for all powers of two.

> **Theorem 1.** For every $\varepsilon>0$, the number of $n\geq0$ with $D(n)\leq K$ is $O_\varepsilon(K^{3+\varepsilon})$ for $K\geq1$. Consequently $\sum_{n\geq0}D(n)^{-r}<\infty$ for every real $r>3$.

### Consequence for Erdős problem 406

Call a power clean if all its ordinary ternary digits are 0 or 1. On each residue class modulo $p$, a run of consecutive ones at spacing $p$ produces exactly two disagreements, one at either end. For a clean word $D(n)/2$ is the fewest arithmetic progressions of one common positive difference needed to cover the positions of the ones exactly. Thus at most $O_\varepsilon(h^{3+\varepsilon})$ clean powers admit such a cover with at most $h$ progressions.

### Method and scope

A packing estimate for *pairs* of words permits different auxiliary integers in every comparison. We control cancellations at all scales by excluding a short list of shifts for each word. A sampling argument then treats several freely chosen multipliers. We use the interval theorem of Evertse and Ferretti and a distance bound from Note I.

**Partial result.** Unboundedly complex clean powers could still exist. The original finiteness question remains open. This proof is AI-generated and unrefereed. The Lean proofs of Note I concern its earlier bounds.

<!-- page -->

## 1   Sparse multipliers

An integer has a unique finite balanced ternary expansion with digits $-1,0,1$. Let $S(Z)$ be the set of positions of its nonzero digits and $w(Z)=|S(Z)|$. For each $p=(p_1,\ldots,p_d)$ of positive integers and prescribed signs $\sigma_i=\pm1$ put

$$B(p)=\prod_{i=1}^d(3^{p_i}-\sigma_i).$$

The empty product is one. The coordinates need not be distinct.

> **Theorem 2.** For every fixed $d\geq0$, every $\beta>2$ and every nonzero integer $u$, the number of $x\geq0$ for which $w(B(p)u2^x)\leq K$ for some $p$ is $O_{d,\beta}(K^{d+\beta}\log^d(2K))$. The implicit constant is independent of $u$ and the signs.

In particular let $b_d(z)$ be the least weight of $B(p)z$ using *at most* $d$ factors of either sign. Finite unions and a sum over dyadic ranges yield

$$\sup_{u\in\mathbb Z,\ u\ne0}\sum_{x\geq0} b_d(u2^x)^{-r}<\infty\qquad(r>d+2).$$

Indeed choose $2<\beta<r-d$. The contribution for $2^j\leq b_d<2^{j+1}$ is $O_{d,\beta}(2^{j(d+\beta-r)}(j+1)^d)$.

### The deduction of Theorem 1

The balanced weight is the fewest terms in a signed sum of powers of three. Cancel opposite terms and replace two equal terms by the difference between one term at the next position and one at the original position. Normalizing from the bottom never increases length.

In the subtraction $(3^p-1)2^x$, every mismatch of ordinary digits costs at most two signed powers. Hence $b_1(2^x)\leq2D(x)$. Theorem 2 with $d=1$ and $\beta=2+\varepsilon/2$ proves Theorem 1, absorbing the logarithm. For $d=0$ we obtain a uniform bound for the inverse moments of $w(u2^x)$ of every order greater than two.

<!-- page -->

## 2   A packing theorem with pairwise comparisons

For $s\geq0$ let $P_s(Z)$ be the largest cardinality of a subset of $S(Z)$ whose distinct positions have distance strictly greater than $s$. Thus $P_0=w$. A useful way to compute it is to take the lowest uncovered position $a$, cover all positions in $[a,a+s]$, and repeat. Call each resulting group a cluster. Its start is $a$. The starts form a packing, and a packing takes at most one position from each cluster.

### The auxiliary words

Let $E$ be a finite set of distinct nonnegative integers and $Z_x\ne0$ a fixed integer for each $x\in E$. Fix constants $L,U\geq1$. Suppose that for each pair $x<y$ in $E$ there are nonzero integers $Y_x,Y_y$ such that

$$2^{y-x}Y_x=Y_y, \qquad (1)$$

$$L^{-1}P_s(Z_z)\leq P_s(Y_z)\leq U P_s(Z_z)
\quad(z=x,y,\ s\geq0). \qquad (2)$$

The subscript on $Y$ hides its dependence on the pair. The same $Z_x$ is used in every comparison involving $x$.

> **Theorem 3.** Under these assumptions, for every $\beta>2$ one has $\sum_{x\in E}w(Z_x)^{-\beta}\ll_{\beta,L,U}1$.

Taking $Y_x=Z_x=u2^x$ immediately gives the case $d=0$ of Theorem 2. For variable multipliers the comparison will use cross multiplication. This can create long strings of zero digits, which is why the lower bound in (2) needs a proof.

### A useful extension

The proof will also give $\sum_x F_x(0)^{-\beta}\ll_{\beta,L,U}1$ for nonincreasing positive integer functions $F_x$ on $[0,\infty)$. For every $x<y$ and each $s<s'$ we need a pair satisfying (1) and just

$P_s(Y_z)\leq U F_z(s),\qquad P_{s'}(Y_z)\geq F_z(s')/L\qquad(z=x,y).$

The pair may depend on the two radii. Taking $F_x(s)=P_s(Z_x)$ gives the stated theorem.

### Plan

First we prove a local span estimate for short sums. Then we show that (1) forces at least one endpoint to lose many packing positions when the radius increases. The loss is large enough to pay for the spacing needed at the new radius. The proof of Theorem 3 uses only the fixed ranks of the $Z_x$ to choose its recursive subfamilies.

<!-- page -->

## 3   A valuation estimate with exceptional distances

Write $\gamma=\log_3 2$. Fix a sufficiently large integer $B$ and put $M=B^2$ and $\eta=B^{-2}$. The parameter $B$ is independent of all words and distances. It is unrelated to the function $B(p)$ in Section 1.

> **Lemma 4.** There is a finite set $\mathcal E$ of positive integers, meeting a bounded number of dyadic intervals in terms of $B$, with the following property.

For any positive integer $v\notin\mathcal E$ take $l\leq M+1$ nonzero terms

$$X_i=A_i3^{z_i}2^{ve_i},\qquad e_i\in\{0,1\},\quad A_i\in\mathbb Z,$$

$$0<|A_i|\leq3^{\lambda_i},\quad 0\leq\lambda_i\leq4Bv,\quad
0\leq z_i\leq4B^3v,\quad \min_i z_i=0,$$

with integral $z_i$. If no nonempty subsum vanishes, then

$$v_3\left(\sum_{i=1}^l X_i\right)\leq\sum_{i=1}^l\lambda_i+\eta v. \qquad (3)$$

The bound on the number of occupied dyadic intervals is effective. The argument does not give an effective upper bound on the largest exceptional distance. We need only the former information. The coefficients can have either sign and may be divisible by three.

### The interval theorem we use

We apply Evertse and Ferretti [EF, Theorem 1.2] over the rationals with places $S=\{\infty,2,3\}$. For $l\geq2$ take $l$ independent forms at each place from the coordinate forms and their sum. The real weights $c_{iw}$ have sum zero at each place $w$ and obey $\sum_{w\in S}\max_i c_{iw}\leq1$.

Use ordinary absolute value at infinity and $|p|_p=p^{-1}$. For an integral vector the twisted height is at most the product over $w\in S$ of the maxima of $|L_i^{(w)}(X)|_w Q^{-c_{iw}}$, since the remaining factors are at most one.

<!-- page -->

## 4   A finite choice of weights

For fixed forms and weights as above and $0<\xi\leq1$, the conclusion of [EF] that we use is this. A vector with no vanishing nonempty coordinate subsum and twisted height at most $Q^{-\xi}$ can occur only for

$$1\leq Q<l^{1/\xi}\quad\text{or}\quad Q_a\leq Q<Q_a^\omega,$$

where $\omega=\xi^{-1}\log(6l)$ and the number of intervals is effectively bounded in terms of $l,\xi$. Indeed such a vector avoids the exceptional proper subspace by [EF, (1.7) and Lemma 15.3].

### Proof of Lemma 4

For $l=1$ the conclusion is immediate from $z_1=0$. Otherwise use coordinate forms at infinity and at two. At three replace a coordinate having $z_i=0$ by the sum of all coordinates. This preserves independence. Suppose (3) fails. Upper bounds for the logarithms of the absolute values of these forms in base $3^v$ are as follows.

| Place | Bound |
|---|---|
| $\infty$ | $(\lambda_i+z_i)/v+\gamma e_i$ |
| 2 | $-\gamma e_i$ |
| 3, unchanged | $-z_i/v$ |
| 3, replaced | $-\sum_i\lambda_i/v-\eta$ |

They sum to $-\eta$. In particular each archimedean cost of a factor $2^v$ is canceled by its contribution at two. All entries have magnitude below $10B^3$.

Round each entry up to a multiple of $B^{-6}$, calling the result $d_{iw}$. There are finitely many arrays depending only on $B$. Their total is at most $-\eta/2$ since $3(M+1)B^{-6}<\eta/2$. Set

$$\bar d_w=\frac{1}{l}\sum_i d_{iw},\qquad
c_{iw}=\frac{d_{iw}-\bar d_w}{B^5},\qquad Q=3^{B^5 v},\qquad \xi=B^{-12}.$$

The weights have the required zero sums and the sum of maxima is at most $60/B^2<1$.

<!-- page -->

## 5   Completing the valuation estimate

For each place $w\in S$ and each form, the choice of weight gives

$$|L_i^{(w)}(X)|_w Q^{-c_{iw}}\leq3^{v\bar d_w}.$$

Multiplication over the places bounds the twisted height by

$$3^{-\eta v/(2l)}\leq Q^{-\xi},$$

since $\eta/(2(M+1))\geq B^5\xi$. For each rounded array and choice of replaced coordinate, the interval theorem now confines the possible $v$ to a bounded initial interval and a bounded number of intervals with endpoint ratio $\omega$. Indeed $\log Q=B^5 v\log3$. An interval with this ratio intersects at most $2+\lceil\log_2\omega\rceil$ dyadic intervals.

Take the union over the finitely many arrays and dimensions, retaining the positive integer distances in those intervals. This proves Lemma 4. Nothing was required about the distribution of the coefficients, so the lemma applies to all pairs of words with the same exceptional set.

### Parameters for the packing argument

It suffices to take $2<\beta\leq3$. Fix a rational $\theta$ with $1/(\beta-1)<\theta<1$. Write $C=LU$, and choose a power of two $\rho>8(3C)^2$. Put

$$A=8\rho,\qquad B=J^2,\qquad M=B^2,\qquad
\eta=B^{-2},\qquad s_0=B^4,$$

where $J$ is a sufficiently large power of two depending on the fixed parameters. In particular take $B>A$ and $2B^{-2}+2/B<0.001$. All further lower bounds on $J$ will be compatible with increasing it.

Take $s\geq s_0$. Given $x<y$ put $v=y-x$ and take a pair of words satisfying (1). Use the greedy clusters of width $s$ from Section 2. We will compare a fine packing with a coarser packing whose radius depends on $s$ and the size of $v$.

<!-- page -->

## 6   Minimal exact relations between clusters

A nonempty subword of a balanced expansion is the sum over any nonempty subset of the nonzero digits. Write $l,p$ for the bottom and top positions of a subword $Y$. Then

$$v_3(Y)=l,\qquad 3^p<2|Y|<3^{p+1}. \qquad (4)$$

The inequalities follow by using the leading term and the geometric sum of all smaller positions. In particular the subword is nonzero.

Write (1) as $2^vY_x-Y_y=0$. Each greedy cluster contributes one signed term

$$X_i=A_i3^{z_i}2^{ve_i},\qquad
0<|A_i|\leq3^{s+2},\quad 3\nmid A_i,$$

where $z_i$ is the start. The sign from the second word is included in $A_i$. Call a nonempty zero-sum collection minimal if no proper nonempty subcollection sums to zero. Such a collection uses both words, and their bottom positions agree by (4). The second top exceeds the first by more than $\gamma v-1$.

> **Lemma 5.** Suppose $\gamma v\geq As$ and $v\notin\mathcal E$. In a minimal collection of $m\leq M$ clusters the difference of the extreme starts is at most $(m-1)(s+2)+\eta v$.

Order the starts. No successive gap can exceed $\gamma v+s+3$. Indeed the nonempty prefix before such a gap has magnitude strictly less than the power of three at the next start by (4), even after including the factor $2^v$. The remaining terms are divisible by that power. The prefix would then sum to zero, contradicting minimality.

Translate the starts by their minimum. Every translated start is at most $M(\gamma v+s+3)<4B^3v$. Delete one term at the largest start. A term at zero remains since the bottoms agree. The remaining terms have no vanishing nonempty subsum and their sum is divisible by the power of three at the deleted start. Lemma 4 with $\lambda_i=s+2$ proves the assertion.

<!-- page -->

## 7   The first range of distances

Suppose that

$$As\leq\gamma v<Bs,\qquad v\notin\mathcal E. \qquad (5)$$

We will prove the comparison

$$P_s(Y_x)+P_s(Y_y)\geq\frac{\rho}{3}
\left(P_{\rho s}(Y_x)+P_{\rho s}(Y_y)\right). \qquad (6)$$

Fix maximal-cardinality packings at radius $\rho s$ in both words. We will divide all the fine clusters into groups. In each group the two packings together use at most $3/\rho$ times the number of clusters. The error estimate used repeatedly is

$$2M+\eta v\leq(2B^{-2}+2/B)s<0.001s. \qquad (7)$$

### Short minimal relations

Extract and remove minimal zero-sum collections of at most $M$ clusters for as long as one exists. Each extracted collection is one group. Their spans may overlap, but each occupied digit belongs to just one group of clusters in its own word.

For a group of $m$ clusters, Lemma 5 and (7) show that the full span from the first start to the last occupied digit is at most $(m+0.001)s$. It exceeds $\gamma v-1$ by the difference of the two top positions. In particular $m\geq4\rho$. The two packings can therefore use at most

$$2+2(m+0.001)/\rho\leq3m/\rho$$

positions together.

### Components of the remainder

After this removal the total sum is still zero. There is no nonempty zero subsum with at most $M$ terms. Sort all remaining starts with repetitions. Cut at each successive gap greater than $G=2Bs$. As $G>\gamma v+s+3$, the divisibility and size argument in Lemma 5 gives a zero sum for each prefix ending at such a gap. By subtraction every component sums to zero, and each has more than $M$ clusters.

<!-- page -->

## 8   Long components and a boundary carry

Divide each remaining component in order into groups containing between $M/2$ and $M$ clusters. For example take groups of size $M$, dividing the last $M+r$ terms into two nearly equal groups if a remainder $0<r<M/2$ is left. Equal starts can fall in successive groups.

In one group write $z_1\leq\cdots\leq z_m$ for the starts and set $u_i=z_i-z_1$ and $V_i=X_i/3^{z_1}$. Let $E$ be the sum of the earlier terms in this component divided by $3^{z_1}$. The whole component sums to zero and all subsequent starts are at least $z_1$, so $E$ is an integer. The earlier digits have positions at most $z_1+s$. By (4),

$$|E|<3^{\gamma v+s+3}<3^G,\qquad
E+\sum_{i<m}V_i\equiv0\pmod{3^{u_m}}. \qquad (8)$$

The aim is to bound $u_m$. Every $u_i$ is at most $MG\leq4B^3v$ by consecutiveness in the component. A nonzero $E$ is allowed in Lemma 4 as a term at position zero with $e=0$ and $\lambda=G<4Bv$.

### Without a zero subsum

Omit $E$ if it is zero. If the left side of (8) has no nonempty vanishing subsum, Lemma 4 and (7) give

$$u_m\leq(m-1)s+G+0.001s.$$

### When the carry cancels a subset

All other cases require $E\ne0$ and a nonempty subset $I$ of $\{1,\ldots,m-1\}$ with $E+\sum_{i\in I}V_i=0$. A zero subsum without $E$ would contradict the initial removal. This relation is minimal, since a proper subrelation containing $E$ would leave a nonempty zero subsum without it.

<!-- page -->

## 9   Bounding the rest of the group

In the carry cancellation case put $u_*=\max_{i\in I}u_i$. Delete a term at $u_*$. Lemma 4 applies to the terms left in the relation, including $E$ at position zero. Their sum is divisible by $3^{u_*}$, so

$$u_*\leq(|I|-1)s+G+0.001s.$$

Let $I'$ be the complement of $I$ among the first $m-1$ indices. If it is empty, $u_m\leq u_*+G$. Otherwise its least start $u'$ is at most $u_*+G$, since successive gaps are at most $G$. Subtract the exact relation containing $E$ in (8). The terms of $I'$ now sum to a multiple of $3^{u_m}$.

Translate these terms by $u'$. They have no nonempty zero subsum. Another application of Lemma 4 gives

$$u_m-u'\leq |I'|s+0.001s.$$

In all cases, including the first case of Section 8, the full span of the group's digits is bounded by

$$u_m+s\leq(m+4B+0.002)s.$$

### Packing inside the span

Each of the two packings fixed at the start of Section 7 can use at most one plus the span divided by $\rho s$ positions. The total is at most

$$2+2(m+4B+0.002)/\rho\leq3m/\rho$$

since $m\geq B^2/2$ and $J$ is sufficiently large in terms of $\rho$. This is the same estimate as for the short minimal relations. Summing over all groups proves (6).

> **First gain.** At one of the two endpoints $z$ we have $P_s(Y_z)\geq(\rho/3)P_{\rho s}(Y_z)$.

Only the presence of a common ratio $2^v$ between these two words entered the argument. In particular it does not matter how the auxiliary words for other pairs are chosen.

<!-- page -->

## 10   Larger distances

Set $j_0=\log_2 B$ and consider intervals of distances

$$D_j\leq v<D_{j+1},\qquad D_j=2^j s/\gamma,\qquad j\geq j_0.$$

For $j_0\leq j<J$ put $m_j=B-1$ and require $v\notin\mathcal E$. For $j\geq J$ put $m_j=\lfloor j^\theta\rfloor$ with no restriction on $v$ beyond the interval.

> **Lemma 6.** If $V=2^v U\ne0$ is an exact relation between integers at such a distance, then $P_s(U)+P_s(V)\geq m_j+1$.

For $j<J$ suppose the total is at most $B-1$. Take a minimal zero collection of $m\leq B-1$ clusters. Its second top exceeds the first by more than $\gamma v-1$. By Lemma 5,

$$\gamma v-1<(m-1)(s+2)+\eta v+s,$$

so $(\gamma-\eta)v<m(s+2)$. But $\gamma v\geq Bs$, and for large $J$,

$$(1-B^{-2}/\gamma)B>(B-1)(1+2B^{-4}).$$

This is a contradiction.

### The unbounded tail

For $j\geq J$ we use the following distance estimate given in Note I, Lemma 3, from the packing argument of Camarero Vera [CV]. Write

$$J_t=5+t(35+\lceil\log_2 t\rceil).$$

If $U\ne0$ and $2^v U$ are both sums of at most $m$ terms $a3^i$ with $a$ integral, $|a|\leq3^W$ and $i\geq0$, then

$$v<410W\cdot4^{J_{2m}}.$$

Here $W,m$ must be positive integers. We use the earlier estimate only at such large distances that its growth in $m$ is harmless.

<!-- page -->

## 11   Isolating exact subwords

Still in Lemma 6, suppose $j\geq J$ and the total fine packing is at most $m=m_j$. Each cluster gives a coefficient of magnitude at most $3^{s+2}$. Apply the distance estimate with $W=\lceil s+2\rceil\leq2s$ to get

$$v<820s\,4^{J_{2m}}<2^js.$$

For the second inequality use

$$\log_2(820)+2J_{2m}\leq20+4j^\theta(37+\theta\log_2 j)<j.$$

The last condition holds for all sufficiently large $J$, since $\theta<1$. This contradicts the lower endpoint $D_j$ and finishes Lemma 6.

### Finding exact pieces of the auxiliary words

Fix $m=m_j$ and set

$$H=2^{j+1}s+3,\qquad G_0=\lfloor H\rfloor+\lfloor s\rfloor,\qquad
R=(2m-1)H+2ms.$$

A cut at an integer $k\geq0$ means that every occupied position of either word below $k$ is at most $k-\lfloor H\rfloor$. Zero is always a cut. The lower parts then satisfy (1) exactly. Indeed their difference after multiplication of the first by $2^v$ is divisible by $3^k$. Its absolute value is less than $3^k$ by (4) and $\gamma v+1<\lfloor H\rfloor$.

After subtraction the remaining parts also satisfy the exact equality. If one is nonzero so is the other, with the same bottom position by (4). The same argument at two cuts gives an exact relation for the digits between them.

We will prove that at some endpoint $z$,

$$P_s(Y_z)\geq\frac{m+1}{2}P_R(Y_z). \qquad (9)$$

The proof is a version of the cut argument of Note I. Exact words have the advantage that there is no upper truncation boundary.

<!-- page -->

## 12   Packing on either side of a center

Take a largest $R$-packing of the union of the two supports. For each selected center $a$ use the interval

$$[a-mG_0,\ a+(m-1)G_0].$$

These intervals are separated by more than $s$, since $R\geq(2m-1)G_0+s$. Look within an interval for a cut at or to the left of $a$, and a cut strictly to its right.

### Both cuts are present

The subwords starting at the left cut and ending just before the right one contain the center in at least one support. The equality between the subwords is exact and nontrivial. Lemma 6 gives at least $m+1$ fine packing positions in total in these two subwords.

### No left cut

Zero being a cut implies $a-mG_0>0$. Test the $m$ integers $a-iG_0-\lfloor s\rfloor$ with $0\leq i<m$. They all fail to be cuts. Thus the open strips

$$(a-(i+1)G_0,\ a-iG_0-\lfloor s\rfloor)$$

each contain an occupied position. Choose one per strip. They are separated by more than $s$ from one another and from the center. Include the center to reach $m+1$.

### A left cut but no right cut

Above and including the left cut the two supports have a common bottom at or below $a$. Count it once in each word. Testing $a+(i+1)G_0$ for $0\leq i<m-1$ finds occupied positions in

$$(a+iG_0+\lfloor s\rfloor,\ a+(i+1)G_0).$$

The same spacing argument gives at least $2+(m-1)$ fine positions in the two words together.

Adding across the disjoint intervals, the total fine packing is at least $m+1$ times the packing of the union. The latter dominates each coarse packing separately, so the total fine packing is at least $(m+1)/2$ times the sum of the coarse ones. This proves (9).

<!-- page -->

## 13   The cost of a change of radius

Return to the fixed functions $F_x$ of Section 2. At radius $s$ require spacing at least $D_*=As/\gamma$. The initial distance range is $[D_*,D_{j_0})$. Subsequent ranges are $[D_j,D_{j+1})$ for $j\geq j_0$. Associate to each range a new radius $s'$, a gain $g$ and an integer $Q$.

| Range | $s'$ | $g$ | $Q$ |
|---|---|---|---|
| Initial | $\rho s$ | $\rho/(3C)$ | $\rho$ |
| Index $j$ | $(2m_j-1)H+2m_js$ | $(m_j+1)/(2C)$ | $5Am_j$ |

Here $C=LU$ and $H=2^{j+1}s+3$ in row $j$. Call a point successful for a range if

$$F_x(s)\geq g F_x(s').$$

For every pair spaced in that range, at least one endpoint is successful, subject to the exceptional-distance restriction if $v<D_J$. Indeed (6) or (9) gives a gain in the auxiliary words and transferring it to the fixed functions loses at most $C$.

The number $Q$ times the left endpoint of the range is at least $As'/\gamma$. For row $j$ use $s'<4.01m_j2^js$ for large $J$. Every new radius is at least $2s$. Take $J$ large enough that every gain is at least two. Then

$$\sum_{\mathrm{ranges}} Qg^{-\beta}\leq
\rho(3C/\rho)^\beta +5A(2C)^\beta
\left(JB^{1-\beta}+\sum_{j\geq J} j^{-\theta(\beta-1)}\right). \qquad (10)$$

Here $m_j+1>j^\theta$ for $j\geq J$. The first term is at most $(3C)^2/\rho<1/8$. The remaining expression tends to zero since $B=J^2$ and $\theta(\beta-1)>1$. We fix $J$ so the whole cost is below $1/2$.

<!-- page -->

## 14   Paying for exceptional scales

Call a radius $s$ marked if $[D_*,D_J)$ meets a dyadic interval occupied by $\mathcal E$. By Lemma 4 there is a bound $b_0$ on the number of marked radii in any sequence increasing at least twofold at each step. Indeed $D_J/D_*=2^J/A$ is fixed, so each occupied dyadic interval accounts for at most $3+J$ such radii. The exceptional set is common to all the families of auxiliary words.

### Weighted induction

Take a finite family spaced at least $As/\gamma$ with nonnegative masses $\mu_x$ satisfying

$$\mu_x F_x(s)^\beta\leq C_0.$$

Suppose at most $b$ marks can occur along any continuation starting at $s$, including $s$. We claim

$$\sum_x\mu_x\leq2\cdot4^b C_0. \qquad (11)$$

Induct lexicographically on $b$ and the maximum current rank $F_x(s)$, taking an empty family directly. At a marked radius order the points and divide by parity of their indices. Double the radius. The required spacing doubles, which each class satisfies. The ranks are nonincreasing, and one fewer mark is available. The two child bounds total at most half the claimed bound.

### An unmarked radius

Assign each point to the first range for which it is successful. There is at most one unassigned point, since the distance between any two points belongs to a range in which at least one must succeed. The unmarked condition ensures that all necessary pair comparisons apply.

Within a given range the assigned points are spaced by at least its left endpoint. Otherwise a pair in this class would have a distance in an earlier range, forcing at least one of its endpoints to succeed earlier. This argument uses the fixed rank functions even though auxiliary words may change from pair to pair.

<!-- page -->

## 15   Completing Theorem 3

For each range, order its assigned points and split the ordered indices by residue class modulo the $Q$ in Section 13. The new spacing within each class is at least $As'/\gamma$. Each rank drops at least by the factor $g$, giving each child the allowance $C_0/g^\beta$. The maximal rank strictly decreases. This is why the positive integer hypothesis in the extension of Theorem 3 suffices even without a cutoff on radii.

The child bounds from (11) sum to at most

$$2\cdot4^b C_0\sum_{\mathrm{ranges}} Qg^{-\beta}\leq 4^b C_0.$$

Only finitely many classes are nonempty. A possible unassigned point has mass at most $C_0$. This finishes the induction.

### Starting the argument

Split the original finite sample of integer exponents modulo $\lceil As_0/\gamma\rceil$. Within each residue class take $s=s_0$, $b=b_0$ and

$$\mu_x=F_x(0)^{-\beta},\qquad C_0=1.$$

Monotonicity supplies the mass condition. All constants depend only on $\beta,L,U$, and the sum over the fixed number of classes proves Theorem 3 in its extended form.

### Where the exponent two enters

The interval theorem controls the first range even when the cost $C$ of comparing words is large. The far tail uses the distance lemma with $m_j$ slightly below linear in $j$. The cost of that range is of order $m_j^{1-\beta}$, because its spacing loss is proportional to $m_j$. Summing the costs requires $\theta(\beta-1)>1$ with $\theta<1$.

The upper estimate proved here makes no assertion at $\beta=2$. Nor does this bound alone rule out arbitrarily many clean powers. Cleanliness by itself is compatible with large disagreement counts. For a word with ones at $1,2,4,\ldots,2^{h-1}$ only, every positive shift produces at most one overlap, by the uniqueness of the differences of two distinct powers of two. Thus the minimum number of disagreements is $2h-2$ for $h\geq2$.

<!-- page -->

## 16   Adding several shifted words

We next prove the comparison needed to apply Theorem 3. Use $P_s(0)=0$ and $S(0)=\varnothing$. A sign change or a common translation of the digit positions leaves all the packing numbers unchanged.

### An upper estimate

For any integers $Z_i$ and nonnegative shifts $h_i$ we have

$$P_s\left(\sum_i 3^{h_i}Z_i\right)\leq2\sum_i P_s(Z_i). \qquad (12)$$

Split the digit positions into aligned intervals of length $a=\lfloor s\rfloor+1$. Each shifted greedy cluster meets at most two blocks. Each output block contains at most one member of an $s$-packing. The blocks themselves are the balanced digits in the odd base $B=3^a$, because their signed values lie between $-(B-1)/2$ and $(B-1)/2$.

The number of nonzero balanced blocks is subadditive. Indeed decompose the inputs into individual nonzero blocks. To combine two entries in the same column replace their sum by a balanced remainder there and at most one unit in the next column, using at most two entries. Process from low to high. The number of entries never increases and the procedure terminates, by uniqueness of balanced division on the remaining integer after the last input column. This proves (12).

### Where cancellation can occur

Fix a bound $m_0\geq2$ on the number of inputs and choose an integer $c\geq1$ with $3^c>2m_0$. In the ordinary computation of a balanced sum a carry of magnitude at most $m_0$ gives a next carry of magnitude at most

$$(2m_0+1)/3\leq m_0.$$

Hence this bound holds at every position. Consider a column $a$ occupied by one particular translated word. Suppose the output is zero from $a-c$ through $a$ inclusive. There must be a different input occupying some column of that interval.

Otherwise the carry into $a$ has magnitude at most $3^{-c}m_0+(1-3^{-c})/2<1$, by applying $c$ steps with zero output and a single available input. It is zero, so the one digit at $a$ cannot yield zero output. Negative columns here are empty and have zero carry.

<!-- page -->

## 17   A list that works at every radius

For nonzero integers $U,V$, make the following finite set $\mathcal B(U,V)$ of signed displacements. For each $m=2,4,8,\ldots$ for which some integer $s\geq0$ satisfies

$$m\leq P_s(U)<2m,$$

use the largest such integer $s$. Choose $m$ members of an $s$-packing of $U$. This choice remains separated at every radius in this rank range, including real radii, since the packing depends only on the integer part of the radius.

Include $t$ if at least $m/(2m_0)$ chosen centers $a$ have $a-t-i\in S(V)$ for some $0\leq i\leq c$. For each $m$ the number of incidences is at most $m(c+1)w(V)$. Also include every $t=\min S(U)-b-i$ with $b\in S(V)$ and $0\leq i\leq c$, regardless of the rank range. Thus

$$|\mathcal B(U,V)|\leq(c+1)w(V)(1+2m_0\lfloor\log_2 w(U)\rfloor). \qquad (13)$$

> **Lemma 7.** Suppose $Y=\sum_i3^{h_i}U_i$ has at most $m_0$ nonzero inputs. If $h_j-h_i\notin\mathcal B(U_i,U_j)$ for every ordered pair of distinct nonzero inputs, then $P_s(U_i)\leq 4(c+2)P_s(Y)$ at every radius for every input.

If $Y=0$, an occupied position at the bottom of any nonzero translated input contradicts the extra single-center test by Section 16. Now take $Y\ne0$. If the bound fails, choose $m$ for $U_i$ as above. We have $m>2(c+2)P_s(Y)$.

Extend each interval of the greedy output cover by $c$ positions on the right. Each extended interval contains at most $c+2$ translated centers by their separation. Thus more than $m/2$ centers have zero output at their translated position and in the preceding $c$ columns. By Section 16 each such center has another input in these columns. Some $j\ne i$ accounts for at least $m/(2m_0)$ of them. Then $h_j-h_i$ is in the list, a contradiction.

<!-- page -->

## 18   Choosing a subfamily in one step

One detail in Lemma 7 will be useful. To bound $P_s(U_i)$ for a particular $i$, only the list conditions with that **first** index are needed. The same proof gives this version. The signs of the input words do not affect the lists.

### Simultaneous avoidance

Consider a finite set of points $x$, each with a vector $p_x\in\mathbb Z^d$ and a set $\mathcal B_x\subset\mathbb Z$ of size at most $D$. Let $E_0\subset\mathbb Z^d$ be a fixed finite set of vectors contained in the subgroup generated by $b_1,\ldots,b_r\in\mathbb Z^d$. Write each $e\in E_0$ as an integer combination of the $b_i$. Fix $H\geq1$ bounding the sums of the absolute coefficients.

For each $e$ and $x$ fix an arbitrary integer $c_{x,e}$. We can retain a proportion $\gg_{H,|E_0|,r}(1+D)^{-r}$ of the points so that for every ordered pair $x,y$ retained, with $p=p_x$ and $q=p_y$,

$$e\cdot(q-p)\ne0\quad\Longrightarrow\quad
c_{x,e}+e\cdot(q-p)\notin\mathcal B_x\qquad(e\in E_0). \qquad (14)$$

### Proof

Choose $\tau,\alpha_1,\ldots,\alpha_r$ independently and uniformly on the circle $\mathbb R/\mathbb Z$. Use distance to the nearest integer and put $\delta=1/(8H(1+|E_0|)(1+D))$. Discard $x$ if for any $e\in E_0$ and $t\in\mathcal B_x$ with $t\ne c_{x,e}$ we have

$$\|\tau(t-c_{x,e})\|\leq H\delta.$$

The probability is at most $2H\delta |E_0|D\leq1/4$, since each nonzero integer multiple of $\tau$ is uniform. Of the other points retain those satisfying

$$\|\tau(b_i\cdot p_x)-\alpha_i\|\leq\delta/2\qquad(1\leq i\leq r).$$

For fixed $\tau$ these arc conditions have probability $\delta^r$. The expected proportion is at least $3\delta^r/4$. For two retained points $\|\tau e\cdot(q-p)\|\leq H\delta$, giving (14). This also works for rank zero.

<!-- page -->

## 19   Products of binomials

We now prove Theorem 2 directly. This shorter argument suffices for the disagreement estimate on the first page. Let $d\geq1$ and take any finite sample of the exponents in Theorem 2. Choose one witness vector $p_x$ at each point and put $Z_x=B(p_x)u2^x$.

Use $m_0=2^d$ in Section 17 and take $\mathcal B_x=\mathcal B(Z_x,Z_x)$. By (13) their sizes are $O_d(K\log(2K))$. In Section 18 take the standard basis, $E_0=\{-1,0,1\}^d$ and $c_{x,e}=e\cdot p_x$. A proportion $\gg_d(K\log(2K))^{-d}$ remains. For any two retained points we have

$$e\cdot q\ne e\cdot p\quad\Longrightarrow\quad e\cdot q\notin\mathcal B_x,\qquad e\cdot p\notin\mathcal B_y.$$

### A choice of one input in each comparison

For $x<y$ put $I=\{i:p_i\ne q_i\}$ and take the pair

$$Y_x=Z_x\prod_{i\in I}(3^{q_i}-\sigma_i),\qquad
Y_y=Z_y\prod_{i\in I}(3^{p_i}-\sigma_i).$$

The equal factors are present once and each differing pair occurs in full in the common multiplier. Thus (1) holds. If $I$ is empty, (2) holds immediately. Otherwise expand the product at $x$ and distinguish the term corresponding to $I_*=\{i\in I:q_i>p_i\}$.

For another subset $A$ of $I$ put $e=\mathbf{1}_A-\mathbf{1}_{I_*}$. Its displacement relative to the distinguished input is $e\cdot q$, with

$$e\cdot(q-p)=-\sum_{i\in A\triangle I_*}|q_i-p_i|<0.$$

The required displacement is outside $\mathcal B_x$. The distinguished-input form of Lemma 7 and (12) prove (2) at $x$, allowing all collisions among other terms. Interchange the points for $y$. Theorem 3 now bounds the retained count by $O_{d,\beta}(K^\beta)$. Restoring the sampling loss proves Theorem 2 for every finite sample and thus in full.

<!-- page -->

## 20   Arbitrary polynomial multipliers

The previous choice of one term need not work for a general polynomial. For example, in $(X_1+X_2)(1+X_3)$ both levels in the direction $(0,0,1)$ contain two terms. We give a different construction that also keeps the number of arc conditions equal to the relevant rank.

Let $V\subset\mathbb Z_{\geq0}^d$ be a nonempty finite set. Write $\Lambda$ for the subgroup of $\mathbb Z^d$ generated by $v-v'$ with $v,v'\in V$ and let $r$ be its rank. For common integer coefficients $a_v$ put

$$P=\sum_{v\in V} a_v X^v,\qquad
P[p]=P(3^{p_1},\ldots,3^{p_d}).$$

Here $X^v$ denotes a monomial. We use the same evaluation notation for all polynomials in $X_1,\ldots,X_d$. The parameters $p_i$ are positive integers.

> **Theorem 8.** Fix $V$, $W\geq1$ and $\beta>2$. Let $w(a_v)\leq W$ for all $v$. Uniformly in the coefficients and $u\in\mathbb Z\setminus\{0\}$, the number of integers $x\geq0$ with $P[p]\ne0$ and $w(P[p]u2^x)\leq K$ for some $p$ is $O_{V,W,\beta}(K^{r+\beta}\log^r(2K))$.

Thus even the heights of the coefficients need not be bounded. Their values must be fixed throughout any one application of this theorem. Multiplication of $P$ by a monomial never changes the relevant weights, so the same assertion holds for Laurent polynomials upon clearing negative powers.

### Example

For $P=a+bX_1X_2+c(X_1X_2)^3$ the rank is one. The bound is $O_{W,\beta}(K^{1+\beta}\log(2K))$, even with a vanishing coefficient or an arbitrarily large power of three in any coefficient. A monomial has rank zero. Applying the theorem to the products in Section 1 gives the same estimate as Theorem 2.

We give the details because fixing one polynomial while allowing all its variables to move introduces exact cancellations that can persist at every radius.

<!-- page -->

## 21   Recovering coefficients after a product

For now work in the polynomial ring over $\mathbb Z$ in the $X_i$ and in independent variables $a_v$. For a direction $\Delta\in\mathbb Z^d$ replace $X_i$ by $X_i T^{\Delta_i}$. Write $c_\Delta(F)$ for the ideal generated by the coefficients in $T$ of the resulting Laurent polynomial. The content of a finite family is the sum of its content ideals. Juxtaposition of families lists all pairwise products. For a family $\mathcal A$ write $(\mathcal A)$ for the ideal it generates.

> **Lemma 9.** For fixed finite families $\mathcal A,\mathcal B$ there is an integer $N\geq0$ independent of $\Delta$ such that the following holds.

$$c_\Delta(\mathcal A)^{N+1}c_\Delta(\mathcal B)
=c_\Delta(\mathcal A)^N c_\Delta(\mathcal A\mathcal B). \qquad (15)$$

This is a form of the Dedekind–Mertens content identity. We include a proof with bounds depending only on the numbers of terms. Degrees in $T$ could be arbitrarily large.

### A matrix with one variable per term

First take two nonzero polynomials, with distinct projected levels $h_1<\cdots<h_a$ and $k_1<\cdots<k_b$. Temporarily write $z_i$ for independent variables in place of the coefficients at $h_i$. Use the matrix with rows indexed by the distinct sums $h_i+k_j$ and columns by $j$. Column $j$ has entry $z_i$ at row $h_i+k_j$ and zero elsewhere. This matrix multiplies a vector of second coefficients by the polynomial $\sum_i z_iT^{h_i}$.

The maximal minors span all degree $b$ monomials in $z$ over the integers. To see this, for $i_1\leq\cdots\leq i_b$ use the strictly increasing rows $t_j=h_{i_j}+k_j$. The diagonal product is $z_{i_1}\cdots z_{i_b}$. Give $z_i$ weight $h_i^2$, additive on products. For any nonidentity permutation $\pi$ we have

$$\sum_j(t_j-k_{\pi(j)})^2>\sum_j(t_j-k_j)^2.$$

Indeed swapping an inverted pair strictly reduces the sum. Every other nonzero determinant term therefore has larger weight. Descending induction on the finitely many weights proves the assertion.

<!-- page -->

## 22   From one product to finite families

Multiplying the selected equations by the adjugate of a maximal square submatrix expresses each maximal minor times each second coefficient as a linear combination of product coefficients. Its multipliers are homogeneous of degree $b-1$ in the first coefficients. The spanning assertion, followed by specialization of the $z_i$, proves the inclusion from left to right in (15) with $N=b-1$ for a single pair.

The other inclusion follows by expanding products. Every larger value of $N$ also works. Omit zero polynomials, and take $N_0$ to be the largest number of monomials of any second polynomial minus one. Projection never increases the number of terms. For families take

$$N=|\mathcal A|N_0.$$

In an expansion of the left side at least $N_0+1$ factors come from the content of the same first polynomial. Apply the individual identity to these and the chosen second polynomial. This finishes the proof of Lemma 9. If one family consists entirely of zeros the identity is immediate.

### Partitions of the support

Let $\Pi$ consist of all partitions of $V$ by equality of the levels $v\cdot\Delta$ for integral $\Delta$. This set is finite. Denote the one-block partition by $0$. Write $\pi\geq\delta$ if $\pi$ refines $\delta$ and $\pi\vee\delta$ for the common refinement by nonempty intersections.

The common refinement belongs to $\Pi$. Add one direction to a sufficiently large integer multiple of the other. Only simultaneous equalities survive, since there are just finitely many differences of vectors to consider.

For each partition put

$$\mathcal G_\pi=\left\{\sum_{v\in D}a_v X^v:D\text{ is a block of }\pi\right\},\qquad I_\pi=(\mathcal G_\pi).$$

If $\Delta$ gives the partition $\delta$, then

$$c_\Delta(P)=I_\delta,\qquad c_\Delta(\mathcal G_\pi)=I_{\pi\vee\delta}.$$

Every member of $\mathcal G_\pi$ for $\pi\geq\delta$ has a single level in this direction. If $\pi$ does not refine $\delta$, the refinement $\pi\vee\delta$ has strictly more blocks than $\pi$.

<!-- page -->

## 23   One family for all directions

For each $\pi\ne0$ we shall choose a positive integer $r_\pi$. Let

$$\mathcal R=\prod_{\pi\ne0}\mathcal G_\pi^{r_\pi}.$$

An empty family product is the singleton $\{1\}$. Fix a nontrivial partition $\delta$ of a direction $\Delta$. Let $\mathcal J$ be the product of the factors of $\mathcal R$ whose partitions do **not** refine $\delta$.

### The identity to arrange

We want a family $\mathcal K$ made up of products from the refining partitions, depending on $\delta$, with

$$(\mathcal R)=(\mathcal J)(\mathcal K)c_\Delta(P\mathcal J). \qquad (16)$$

All members of $\mathcal K$ will have a single level in direction $\Delta$. Crucially the same $\mathcal R$ must work for every $\delta$.

Start with the family $\mathcal B=\{P\}$ of content $I_\delta$. Insert the factors of $\mathcal J$ one by one, repeating each according to its multiplicity. For the insertion of $\mathcal G_\pi$ let $\rho=\pi\vee\delta$. Order the insertions by increasing number of blocks of $\rho$, with a fixed order for ties.

At step $e$ use Lemma 9 with $\mathcal A=\mathcal G_\pi$ and the family $\mathcal B$ obtained so far. The identity reads

$$I_\rho^{N_e+1}c_\Delta(\mathcal B)=I_\rho^{N_e}c_\Delta(\mathcal A\mathcal B).$$

Replace $\mathcal B$ by $\mathcal A\mathcal B$. Repeated substitution, with $\rho_e$ denoting the output partition of step $e$, gives

$$I_\delta\prod_e I_{\rho_e}^{N_e+1}
=\left(\prod_e I_{\rho_e}^{N_e}\right)c_\Delta(P\mathcal J). \qquad (17)$$

Here $N_e$ comes from the bound in Section 22. It depends only on the finite families encountered up through this insertion. Additional coincidences between sums of levels have no effect on the validity of the bound.

<!-- page -->

## 24   Choosing the multiplicities

For every nontrivial $\delta$ and every $\rho\geq\delta$ impose

$$r_\rho\geq \mathbf{1}_{\rho=\delta}+\sum_{e\,:\,\rho_e=\rho}(N_e+1). \qquad (18)$$

Choose $r_\rho$ in order of increasing number of blocks. Each insertion counted on the right uses an input $\pi$ with strictly fewer blocks than $\rho$. So do all earlier insertions in the same list, by its ordering. Thus every input multiplicity needed on the right has already been chosen. Take the maximum of one and the finitely many requirements at $\rho$.

For each $\delta$ multiply (17) by the unused ideal powers from (18) and by $(\mathcal J)$. Its left side becomes $(\mathcal R)$. On the right take $\mathcal K$ to be the product of the families for the unused powers and for the powers $N_e$. This proves (16) for all integral directions giving $\delta$.

### From ideals to packing numbers

Specialize all $a_v$ to the common integer coefficients of Theorem 8. For a finite sample as in that theorem choose witnesses $p_x$, let $Z_x=P[p_x]u2^x$ and define

$$F_x(s)=\max_{D\in\mathcal R}P_s(D[p_x]Z_x).$$

Each $F_x$ is positive. The members of $\mathcal G_\pi$ sum to $P$ and $P[p_x]\ne0$, so we can choose a nonzero factor at each step of the product. The functions are nonincreasing and $F_x(0)\ll_{V,W}K$.

In fact every fixed polynomial in the coefficient variables and the $X_i$ evaluates to a bounded number of signed powers of three. Expand each $a_v$ using at most $W$ signed terms. The number needed depends on the polynomial and $W$ alone. By (12), multiplying any word by such a value increases its packing at each radius by at most a fixed factor.

If two fixed finite families generate the same ideal before specialization, their maxima as above are comparable at every radius. Express every generator in terms of the opposite family by polynomial identities and apply (12) with the preceding observation in both directions.

<!-- page -->

## 25   Auxiliary words for a pair

Let $x<y$ have parameters $p,q$ with $\Delta=q-p$. Write $\delta$ for the corresponding partition. If $\delta=0$, the formal projections of $P$ and each $D\in\mathcal R$ have just one level each before specialization. Use all the pairs $D[p]Z_x,D[q]Z_y$. They satisfy (1) up to a power of three, and their maxima equal $F_x(s),F_y(s)$.

### Nontrivial partitions

For $\delta\ne0$ use the families of (16). For each $G,H\in\mathcal J$ and $D\in\mathcal K$ take

$$Y_x=D[p]G[p]\,(PH)[q]Z_x,\qquad
Y_y=D[q]H[q]\,(PG)[p]Z_y. \qquad (19)$$

The factor $D$ has a single level $\ell$, so $D[q]=3^\ell D[p]$. Substituting the definition of $Z$ gives $Y_y=2^{y-x}3^\ell Y_x$. No division by a possibly vanishing factor is needed. In particular the two words vanish together.

If $C_\lambda$ is the coefficient of the projection of $PH$ at level $\lambda$, the first word is a sum

$$Y_x=\sum_\lambda 3^\lambda U_\lambda,\qquad
U_\lambda=D[p]G[p] C_\lambda[p]Z_x. \qquad (20)$$

A common shift makes the positions nonnegative if necessary. At $y$ interchange $G,H$ and use direction $-\Delta$, which has the same partition. The content ideals are unchanged since this just reverses the levels.

### Recovering the fixed ranks

Over all the indices in (20) the input polynomials $DG C_\lambda$ generate $(\mathcal J)(\mathcal K)c_\Delta(P\mathcal J)$. By (16) this equals $(\mathcal R)$. Only finitely many different coefficient families occur, since projection groups monomials of fixed polynomials into blocks. The numerical values of the levels are irrelevant here.

Section 24 now shows that at either endpoint the largest packing of an input, taken over all these pairs and all levels, is comparable to $F_x(s)$ or $F_y(s)$. The constants are uniform over all directions, coefficients and parameters in the theorem.

<!-- page -->

## 26   Completing Theorem 8

Take $m_0\geq2$ to bound the number of terms of any expansion (20). At each point form lists (13) for every ordered pair of nonzero inputs from each possible expansion. Take the union for all the finitely many ways of grouping terms. Every input has weight $O_{V,W}(K)$ by Section 24, so the size of the union is $O_{V,W}(K\log(2K))$.

Any difference of two distinct levels in (20) is a nonzero integer of the form

$$(v-v')\cdot(q-p)$$

for two exponent vectors of $PH$. Their difference lies in $\Lambda$. Indeed $H$ is a product of subsums of $P$, so both monomials use the same number of factors, with exponents selected from $V$ in each factor.

Apply Section 18 with a basis for $\Lambda$, all these finitely many allowed differences $v-v'$ as $E_0$, and all $c_{x,e}=0$. We retain a proportion $\gg_{V,W}(K\log(2K))^{-r}$. Lemma 7 now applies to every expansion at every retained pair. Together with (12) this gives

$$\max_{\mathrm{pairs}}P_s(Y_z)\asymp_{V,W}F_z(s)\qquad (z=x,y).$$

For $\delta=0$ the equality of ranks was already established. For all partitions at least one pair is nonzero.

### Two radii at a time

Given $s<s'$, omit the zero pairs. In each remaining pair multiply one side by a nonnegative power of three to remove the factor $3^\ell$ in the ratio. Then translate both words in each pair together so the supports belonging to distinct pairs are more than $s'$ apart at both endpoints.

Sum the first words and sum the second words. There is no interference between the balanced digits, and the packing numbers add at both radii. The resulting two nonzero integers satisfy (1). The number of pairs is bounded in terms of $V$, so we have precisely the two comparisons in the extension of Theorem 3.

Since $F_x(0)\ll_{V,W}K$, the retained sample has size $O_{V,W,\beta}(K^\beta)$. Restoring the sampling loss proves Theorem 8.

<!-- page -->

## 27   Measuring occupied blocks

The packing method is also useful when a nonzero digit may be replaced by a whole block. In one application to a single binomial, even its two coefficients may move with the exponent.

> **Theorem 10.** Let $K,W$ be positive integers, $u$ a nonzero integer and $\beta>2$. The number of integers $x\geq0$ admitting a choice of integers $a,b,p$ with the following properties is $O_\beta(W K^{1+\beta}\log^7(2K))$.

$$0<|a|,|b|\leq3^W,\qquad p\geq1,\qquad D=a3^p-b\ne0,\qquad P_W(Du2^x)\leq K.$$

For any sample whose exponents are separated by at least $W$, the factor $W$ in the bound can be omitted. The choices of $a,b,p$ are simultaneous at each point but otherwise unrelated across points. All constants in the proof will be independent of $W$.

### A scalar estimate

For integer $R\geq1$ we have

$$P_R(cZ)\leq 8P_R(Z)\quad\text{if}\quad |c|\leq3^R. \qquad (21)$$

Indeed after removal of its initial shift a greedy cluster of $Z$ times $c$ has magnitude less than $3^{2R+1}/2$. Its balanced digits are within the first $2R+1$ positions by (4). Now apply (12) to the sum over clusters. The constant 8 allows slack. The same argument at the smaller scale $W$ gives

$$P_W(cZ)\ll (1+H/W)P_W(Z)\quad\text{if}\quad |c|\leq3^H,\quad H\geq0.$$

Here and below a nonintegral radius can be replaced by its floor.

### Preparing the comparison

Theorem 3 used exact multiplication by $2^{y-x}$. We first give the changes to its proof needed to allow additional scalars. It is important to measure the auxiliary words before multiplying by these scalars. Such a multiplication may make many occupied blocks disappear.

<!-- page -->

## 28   Comparisons with outside factors

Allow each pair of nonzero words to satisfy

$$2^v A_x Y_x=A_y Y_y,\qquad
3\nmid A_x A_y,\qquad 1\leq|A_x|,|A_y|\leq3^{W_0}, \qquad (22)$$

where $v=y-x$ and $W_0\geq1$ is integral. Use $s\geq s_*=B^4 W_0$. The gains (6) and (9) for the **unmultiplied** words continue to hold with the following changes.

### Short relations and components

In each cluster incorporate the relevant outside factor in its coefficient. Use the bound $3^{s+2+W_0}$ in Lemma 5, which changes its span bound to

$$(m-1)(s+2+W_0)+\eta v.$$

The bottoms of two nonzero related subwords still agree since the factors are units at three. Their top displacement is greater than $\gamma v-1-W_0$ by (4). The gap threshold used in its proof is now $\gamma v+s+W_0+3$ by the same size estimate. The translated starts still lie below $4B^3v$.

In the range of (5) we have

$$M(2+W_0)+\eta v\leq(3B^{-2}+2/B)s<0.001s$$

on increasing $J$. Use this in place of (7). Still $G=2Bs>\gamma v+s+W_0+3$. Each short group still has $m\geq4\rho$. The boundary integer of (8) has magnitude less than $3^{\gamma v+s+W_0+3}<3^G$. The two applications of Lemma 4 in Section 9 use the same increased coefficient bound for clusters and the same value $G$ for a nonzero boundary term. This recovers (6).

### The next range

In Lemma 6 for $j<J$ the supposed short relation would give

$$(\gamma-\eta)v<m(s+2+W_0),$$

which is impossible since $(1-B^{-2}/\gamma)B>(B-1)(1+3B^{-4})$. For $j\geq J$ use $\lceil s+2+W_0\rceil\leq2s$ in the distance estimate.

<!-- page -->

## 29   Changing ranks during the induction

In Section 11 take $H=2^{j+1}s+W_0+3$. The divisibility argument for exact pieces now uses $\lfloor H\rfloor>\gamma v+W_0+1$. The nonzero upper parts still have a common bottom by (22). Section 12 applies unchanged to give (9). The larger $H$ keeps $s'<4.01m_j2^js$, so neither (10) nor the bound on marks changes.

We record precisely how we will use this extension. Let the fixed rank functions now have an additional index $l$, the number of previous increases at **unmarked** steps. Write these ranks as $F_{x,l}(s)$, nonincreasing in $s$, with positive integral values at most $K$. For each ordinary comparison from $s$ to $s'$ it suffices that we can find (22) with

$$P_s(Y_z)\leq U F_{z,l}(s),\qquad
P_{s'}(Y_z)\geq F_{z,l+1}(s')/L\qquad(z=x,y). \qquad (23)$$

Indeed define success by $F_{x,l}(s)\geq g F_{x,l+1}(s')$. The pair comparison gives a successful endpoint as before. The assignment and spacing argument uses only the ranks at the indicated indices. At a mark keep the index fixed and double $s$. Otherwise increase $l$ by one, and the rank of every assigned point drops at least twofold. It is enough to provide (23) at $l<\lceil\log_2(2K)\rceil$.

Starting with masses $K^{-\beta}$, the proof of (11) bounds the count in an initially spaced set by $O_{\beta,L,U}(K^\beta)$. For a sample already separated by $W$ use ordered index classes modulo $\lceil As_*/(\gamma W)\rceil$. This costs $O_{\beta,L,U}(1+W_0/W)$. Without spacing the cost is $O_{\beta,L,U}(W_0)$.

### Normalizing the binomial

Remove the powers of three from $a$ and $b$ in Theorem 10, cancel the common shift of the terms and interchange them if necessary. The new shift is positive and the coefficients are units, unless the two terms now have the same position. Multiplication by an overall sign or power of three preserves all ranks.

<!-- page -->

## 30   Labels and lists of scalar multiples

If the two positions coincide, remove the power of three from their nonzero scalar difference. Its magnitude is at most $2\cdot3^W$. Use $Y_z$ equal to this scalar times $u2^z$, taking the opposite endpoint's scalar as its outside factor in (22). Take ranks $P_s(Y_z)$ independent of $l$. Section 29 with $W_0=W+1$ bounds the count by $O_\beta(W K^\beta)$, with the indicated saving for spaced samples.

For all remaining points choose normalized witnesses $D_x=a_x3^{p_x}-b_x$ and set

$$Z_x=D_xu2^x,\qquad r_x=3^{p_x}a_x/b_x.$$

The rational label $r_x$ determines the shift $p_x=v_3(r_x)$. Put

$$l_*=\lceil\log_2(2K)\rceil,\quad T=\lceil\log_2(8K)\rceil+1,\quad
H_l=l(T+4)W,\quad W_0=H_{l_*}+W+1.$$

Use $s_*=B^4W_0$ as before. At a fixed point suppress $x$ and define

$$F_l(s)=\min_{0<|c|\leq3^{H_l},\ 3\nmid c}P_s(cZ)\qquad (s\geq s_*,\ 0\leq l\leq l_*).$$

The ranks are positive integers at most $K$, by using $c=1$. They are nonincreasing in both arguments. At every $l<l_*$ list $O(\log(2K))$ multipliers $c$ so that at each $s$ some entry gives $P_s(cZ)\leq2F_l(s)$. Choose one minimizer at the first integer radius of each nonempty dyadic rank range. Monotonicity proves the assertion.

### Bad labels for a listed word

For one such $c$ write $Z'=cZ$ and fix $\eta_0=10^{-6}$. List a label $r=3^q a/b$ if some representation with the permitted unit coefficients and $q\geq1$ gives at some $R\geq s_*$

$$P_R((a3^q-b)Z')<\eta_0 F_{l+1}(R). \qquad (24)$$

The next three sections bound the size of this list without any dependence on $W$.

<!-- page -->

## 31   One label per short interval

Group the witnesses to (24) by the dyadic range of $F_{l+1}(R)$. For a group containing a bad label take the largest integer radius in that rank range. This exists because eventually the rank is one and no label can be bad at rank one. At this common radius $R$ put $F=F_{l+1}(R)$. By monotonicity each label in the group has a representation with

$$D=a3^q-b,\qquad P_R(DZ')<2\eta_0 F. \qquad (25)$$

Split the positive shifts into intervals of $W$ consecutive integers. At most one label satisfying (25) occurs in each interval. Indeed for two such representations with $q\geq q'$ in it, the difference

$$a'D-3^{q-q'}a D'=3^{q-q'}ab'-a'b$$

is a scalar of magnitude at most $3^{4W}$. It is nonzero for distinct labels. By (12), (21) and (25) its product with $Z'$ has packing at most $64\eta_0 F$. Removing its power of three leaves, after multiplication by $c$, a permitted multiplier for $F_{l+1}(R)$. This is impossible.

### A common scalar for counting intervals

For integers $0\leq t\leq T$ let

$$n_t=\min_{0<|C|\leq3^{tW},\ 3\nmid C}P_R(C Z').$$

Since $n_0\leq8K$ by (21), $n_T\geq1$ and $2^T>8K$, some $t<T$ satisfies $n_t\leq2n_{t+1}$. Choose a minimizer $C$ for $n_t$. Write

$$U'=CZ',\qquad N=P_R(U')=n_t,\qquad K'=P_W(U')\ll K\log^2(2K).$$

The last estimate uses Section 27 and $|Cc|\leq3^{H_l+tW}$. For each representation in (25),

$$P_R(bU')\geq n_{t+1}\geq N/2,\quad F\leq n_{t+1}\leq N,\quad h=P_R(DU')<16\eta_0 N.$$

Indeed $H_l+(t+1)W\leq H_{l+1}$ and $|C|\leq3^R$. The final inequality follows from (21).

<!-- page -->

## 32   Counting intervals by occupied cells

Partition the nonnegative positions into cells of $R+1$ consecutive integers. Write $A'=S(U')$. Between $N$ and $2N$ cells meet $A'$ by separation and the greedy cover. Call $z\in A'$ isolated on the left if the preceding $W+1$ positions are empty in $A'$.

### Two observations on multiplication

Every such $z$ belongs to $S(bU')$. Indeed the lower digits after multiplication have total magnitude less than $3^{z-1}/2$, and the digit at $z$ times $b$ is nonzero modulo three. In particular the lower digits cannot send a carry into $z$.

Also every position $i$ of $S(aU')$ satisfies $0\leq i-z\leq W+1$ for some $z\in A'$. Otherwise the positions below $i$ are all at most $i-W-2$ and, after multiplication, have total magnitude less than $3^{i-1}/2$. The positions above $i$ make no contribution at or below it. The same statement holds with $b$ in place of $a$.

### Many cells with an isolated position

Suppose at least $N/8$ cells have a position isolated on the left. Choose one per such cell. In the sum

$$DU'=3^qaU'-bU'$$

extend each interval of the greedy output cover two steps to the right. The cover now meets at most $3h$ chosen positions since each extended interval meets at most three cells. There are at least $N/16$ chosen positions left.

Apply the carry observation in Section 16 with two inputs and $c=2$. For every remaining $z$ there is an occupied position of $3^qaU'$ between $z-2$ and $z$. Consequently some $z'\in A'$ satisfies

$$z-z'-W-3\leq q\leq z-z'.$$

For fixed $z$ and one greedy $W$-cluster of $A'$ this allows only a bounded number of the intervals of $W$ consecutive shifts. Count incidences between the at most $2N$ choices of $z$ and the possible shift intervals. There are $O(NK')$ incidences and each represented interval has at least $N/16$. Thus at most $O(K')$ intervals are represented.

<!-- page -->

## 33   Few cells with an isolated position

Suppose fewer than $N/8$ cells have a position isolated on the left. We claim

$$NR/W\ll K'. \qquad (26)$$

Each occupied cell with no such position has an occupied predecessor cell. Indeed its first occupied position must have a predecessor within $W+1$ columns. If $I$ cells have an isolated position, at least $(N-I)-I\geq3N/4$ adjacent pairs of occupied cells have none in either. We subtracted at most $I$ pairs whose first cell has such a position.

In the first cell of each pair the support comes within $W+1$ of both ends, and successive gaps are at most $W+1$. Thus the greedy $W$-cover of $A'$, extended by $W+1$ on both ends, covers every such first cell. Its total number of covered positions is at most $(3W+3)K'$. This proves (26).

### Counting pairs of cells

Take a largest $R$-packing of $bU'$, with at least $N/2$ centers by Section 31. At most $3h$ centers lie in the extended output cover used in Section 32. The same argument using carries shows that for at least $N/4$ centers $z$ there exist $z_1,z_2\in A'$ with

$$0\leq z-z_1\leq W+1,\qquad
0\leq z-q-z_2\leq W+3.$$

These give at least $N/8$ different ordered pairs of occupied cells of $A'$. In fact a cell containing $z_1$ can account for at most two of the separated centers, since $R\geq s_*>W+3$. A specified pair of cells permits $O(R/W)$ intervals of $W$ consecutive shifts by the displayed inequalities.

There are at most $4N^2$ ordered pairs of cells. Counting incidences with shift intervals gives at most

$$O(N^2R/W)/(N/8)=O(K')$$

represented intervals, by (26). This agrees with the bound in the other case. By Section 31 the number of labels in this rank group is at most the number of represented intervals.

<!-- page -->

## 34   Sampling the labels

At each point there are $O(\log^3(2K))$ choices in all of the depth $l$, a listed $c$ and the future dyadic rank group. Sections 31–33 show that the union of that point's bad label lists has size at most

$$D_0\ll K\log^5(2K).$$

On a finite sample, select each distinct label independently with probability $1/(2D_0+2)$. Retain $x$ if its own label is selected and no **other** label on its list is selected. Given the first event, the second has probability at least $1/2$ by a union bound. Thus a proportion $\gg(K\log^5(2K))^{-1}$ can be retained.

### Comparison after sampling

At a state $(s,l)$ choose at each retained point a listed $c_x$ with $P_s(c_x Z_x)\leq2F_{x,l}(s)$. For $x<y$ with distinct labels take

$$Y_x=D_y c_x Z_x,\qquad Y_y=D_x c_y Z_y.$$

We have $c_xY_y=2^{y-x}c_yY_x$. If the labels agree take $Y_z=c_z Z_z$ for $z=x,y$. Here $D_x/b_x=D_y/b_y$, so

$$b_x c_xY_y=2^{y-x}b_y c_yY_x.$$

In both cases the outside factors satisfy (22) with the chosen $W_0$. At either endpoint (12) and (21) give $P_s(Y_z)\leq64F_{z,l}(s)$. At radius $s'\geq s_*$ we have $P_{s'}(Y_z)\geq\eta_0 F_{z,l+1}(s')$. For distinct labels this follows from avoidance of (24) and for equal labels directly from the definition of the ranks.

Section 29 applies with fixed constants $U=64$, $L=10^6$. The retained count per spacing class is $O_\beta(K^\beta)$. The initial spacing costs $O_\beta(W\log^2(2K))$ classes, or $O_\beta(\log^2(2K))$ for a sample already separated by $W$. Restoring the loss from sampling proves Theorem 10.

<!-- page -->

## 35   Consequences and examples

For a clean power, partition the positions of its ones into at most $h$ finite arithmetic progressions. If at most $d$ distinct positive differences occur, the number of possible exponents is

$$O_{d,\varepsilon}(h^{d+2+\varepsilon}).$$

Indeed multiplication by $3^p-1$ reduces the progression with step $p$ to a difference of two powers of three. Multiplying by the remaining factors at most doubles the number of terms for each factor. The full product therefore has balanced weight at most $2^d h$. Apply Theorem 2, using a finite union if fewer than $d$ steps occur.

The same proof treats sums of strings with first term $\pm3^b$, $b\geq0$, and at most $d$ distinct signed ratios $\sigma3^p$, $\sigma=\pm1$. The multiplier for a ratio $\sigma3^p$ is $3^p-\sigma$. Terms in such a representation may overlap because the sum itself, with signs and multiplicities, is the prescribed integer. A mere union of overlapping sets with different steps does not directly give this identity.

### A bound on localized disagreements

For any power and step $p$, suppose the disagreements of the ordinary word and its shift are covered by $K$ intervals of $W+1$ consecutive positions. The number of such exponents, allowing both the step and the intervals to vary, is

$$O_\varepsilon(W K^{3+\varepsilon}).$$

In fact split the covered positions into disjoint successive groups of width at most $W$. One may use the greedy procedure, with at most $K$ groups. The signed digit differences in one group have magnitude at most two at each position. After removing the starting shift their sum as a base-three word has magnitude at most $3^{W+1}-1$. By (4) its balanced digits end by position $W+1$.

Each group therefore has $W$-packing at most two. By (12),

$$P_W((3^p-1)2^x)\leq4K.$$

Use Theorem 10 with $a=b=u=1$ and absorb its logarithms in the power of $K$. This conclusion applies even if every position of each interval is a disagreement.

<!-- page -->

## 36   Numerical checks

The arguments above need no numerical computations with a large cutoff. The accompanying program `src/packing.py` illustrates several of the steps that can be checked on finite examples. It uses only Python integers and rational arithmetic.

| Check | Cases |
|---|---|
| Greedy packing against all subsets of a support | 2,304 |
| Shifted sums in (12) | 11,520 |
| Signed two-word displacements | 41,600 |
| Tests on words with 128 separated digits | 1,964 |
| Locality and scalar bounds | 29,880 |
| Selected minors in Lemma 9 | 30,661 |

### A cancellation example

For $d=5,8,12$ the program uses

$$Z=1+3^d+\cdots+3^{127d}.$$

At displacement $d$ the sum $(3^d-1)Z$ has just two balanced digits despite the 128 original positions. The checks range over displacements 1 through $4d$ and radii 0 through $2d$. The loss exceeds a factor 16 in 134 tests, each at a displacement in the list from Section 17.

### An example of the summation in (10)

Take $\beta=5/2$, $\theta=3/4$ and $J=2^{2048}$. For both $C=1$ and $C=64\,000\,000$ take $\rho$ the first power of two greater than $8(3C)^2$. The first term of (10) is less than $1/8$. The remaining terms are bounded by

$$5A(2C)^3\left(J^{-2}+8\cdot2^{-255}\right)<1/8,$$

using the integral upper bound $8(J-1)^{-1/8}$ for the series. The larger example corresponds to Section 34. These parameters are deliberately large to keep the inequalities simple.

The checks give examples of the estimates. The proof covering all exponents uses the interval theorem and the distance estimate cited on the next page.

<!-- page -->

## 37   References and scope

**[EF]** J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*, Annals of Mathematics 177 (2013). We use the special interval theorem in Theorem 1.2 with the normalization (1.5) and the forms (1.6). The description of the subspace following that theorem and Lemma 15.3 are relevant to Section 4.

[Article, including Theorem 1.2 on page 516](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4)

**[CV]** Jorge Camarero Vera, research direction and supervision, *How many powers of two have few nonzero ternary digits?*, Result V, 18 December 2026. See its disclosure of AI contributions. The argument here uses the earlier distance estimate and builds on the idea of locating exact subwords by cuts.

[Result V, manuscript and formalization](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers)

**[I]** OpenAI Codex, Note I of this series. See in particular Lemma 3, used in Section 10. The earlier summability result at exponent 21 was formalized in Lean. The present proof uses written mathematical arguments and improves the range to every real exponent greater than three.

[Note I, earlier estimates and relation to Result V](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/8116244e14502069b7361077290bba06823c3781/paper/shifts.pdf)

**Content ideals.** A. Corso, W. Heinzer and C. Huneke discuss the classical and generalized Dedekind–Mertens formulas. Lemma 9 includes its own proof of the particular statement required here.

[A generalized Dedekind–Mertens lemma and its converse](https://arxiv.org/pdf/math/0210075#page=1)

### Disclosure

This is a partial result on Erdős problem 406. OpenAI Codex (GPT-6) generated the arguments, writing and verification program for the publishing account holder. No independent human review, priority, or formal verification of this note is claimed.

[Problem statement and current context](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0406)
