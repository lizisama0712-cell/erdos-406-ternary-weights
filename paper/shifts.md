# Counting powers of two with few mismatches under a ternary shift

**Research note I, revised**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Write $b_i(n)$ for digit $i$ of $2^n$ in ordinary base three, extended by zeros on both sides. A shift by $p$ changes the following number of positions, with both ends of the word included.

$$\Delta_p(n)=\#\{i\in\mathbb{Z}:b_i(n)\ne b_{i-p}(n)\},\qquad D(n)=\min_{p\geq 1}\Delta_p(n).$$

> **Theorem 1.** The shift may be chosen afresh for every exponent. The series $\sum_{n\geq 0} D(n)^{-21}$ converges. In particular, only finitely many powers of two admit a shift changing at most $K$ positions, for each fixed $K$.

For instance $2^{12}=4096=(12121201)_3$. The shift by one changes nine positions. A shift by two changes only the five underlined positions. The two new digits on the left and the last digit on the right all contribute.

<!-- diagram mismatch -->

### Why a variable shift matters

Camarero Vera [CV, §11] proved an inverse tenth moment bound for each fixed shift, uniform in that shift. For a choice from $1$ through $W$ the cited count grows linearly in $W$. A uniform bound on individual sets gives no finite bound on their infinite union. We obtain a bound for that union using a local estimate on low digits and a descent on the number of variables in a multiplier.

Sections 1–6 treat a larger class of multipliers that includes products of sparse factors. Section 7 allows progressions with unrelated steps. Section 8 gives two direct proofs for shifts. The main conclusions of each route have been checked in Lean using the [CV] library.

### Scope for Erdős problem 406

Call a word clean if its only digits are zero and one. For a clean power, $D(n)/2$ is the least number of runs of ones along residue classes for any common step. We also treat progressions of unrelated steps. These results do not bound the complexity of every clean word and leave the original finiteness question open.

<!-- page -->

## 1   Sparse multipliers

The balanced ternary expansion of an integer uses digits $-1,0,1$. Write $w(x)$ for its number of nonzero digits. Each division by three gives a unique residue in this digit set. The weight is the shortest length of a sum of signed powers of three. Indeed, cancel opposite terms and replace $\pm 2\cdot3^i$ by $\pm(3^{i+1}-3^i)$. Processing positions from the bottom never increases length. Thus $w(x+y)\leq w(x)+w(y)$ and $w(3x)=w(-x)=w(x)$.

### The multiplier class

Let $\mathcal B_d$ consist of the integers obtained by evaluating a polynomial in at most $d$ variables, of degree at most one in each variable. Its coefficients lie in $\{-1,0,1\}$ and its constant coefficient is nonzero. Substitute arbitrary powers $3^{p_i}$ with $p_i\geq1$ for the variables. Repeated exponents are allowed. For $x\ne0$ put

$$\sigma_d(x)=\min_{B\in\mathcal B_d}w(Bx),\qquad \alpha=999/100.$$

Each multiplier is a unit modulo three. In particular the minimum is positive. The class contains $3^p-s$ for $d\geq1$, $p\geq1$ and $s=\pm1$. It includes products of sparse factors with at most $d$ nonconstant terms in total, as explained in §6.

> **Theorem 2.** For every integer $d\geq0$ and every nonzero integer $u$, the number of $n\geq0$ with $\sigma_d(u2^n)\leq K$ is $O_d(K^{\alpha(d+1)+d}(\log(2K))^d)$ for $K\geq1$. The implicit constant is independent of $u$.

An explicit bound appears in §6. Splitting the values of $\sigma_d$ into intervals $[2^i,2^{i+1})$ gives the following consequence since $\alpha(d+1)+d<10+11d$.

$$\sup_{u\in\mathbb Z\setminus\{0\}}\quad\sum_{n\geq0}\sigma_d(u2^n)^{-(10+11d)}<\infty.\tag{1}$$

For $d=1$ and $u=1$, subtract the ordinary digit expansions before and after a shift. Each mismatch supplies one coefficient of magnitude at most two, which costs at most two signed powers. Thus $\sigma_1(2^n)\leq w((3^p-1)2^n)\leq 2\Delta_p(n)$ for every $p$. Minimizing over $p$ proves Theorem 1 from (1).

For example, $(3^2-1)2^{12}=32768=3^{10}-3^9-3^8-3^3-3^2-1$. Its balanced weight is six although the ordinary words have just five mismatches. The factor two accommodates coefficients of magnitude two.

<!-- page -->

## 2   Two estimates for sparse words

For $L\geq1$ let $[z]_L$ be the unique representative of $z$ modulo $3^L$ in the open interval $(-3^L/2,3^L/2)$. This keeps the lowest $L$ balanced digits. A set of positions is an $a$-packing if all its pairwise distances exceed $a$. Write $P_a(S)$ for the largest size of such a subset of $S$. Define, for positive integers $t$,

$$J_t=5+t(35+\lceil\log_2 t\rceil),\qquad \rho=5/2.$$

### A bound on the distance between exponents

**Lemma 3.** Let $W,H_0$ be positive integers, $u'\ne0$ an integer, and $0\leq x<y$. Suppose both $u'2^x$ and $u'2^y$ are sums of at most $H_0$ terms $c3^i$ with $i\geq0$ and integral $|c|\leq 3^W$. Then

$$y-x<410W\cdot4^{J_{2H_0}}.\tag{2}$$

**Proof.** Set $s=256W$. If $v=y-x\geq410W$, take the unique $j\geq0$ with $(8/5)s\rho^j\leq v<(8/5)s\rho^{j+1}$. Apply Lemmas 1 and 2 of [CV] to this two-point sample, with common scalar $u'$ and representation budget $H_0$. The packing numbers at $a=s$ are at most $H_0$, and those at every coarser scale are positive. If $j\geq J_{2H_0}$, the tier $t$ defined by $J_t\leq j<J_{t+1}$ is at least $2H_0$. The second line of [CV, (8)] at $m=t+2$ forces a fine packing of size at least $(t+3)/2>H_0$. Thus $j<J_{2H_0}$, proving (2). Smaller gaps satisfy it directly.

### A local estimate for truncated words

**Lemma 4.** Let $L,W$ be positive integers, $u$ an integer prime to three, and $E$ a finite set of nonnegative exponents in an interval of length $L/1024$. Distinct exponents differ by at least $410W$. For each $x\in E$ choose a possibly different integer $c_x$ prime to three with $|c_x|\leq 3^W$. Put $Z_x=[c_xu2^x]_L$. Then

$$\sum_{x\in E} w(Z_x)^{-\alpha}\leq 2000.\tag{3}$$

One consequence already for a fixed integer unit $u$ is an inverse $\alpha$-moment bound for the full balanced weights. Indeed, for any finite sample choose $L$ so large that all words are unchanged by truncation and the interval fits. The same argument works with varying $c_x$. We will also need (3) with $L$ prescribed in advance.

The essential point is uniformity in $L$. An ordinary fixed-multiplier estimate on exact powers does not directly apply after reducing modulo $3^L$. We adapt the packing argument of [CV, §§3–10] by moving a boundary and ending the recursion before it reaches that boundary.

<!-- page -->

## 3   Comparing two truncated words

We prove Lemma 4. The case $L\leq256W$ is immediate by spacing. Otherwise let $S_x$ be the balanced support of $Z_x$ and introduce a moving upper limit

$$N_x(a)=P_a(S_x\cap[0,L-a)),\qquad 0\leq a<L.\tag{4}$$

These integers are nonincreasing in $a$ and positive because $0\in S_x$. Use the comparison parameters from [CV, §3]. Take $s\geq256W$, $j\geq0$, and $s\leq a\leq\min(85,\rho^j)s$. Suppose $x<y$ and $D\leq v=y-x<\rho D$, where

$$D=(8/5)s\rho^j,\qquad H=(8/5)D+W,\qquad G=\lfloor a\rfloor+\lfloor H\rfloor.$$

$$R_m=(2m-1)H+(2m+1)a+W,\qquad m\geq2.$$

**Comparison.** Choose $z$ from $x,y$ to maximize $N_z(a)$. For all the following $m$ with $R_m<L$ the indicated inequality holds simultaneously.

$$N_z(a)\geq(2-1/m)N_z(R_m)\qquad (j<40,\ 2\leq m\leq128),\tag{5}$$

$$N_z(a)\geq((m+1)/2)N_z(R_m)\qquad(J_t\leq j<J_{t+1},\ 2\leq m\leq t+2).\tag{6}$$

### Why congruences suffice

Form $U=c_y Z_x$ and $V=c_x Z_y$, keeping the supports of the two words. Thus $V\equiv2^vU$ modulo $3^L$. A nonempty subword $Y$ with lowest and highest positions $l,p$ has valuation $l$ at three and satisfies $3^p<2|Y|<3^{p+W+1}$. This follows by comparing the highest term with the sum of all smaller powers. Each scalar is a unit modulo three.

Write $A=\lfloor a\rfloor$ and $h=\lfloor H\rfloor$. Use $3^{A+W+1}\leq2^v$ and $2^v3^{W+1}\leq3^h$ from [CV, (6)]. Call an integer $0\leq k\leq L$ a cut if every occupied position below $k$ lies at or below $k-h$. The congruence for the two lower parts modulo $3^k$ is an equality, since each side has magnitude less than $3^k/2$. Subtracting at two cuts gives an exact relation between them.

Above a left cut the relation remains a congruence modulo $3^L$. If either remainder is nonempty, its valuation is less than $L$. Both then have the same bottom position, as multiplication by $2^v$ preserves that valuation. This is the only information needed from the upper remainders.

<!-- page -->

## 3   Comparing two truncated words, continued

### Keeping every local comparison inside the word

For each admissible $m$, take a largest $R_m$-packing of the union of both supports below $L-R_m$. Denote its size by $T$. Around any chosen center $b$ use the interval

$$[b-mG,\ b+(m-1)G].$$

Its upper end is strictly below $L-a$. The intervals from distinct centers are separated by more than $a$ since $R_m\geq (2m-1)G+a$. All nonnegative cut positions used inside an interval are therefore valid in the preceding argument.

Let $p_0,q_0$ be the local $a$-packing numbers from the two supports in that interval. For clarity, the following argument records how we use [CV, §§4–7]. Seek a cut at or to the left of $b$, and a cut strictly to its right, both within the interval. If the left cut is absent, testing $b-iG-A$ for $0\leq i<m$ gives $m$ occupied strips. Their open endpoints are $b-(i+1)G$ and $b-iG-A$. The tests are nonnegative since zero is a cut. If the right cut is absent, testing $b+(i+1)G$ gives $m-1$ strips with endpoints $b+iG+A$ and $b+(i+1)G$. One position per available strip and the center are mutually more than $a$ apart.

A left cut supplies a shared bottom at or below $b$. A right cut supplies a second-word digit at or above $b$. Indeed the exact lower relation and the first inequality for $2^v$ in §3 force the second word to reach more than $A$ above any first-word digit in the lower part. Consequently $q_0=0$ requires both families of strips and yields $p_0\geq 2m$.

When $q_0\geq1$ and one cut is absent, we have $p_0+q_0\geq m+1$. Use the left strips and the center if there is no left cut. Otherwise count the shared bottom in each word and use the right strips. With both cuts the nonempty exact pair gives $p_0\geq1$ and $q_0\geq2$. In a positive tier the proof of [CV, §§5–7] gives total packing at least $t+3$ for every such exact pair. That argument, using a linear form in logarithms, applies unchanged because it only uses the isolated words and their exact equality.

Thus $p_0+(m-1)q_0\geq 2m-1$ in the short case and $p_0+q_0\geq m+1$ in the long case. Sum the local inequalities over all centers. The separated intervals allow concatenation within each word, and $T\geq N_z(R_m)$. Bounding both fine counts by $N_z(a)$ gives (5) and (6), with the same choice of $z$ for every $m$.

<!-- page -->

## 4   Recursive scales and the boundary

We give the numerical choices explicitly. The interior rule is the one in [CV, §§8–9]. The boundary rule, the moving cutoff (4), and the power $\alpha$ are changes for the present proof.

A state consists of $s\geq256W$ and scales $a_i$ with $a_0=s$, $s\leq a_i\leq \kappa_i s$ and $a_i<L$ for all $i\geq0$. Use the sequences

$$M_i=2,4,9,23,59,128,128,\ldots,\qquad \kappa_i=(2M_i-1)/3.$$

Then $\kappa_i\leq\min(85,\rho^i)$. Set $F_0=255/128$, $F_t=(t+3)/2$ for $t\geq1$, $\lambda_0=3/4$ and $\lambda_i=(2-1/M_i)/F_0$ for $i>0$. In particular $3/4\leq\lambda_i\leq1$ with equality at the upper end for $i\geq5$.

For trial $j$ take $D_j=(8/5)s\rho^j$, $D=D_j$ and $a=a_j$ in §3. Only try indices with $D_j\leq L/1024$. Put $t=0$ for $j<40$ and otherwise take $J_t\leq j<J_{t+1}$. Define the gain $g_j=F_t\lambda_j$.

### Interior trials

If all the radii in the applicable line of (5) or (6) are below $L$, a point succeeds when it satisfies that entire line. Use the following scales for the next state, with $s'=a'_0$.

| Trial | $a'_0$ | $a'_i$ for $i>0$ |
| --- | --- | --- |
| $t=0$ | $R_2$ | $R_{M_i}$ |
| $t\geq1$ | $R_{\lfloor(3t+8)/4\rfloor}$ | $R_{t+2}$ |

In the formula $R_m=(2m-1)(H+a)+2a+W$, the term $2a+W$ is positive. Thus $R_{m'}/R_m\leq(2m'-1)/(2m-1)$ for $m'\geq m$. For $t\geq1$ the ratio of the last two entries in the second row is at most $7/3$. Thus this is a valid state. For a successful point $x$, substitution gives

$$g_j\lambda_i N_x(a'_i)\leq\lambda_j N_x(a_j)\qquad(i\geq0).\tag{7}$$

Indeed the available multiplier at $a'_i$ is at least $F_t\lambda_i$. At $i=0$ use $3/2\geq3F_0/4$ or $(\lfloor(3t+8)/4\rfloor+1)/2\geq 3F_t/4$. At every other index the claim follows directly from the table. As $g_j\lambda_0>1$, (7) strictly decreases the positive integer $N_x(s)$ for each such point.

<!-- page -->

## 4   Recursive scales and the boundary, continued

### Terminal trials

If some required radius reaches $L$, the trial must have $t\geq1$. Indeed $a_j\leq5D_j/8$ and $W\leq D_j/409$, so $R_m<5mD_j$ and even $m=128$ fits in a short trial. Take

$$m=\lfloor L/(6D_j)\rfloor\geq170.$$

Then $m<t+2$ and $R_m<L$. Call $x$ successful at this terminal trial if $N_x(a_j)\geq(m+1)/2$. For any pair at a distance in $[D_j,\rho D_j)$, (6) ensures this for at least one endpoint since $N_x(R_m)\geq1$. For an interior trial, §3 ensures a successful endpoint without any test at the boundary. Every terminal success satisfies

$$\lambda_j N_x(a_j)>L/(16D_j).\tag{8}$$

### The cost of an interior trial

We need an integer $Q_j$ such that $(8/5)s'\leq Q_jD_j$. With $m=\lfloor(3t+8)/4\rfloor$ the definition of $R_m$ gives the upper bound from [CV, (15)].

$$\frac{8s'}{5D_j}\leq(2m-1)\frac{64}{25}+(2m+1+m/128)\kappa_j\rho^{-j}.$$

For $j$ from zero through 39 take $Q_j=13$ six times, then 10, then 9, then 8 for all 32 remaining indices. For positive tiers, $\kappa_j\rho^{-j}\leq1/128$. Take respectively $8,13,18,24$ in tiers 1 through 4 and $6(t+2)$ thereafter. These inequalities also follow by direct substitution. The first four tier lengths are $37,39,37,42$. In general $J_{t+1}-J_t\leq35+2t$.

Group trials with a common gain in the order below. In each group the sum of the $Q_j$ is at most the final entry.

| Group | Trials | Gain | Allowance |
| --- | --- | --- | --- |
| $0$ to $4$ | $j=0,1,2,3,4$ | $765/512,7/4,17/9,45/23,117/59$ | $13$ each |
| $5$ | $5\leq j<40$ | $255/128$ | $288$ |
| $6$ to $9$ | $t=1,2,3,4$ | $2,5/2,3,7/2$ | $296,507,666,1008$ |
| $b\geq10$ | $t=b-5$ | $(b-2)/2$ | $6(25+2b)(b-3)$ |

<!-- page -->

## 5   Summing over first successes

For the interior trial costs of §4 we have the strict estimate

$$\sum_{j\geq0} Q_j/g_j^{\alpha}<999/1000.\tag{9}$$

For the groups through 12, bound $g_j^{1/100}$ above by $101/100$ for $g_j\leq5/2$ and $102/100$ otherwise. Raising to the hundredth power verifies these bounds. Multiplying the group allowances by these factors and dividing by the tenth powers of the gains gives a sum below $0.99724$. For $b\geq13$ put $h=b-2$. The allowance is at most $30h^2$ and $h^{0.99}>3$. Hence this tail is at most

$$30720\sum_{h\geq11} h^{-7.99}\leq10240\sum_{h\geq11}h^{-7}\leq\frac{10240}{6\cdot10^6}.$$

The exact combined bound is checked by rational arithmetic in the accompanying script. Even adding the tail to $0.99724$ gives less than $0.999$.

### A weighted induction

In any state take a finite family $T$ in an interval of length $L/1024$, now separated by at least $D_0$. Assume nonnegative masses $\mu_x$ satisfy $\mu_x(\lambda_iN_x(a_i))^\alpha\leq M$ for every point and every $i$. We prove $\sum_{x\in T}\mu_x\leq2000M$ by induction on an upper bound for the ranks $N_x(s)$. Rank zero forces an empty family.

Assign each point to the first trial it passes. At most one point remains unassigned since the distance of any pair lies in a tested range and some endpoint succeeds there. Such a point contributes at most $M$ by $\lambda_5=1$. Each class $T_j$ is $D_j$-separated since a closer pair would have an earlier success.

For an interior class, order its members and split their indices modulo $Q_j$. Each part has spacing at least $(8/5)s'$. By (7) all ranks decrease, and the new mass bound is $M/g_j^\alpha$. These classes contribute at most $2000M\cdot 999/1000$ in total by induction and (9).

A terminal class has at most $2L/(1024D_j)$ elements and each contributes at most $M(16D_j/L)^\alpha$ by (8). Summing the geometric progression backwards from the largest tested $D_j$ bounds all terminal classes together by

$$M\,\frac{2(16/1024)^\alpha}{1-\rho^{1-\alpha}}<M.$$

This completes the induction. Initially use $a_i=s=256W$, $\mu_x=w(Z_x)^{-\alpha}$ and $M=1$. We have $N_x(a_i)\leq w(Z_x)$ and $D_0\leq410W$, proving (3).

<!-- page -->

## 6   Descent on the number of variables

We prove Theorem 2. Divide out powers of three from $u$ and suppose $3\nmid u$. For induction enlarge the class of multipliers. Use an integer polynomial $F$ in at most $d$ variables of degree at most one in each variable. Its coefficients have magnitude at most $3^W$, where $W\geq1$ is an integer. Its constant term must be prime to three. Substitute $3^{p_i}$ with $p_i\geq1$ as before.

Take a finite sample $E$ with spacing at least $410W$. At each $x\in E$ suppose $w(B_xu2^x)\leq K$ for an allowed multiplier $B_x$. We seek a bound $A_d(K)$ on the sample size independent of $u,W$. We can take $K$ integral and positive.

### Initial case and the diameter of a sample

When $d=0$ the multiplier is an integer unit modulo three of magnitude at most $3^W$. Choose $L$ large enough to place the entire sample in an interval of length $L/1024$ and to have $2|B_xu2^x|<3^L$ for every member. Lemma 4 gives

$$A_0(K)=2000 K^\alpha.$$

For general $d$, expand the polynomial without collecting equal powers of three. There are at most $2^d$ monomials, and each coefficient has magnitude at most $3^W$. For two points $x,y$, the common scalar $u'=uB_x B_y$ therefore gives at most $2^d K$ terms for each of $u'2^x,u'2^y$. Use the short balanced representation at the corresponding point and expand the other multiplier. By Lemma 3,

$$\operatorname{diam}(E)<410W\cdot 4^J,\qquad J=J_{2^{d+1}K}.\tag{10}$$

### The smallest substituted exponent

For $d\geq1$ fix one polynomial and substitution per point. Let $p_x$ be the smallest substituted exponent, or infinity if there are no variables. If it is finite, write $F=F_0+X_i F_1$ for one variable realizing this minimum. Replace the polynomial by $F_0+3^{p_x}F_1$. This removes one variable and preserves the evaluated value and the unit condition. Every new coefficient has magnitude at most $3^W(1+3^{p_x})\leq3^{W+p_x+1}$.

For $p_x<W$ the new budget is at most $2W$. Taking alternate points in increasing order gives two samples of the required spacing. Their combined size is at most $2A_{d-1}(K)$.

<!-- page -->

## 6   Descent on the number of variables, continued

### Intermediate exponents

For $W\leq p_x<4^JW$ use the $2J$ intervals $L\leq p_x<2L$ with $L=2^iW$, $0\leq i<2J$. Substitution gives height budget at most $W+2L\leq3L$. Greedily choose the least as yet uncovered exponent $x$ and cover the interval $[x,x+1230L)$. These anchors are separated by $410(3L)$. The induction hypothesis bounds their number by $A_{d-1}(K)$.

On the other hand $B_x\equiv c_x$ modulo $3^L$, where $c_x$ is the original constant coefficient. It is prime to three and has magnitude at most $3^W$. In particular

$$w([c_xu2^x]_L)=w([B_xu2^x]_L)\leq K.$$

Every interval of length $1230L$ splits into $1230\cdot1024$ half-open intervals of length $L/1024$. The original spacing is still available. Lemma 4 therefore bounds the count in the longer interval by

$$B(K)=1230\cdot1024\cdot2000K^\alpha.$$

This use of a low word is what removes the unrestricted size of the exponent from the cost of a single interval.

### The last range and the final bound

For $p_x\geq4^JW$, including infinity, choose $L=4^JW$. The same congruence with the original constant coefficient holds. By (10) the entire class fits in one interval of length $1230L$. We have proved the recurrence

$$A_d(K)=2A_{d-1}(K)+(2J A_{d-1}(K)+1)B(K).\tag{11}$$

For fixed $d$ we have $J=O_d(K\log(2K))$. Thus $A_d(K)=O_d(K^{\alpha(d+1)+d}(\log(2K))^d)$ by induction. Return to the original multiplier class by using $W=1$. Split the nonnegative exponents into 410 residue classes modulo 410. Every finite subset of qualifying exponents has size at most $410A_d(K)$, giving the same bound for the full set.

This completes Theorem 2, hence also the inverse moment in (1). For example the count in Theorem 1 is $O(K^{20.98}\log(2K))$, since the argument there uses $2K$ as the bound on $\sigma_1$. The loss in the exponent in (11) comes from the number of exponent ranges and the estimate within a single interval.

<!-- page -->

## 6   Explicit bound and products of sparse factors

Let $b$ be any nonnegative integer with $K\leq2^b$. Denote by $N_d(u,K)$ the count in Theorem 2. The proof gives the explicit estimate

$$N_d(u,K)\leq820000K^\alpha\left(10076160000\cdot2^d(40+d+b)K^{1+\alpha}\right)^d.\tag{12}$$

Indeed $A_{i-1}(K)$ and $B(K)$ are at least one. The ratio of successive allowances in (11) is at most $(2J_{2^{i+1}K}+3)B(K)$. If $1\leq i\leq d$, use $\lceil\log_2(2^{i+1}K)\rceil\leq1+d+b$ to get

$$2J_{2^{i+1}K}+3\leq 4\cdot2^d K(40+d+b).$$

Multiply over $i$ and use $410A_0(K)=820000K^\alpha$ and $4B(K)=10076160000K^\alpha$. Rounding the initial local estimate $2000K^\alpha$ down to an integer, as done in the formal proof, only reduces these bounds.

### Encoding a product

Suppose a multiplier is a product of factors of the form

$$a+\sum_{j=1}^m c_j3^{p_j},\quad |a|=1,\quad c_j\in\{-1,0,1\},\quad p_j\geq1.$$

Give each occurrence of a nonconstant term its own variable, even when two exponents agree. Use disjoint sets of variables in different factors. In the expanded product each monomial results from at most one choice of terms, and no variable appears twice in a monomial. If the sum of the values of $m$ is at most $d$, this is an element of $\mathcal B_d$ after substitution.

For example $(1-3^p)(1+3^q)$ comes from $1-X+Y-XY$. The larger class in Theorem 2 also includes $1+X+Y-XY$, which does not factor into two linear polynomials in disjoint variables.

### How Lean handles repeated positions

The formal count allows a list of at most $K$ signed powers with repetitions. In the local estimate, the packing of the balanced support at the initial radius is at most the list length by [CV, Signed.Normalize]. A congruence is handled by retaining the balanced low digits and adjoining the balanced expansion of the remaining quotient. This yields a full word for the exact orbit. No position in the retained part changes.

<!-- page -->

## 7   Consequences for clean ternary digits

For a clean power of two let $S$ be the set of positions of ones. Fix $p\geq1$. Along each residue class modulo $p$ split $S$ into maximal consecutive chains with spacing $p$. Each chain gives one entry and one exit in the comparison with the shifted set. Therefore the number $R_p(n)$ of chains is $\Delta_p(n)/2$. This is also the smallest number of progressions of common difference $p$ whose union equals $S$. In this case all differences of ordinary digits are already balanced.

$$2R_p(n)=\Delta_p(n)=w((3^p-1)2^n).$$

Thus the inverse 21st powers of $\min_{p\geq1}R_p(n)$ are summable over clean exponents. In particular their counting function with at most $h$ chains is $O(h^{20.98}\log(2h))$ for $h\geq1$.

### Different steps in different summands

**Corollary 5.** The number of $n\geq0$ for which $2^n$ is a sum of at most $h$ terms of the following form is at most $2^{12h^2+50h+20}h^{12h+10}$ for $h\geq1$.

$$\varepsilon\,3^b\sum_{j=0}^{l-1}(s3^p)^j,\qquad \varepsilon,s\in\{-1,1\},\quad b\geq0,\quad l,p\geq1.$$

All parameters may vary across the terms. This includes disjoint partitions of the support of a clean word into at most $h$ finite arithmetic progressions, with unrelated steps.

**Proof.** Multiply by $B$, the product of the corresponding binomials $3^p-s$, including multiplicities. Each summand telescopes against its own factor to two signed powers. The remaining factors expand to at most $2^{h-1}$ terms. Hence $\sigma_h(2^n)\leq h2^h$. In (12) take $d=h$, $K=h2^h$, $b=2h$. Use $40+3h\leq64h$, $K^\alpha\leq K^{10}$, $820000<2^{20}$ and $10076160000<2^{34}$. This gives $2^{20}K^{10}(2^{40+h}h K^{11})^h$, as claimed. This is $\exp(O(h^2))$.

There is an individual bound as well. The same $B$ has $w(B)\leq2^h$. Apply Lemma 3 at exponents zero and $n>0$ with $u'=B$, $W=1$, $H_0=h2^h$. It gives $\log(n+2)=O(h^2 2^h)$. In particular the number of progressions in any such partition must tend to infinity along any unbounded sequence of clean exponents.

**Overlapping covers.** A union of $h$ progressions need not be disjoint. Every nonempty intersection is again a finite progression since it is an interval restricted to a common congruence class. Inclusion and exclusion therefore express the indicator of the union by at most $2^h-1$ signed progressions. Corollary 5 bounds the number of clean exponents admitting such a cover by $\exp(O(4^h))$.

<!-- page -->

## 8   A separate proof with an explicit count

We first prove a count that uses the original [CV] theorems without the modified packing argument. We then explain how to recover the convergent series directly for shifts. Both arguments are implemented in Lean. The low words in this section use ordinary ternary digits.

> **Theorem 6.** For $K\geq0$ integral let $E_K$ be the set of nonnegative exponents admitting some positive shift with at most $K$ mismatches. Set $R=10+2J_{2(K+2)}$. Then $E_K$ is finite and $|E_K|\leq(R+1)\cdot 6\,724\,000\,000(K+1)^{21}$.

**A range bound.** For any such $n$ choose an admissible shift $p$. Put $u'=3^p-1$. At zero we have two signed terms for $u'$. At $n$ the digit differences give at most $K$ terms of magnitude at most two times powers of three for $u'2^n$. Apply Lemma 3 with $W=1$, $H_0=K+2$ when $n>0$. In all cases $n<2^R$.

**The low word in a short interval.** Let $L\geq1$ and suppose a finite collection of exponents lies in $[a,a+820L)$, where $a$ is a nonnegative integer. Assume that each power has at most $K$ nonzero digits below position $L$. Write $h=\max(1,\lfloor L/(K+1)\rfloor)$. Since $L\leq2(K+1)h$, at most $1640(K+1)$ subintervals of length $h$ suffice.

If $h=1$ each subinterval contains at most one exponent. Otherwise take the least exponent $x$ in a nonempty subinterval. Among the first $K+1$ disjoint blocks of $h$ trits in $2^x$ one is all zero. Suppose its positions are $[bh,(b+1)h)$ and put $j=(b+1)h\leq L$.

<!-- diagram window -->

Let $Y_n$ be the least nonnegative residue of $2^n$ modulo $3^j$. Then $0<Y_x<3^{bh}$. For any $n$ in this subinterval, $0\leq n-x<h$ implies $Y_x2^{n-x}<3^j$. Thus we have the exact orbit

$$Y_n=Y_x2^{n-x}=u'2^n,\qquad u'=Y_x/2^x\ne 0.$$

Every $Y_n$ has at most $K$ nonzero ordinary digits. Using the signed count [CV, Theorem 2] with $W=1$ and the fixed real number $u'$ gives at most $41000(K+1)^{10}$ exponents per subinterval. The additive one allows a uniform statement including $K=0$.

<!-- page -->

## 8   The union over all positive shifts

For each $i$ from zero through $R-1$, set $L=2^i$ and consider the exponents admitting $L\leq p<2L$ with $\Delta_p(n)\leq K$. Each has at most $K$ nonzero trits below $L$, since the shifted word vanishes there.

Take $W=2L$ and $u=1$ in [CV, Theorem 2]. The multiplier $3^p-1$ is at most $3^W$ and its product with $2^n$ has a representation by at most $K$ digit differences. Hence the exponents in this range of shifts are covered by at most $100(K+1)^{10}$ intervals of length $410W=820L$. One may take the anchors from this set by the separated version [CV, (2)].

For $i=R$ take the last range $p\geq 2^R$. Set $L=2^R$. Its exponents still have at most $K$ nonzero digits below $L$ and they already lie in $[0,L)$ by the range bound. A single interval suffices.

Applying the preceding low word estimate to each interval gives, for each of the $R+1$ ranges, at most

$$100(K+1)^{10}\cdot1640(K+1)\cdot41000(K+1)^{10}$$

exponents. This proves Theorem 6. Since $J_t=O(t\log(2t))$, its right hand side has order $O(K^{22}\log(2K))$ as $K$ grows.

### Direct route to the convergent series

For the stronger result keep the same partition into shift ranges and the same bound of $100(K+1)^{10}$ covering intervals per range. Replace only the estimate inside each interval. Instead of the empty block argument, apply the moving boundary proof to the supports of the ordinary digits of the complete powers $2^n$. The local comparison still holds for these supports, as detailed on the next page.

This avoids the passage through general signed products in Theorem 2. In particular the formal proof of Theorem 1 requires no bound for the full class of sparse polynomial multipliers.

<!-- page -->

## 8   The formal proof of Theorem 1

For the ordinary words take the full support $S_n$ of $2^n$. The local alternatives for exact ordinary words are proved by the [CV] Lean library in the namespace Ternary.Scale. They use coefficients in $\{1,2\}$ and the scale parameter $W=1$. We keep only centers $i$ with $i+\lfloor R_m\rfloor<L$. Every position $k$ in the surrounding intervals then satisfies $k+\lfloor a\rfloor<L$.

The new comparison is valid even for $R_m\geq L$, since then the coarse packing is empty. The use of a positive coarse packing in the induction is restricted to radii below $L$. After (8) the Lean proof uses the square as a lower bound for the power $\alpha$ of the rank multiplied by $\lambda_j$. With $D=D_j$ we have $L/(16D)\geq64$ and at most $L/D$ points in a class. Its contribution is at most $256DM/L$. The widths form a geometric progression with ratio $5/2$ and never exceed $L/1024$, so the sum is at most $M$.

In an interval of length $820L$, first split into $820\cdot1024$ parts of length $L/1024$ and then into residue classes modulo 410. If the lowest $L$ digits of each power have at most $K$ nonzeros, the starting packing is at most $K$. The bound from §5, or direct spacing for $L\leq256$, gives at most

$820\cdot1024\cdot410\cdot2000(K+1)^\alpha$

exponents in the original interval. Combining with the preceding page yields the formal estimate

$|E_K|\leq(R+1)\cdot100(K+1)^{10}\cdot688\,537\,600\,000(K+1)^\alpha.$

For $K=2^{j+1}$ use $R+1\leq32\cdot2^j(j+40)$. The contribution from $2^j\leq D(n)<2^{j+1}$ is bounded by a constant times $(j+40)(2^\alpha/2^{10})^j$. The ratio is below one, proving Theorem 1.

### Statement and dependencies

In the **variable** project, **Contracts.lean** states the minimum, the series, the assertion for any sequence of shifts, and the explicit count in terms of ordinary digits with zero padding. The proof has no finite-search input. The same file records the more general count and uniform moment of Theorem 2, and the explicit estimate of Corollary 5 for signed sums of progressions.

<!-- page -->

## References and verification

**[CV]** Jorge Camarero Vera, research direction and supervision. How many powers of two have few nonzero ternary digits? Result V in the repository on Erdős problem 406, 18 December 2026. See the accompanying disclosure of AI contributions. The original includes a Lean library.

[Research note, verification material and Lean sources](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers)

[Original paper, including the exact-pair argument in §§5–7](https://github.com/Shagai/erdos406-results/blob/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers/paper/sparse-powers.pdf)

The interior packing comparison, scales and numerical groups in §§3–5 adapt [CV, §§3–10]. The main changes are restriction to a finite low word, a scale-dependent boundary, separate terminal classes and a new exponent in the contraction estimate. The descent in §6 allows unbounded substitution exponents. The paper and data in [CV] carry the Creative Commons Attribution 4.0 license. We import the Lean library and adapt parts of its packing proofs under the MIT license. See the notice in the source tree.

[CC BY 4.0 terms for the source paper and data](https://creativecommons.org/licenses/by/4.0/)

**Problem context.** Erdős problem 406 asks whether only finitely many powers of two have no ternary digit equal to two. The known clean exponents are $0,2,8$. This note provides restrictions on possible further examples. It does not prove that the full set of clean exponents is finite.

[Problem statement and discussion](https://www.erdosproblems.com/forum/thread/406)

[Problem index and related manuscripts](https://aixiv.online/problems/erdos-406)

### Reproduction and disclosure

For the numerical inequalities in §5 run the script **charges.py** in the source directory. It uses exact fractions and explicit bounds for the infinite tail. The repository includes the Lean 4.36.0 proofs of Theorems 1, 2 and 6 and Corollary 5. These proofs do not use the script. The proofs use the pinned [CV] library and the three standard foundational axioms reported in the verification notes.

[Public repository with source files and verification instructions](https://github.com/lizisama0712-cell/erdos-406-ternary-weights)

**AI disclosure.** OpenAI Codex (GPT-6) developed these arguments, the additional code and the text at the request of the publishing account holder. This is an AI-generated, unrefereed research note. No independent human verification, endorsement by the authors cited above, or claim of priority is made.
