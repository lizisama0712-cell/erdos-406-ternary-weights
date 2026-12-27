# Sumsets and cubes among exponents of clean ternary powers of two

**Research note VI**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Let $\mathcal E$ be the set of $n\geq0$ for which every ordinary ternary digit of $2^n$ is 0 or 1. Consider two finite sets of integers $A$ and $B$. Suppose that all the entries $a+b$ of the resulting table lie in one interval of length $N$ and belong to $\mathcal E$.

> **Sumsets.** For all such nonempty sets we have $\log |A|\log |B|\ll \log(2N)\log\log(4N)$.

In particular, if one set has at least $N^\gamma$ members for some fixed $\gamma>0$, the other has at most a power of $\log(2N)$, with exponent depending only on $\gamma$. In general the smaller set has size at most

$$\exp\left(O\left(\sqrt{\log(2N)\log\log(4N)}\right)\right).$$

### A second restriction

Suppose every subset sum of $h$ positive integer steps, translated by one integer, belongs to $\mathcal E$ and lies in an interval of length $N$. For every integer $r\geq2$ we prove

$$h=O_r\left((\log(2N))^{1/r}\right).$$

Every fixed positive power of $\log N$ thus exceeds the dimension for sufficiently large $N$. The vertices need not be assumed distinct. The same dimension bound holds even when each power may omit a different digit.

### What the argument uses

The sumset estimate uses two trees of ternary prefixes. A second-order argument gives an explicit square-root bound for cubes. For the stronger asymptotic result we use finite Ramsey theory, a compact semigroup of shifts, and an ordered factorization. Each fixed estimate needs only a logarithmic number of low digits.

**Status.** These are partial results on Erdős problem 406. An infinite set could have few additive configurations. The proofs do not rely on a finite search. This AI-generated note is unrefereed.

<!-- page -->

## 1   Rectangles of products

Let $[z]_j$ denote the ternary digit at position $j$, with position zero the units place. All statements about finitely many digits apply to integers or to 3-adic integers. Equivalently, compute the least nonnegative residue modulo a sufficiently large power of three. Write $v_3$ for the exponent of three and set $v_3(0)=+\infty$.

Fix an integer $D\geq1$. Let $X,Y$ be finite nonempty sets of 3-adic units, each set lying in one residue class modulo three. Assume the elements within each set are distinct modulo $3^{D+1}$. Take a unit $u$ and an arbitrary 3-adic integer $b$.

> **Theorem 1.** Suppose that at each of the lowest $2D$ positions, the digit of $uxy+b$ takes at most two values as $(x,y)$ ranges over $X\times Y$. If $D\geq8$, then

$$\log_2|X|\log_2|Y|\leq D^2 h_2\left(\frac{4D-2}{D^2}\right)
\leq (4D-2)\log_2\left(\frac{eD^2}{4D-2}\right).$$

Here $h_2(t)=-t\log_2 t-(1-t)\log_2(1-t)$ is the binary entropy, extended by continuity at 0 and 1. The simpler bound $D^2$ holds for every $D$. The two possible digits can depend on the position.

### A small example

With $X=\{1,4,28\}$ and $Y=\{1,10,82\}$ take $u=1,b=0$. These are the products in ordinary ternary.

| $x$ | $y=1$ | $y=10$ | $y=82$ |
|---|---|---|---|
| $1$ | 1 | 101 | 10001 |
| $4$ | 11 | 1111 | 110011 |
| $28$ | 1001 | 101101 | 10011001 |

Both sets have two possible levels for the first difference of two elements. They are $1,3$ in the rows and $2,4$ in the columns. At position five, $1+4=3+2$ gives two contributions. The proof accounts for both without requiring uniqueness of the sum.

<!-- page -->

## 2   From exponents to products

Take nonempty finite integer sets $A,B$ for which the sums $a+b$ are nonnegative. Suppose their largest and smallest sums differ by at most $N$, where $N\geq1$. Each of the two sets then has diameter at most $N$. Put

$$D=1+\lfloor\log_3 N\rfloor.$$

> **Corollary 2.** If each $2^{a+b}$ has its lowest $2D$ digits in $\{0,1\}$, Theorem 1 applies with the sizes $|A|$ and $|B|$. This includes $A+B\subseteq\mathcal E$.

The units digit forces every sum to be even. For $a_0=\min A$, take

$$X=\{2^{a-a_0}:a\in A\},\qquad Y=\{2^{a_0+b}:b\in B\}.$$

All displayed exponents are nonnegative and even. The products give the desired powers without multiplicities affecting either size. For a positive even $r$ we have

$$v_3(2^r-1)=1+v_3(r). \qquad (1)$$

Indeed $4^t-1$ has valuation one when $3$ does not divide $t$, by expanding $(1+3)^t$. Cubing a number congruent to one modulo three increases the valuation of its difference from one by exactly one. This proves (1). Differences within either set of units thus have valuation at most $D$ for distinct elements, as required.

### Other digit pairs and translations

More generally consider $u2^{a+b}+c$ with $3\nmid u$. Suppose that at each of the lowest $2D$ positions the digit lies in a set of size at most two common to the whole table. Neither set of exponents need have constant parity. Keep a largest parity class from each and use the same construction. The two resulting sets of units each lie in one residue class modulo three. Apply Theorem 1 with $b=c$ in its notation.

In this version replace the two logarithms on the left by $\max(0,\log_2|A|-1)$ and $\max(0,\log_2|B|-1)$. The digit restrictions are required on the signed 3-adic values.

<!-- page -->

## 3   Mixed differences of one digit

Write $f_j(x,y)=[uxy+b]_j$. Fix distinct rows $x,x'$ and distinct columns $y,y'$. Set $k=v_3(x'-x)$ and $l=v_3(y'-y)$. The alternating sum of the four original entries equals $u(x'-x)(y'-y)$ and has valuation $k+l$. Consider the integer

$$\Delta_j=f_j(x',y')-f_j(x',y)-f_j(x,y')+f_j(x,y).$$

If the two possible digit values at position $j$ have difference $d_j>0$, then

$$\Delta_j\in\{0,\pm d_j,\pm2d_j\},\qquad d_j\in\{1,2\}.$$

For a constant digit $\Delta_j=0$. Thus divisibility by three forces actual equality to zero, even if the possible digits are 0 and 2.

### The first possible interaction

At every indicated position that is tested we have

$$\Delta_j=0\quad(j<k+l),\qquad \Delta_{k+l}\not\equiv 0\ \ (\mathrm{mod}\ 3). \qquad (2)$$

For the first assertion proceed by induction. The lower differences vanish as integers, so dividing the original alternating sum by $3^j$ leaves $\Delta_j$ modulo three. This is zero for $j<k+l$. At equality the quotient is a unit. In particular all carries from lower digits have been accounted for.

### Split levels are disjoint

Suppose $k=l$. At position $k$ both the change from $x$ to $x'$ and that from $y$ to $y'$ must be nonzero because multiplication by a unit preserves valuations of differences. Yet $\Delta_k=0$ by (2). The two parallel row changes agree, and so do the two parallel column changes. The four digits are therefore of the form

$$c,\quad c+a,\quad c+b',\quad c+a+b',\qquad ab'\ne0.$$

There are at least three distinct values. This is impossible. In particular $k+l\leq2D-1$, so the last digit needed in (2) is always available.

<!-- page -->

## 4   Choosing children in two prefix trees

At level $k=1,\ldots,D$, group $X$ by residues modulo $3^k$. Each group is a node and its children are the nonempty classes modulo $3^{k+1}$ in that node. The initial node contains the whole set and the final children are singletons. Use the same construction for $Y$.

Each node has at most two children. Fixing $y$, distinct children at level $k$ give different values of $[uxy+b]_k$ since $uy$ is a unit. The same holds with the two variables exchanged. This proves the elementary bounds $|X|, |Y|\leq2^D$.

### When both nodes split

A node is a split if it has two children. Fix a tested digit $s$. Call a pair of split nodes $U,V$ at levels $k,l$ a match for this digit if $k+l=s$. Taking one representative from each child on both sides gives a nonzero mixed difference at $s$.

The sign or size of that difference need not be inferred from its residue. Replacing a representative by another in its own child changes the difference by zero. Indeed the new row difference has valuation greater than $k$ or the new column difference has valuation greater than $l$. Apply the first part of (2).

### A nonconstant row forces identical rows

Choose a row $x$ in $U$ that is nonconstant on $V$ at position $s$. Such a row exists by the nonzero mixed difference. Write $U^+$ for its child. For each $x'$ in the same child,

$$y\longmapsto f_s(x',y)-f_s(x,y)$$

is constant on $V$ by the first part of (2). That constant must be zero, since $f_s(x,y)$ takes both allowed values on $V$. All rows in $U^+$ thus agree on $V$ and are nonconstant there.

By symmetry choose a child $V^+$ whose columns agree on $U$ and are nonconstant there. Fix these two choices for each match. They may depend on both nodes.

<!-- page -->

## 5   The order in which choices can occur

Select independent uniform leaves $x\in X$ and $y\in Y$. Write $U_k(x)$ and $V_l(y)$ for the nodes containing them at levels $k,l$. Let $p_k(x)$ be the relative size of the smaller child of $U_k(x)$, with value zero if this node does not split. Define $q_l(y)$ similarly.

Fix a digit $s$ again. List all the matches of the two paths with $k+l=s$ in order of increasing $k$. They appear in decreasing order of $l$. The first path takes its chosen child at a match if $x\in U^+$, and the second does so if $y\in V^+$.

> **Lemma 3.** The first path cannot take its chosen child at one match and the second path take its chosen child at a strictly later match.

Suppose this happens at matches $i,j$ with $k_i<k_j$. We have $l_i>l_j$. The choices then give

$$U_j\subseteq U_i^+,\qquad V_i\subseteq V_j^+.$$

The rows in $U_i^+$ agree on $V_i$. Thus each column in $V_i$ is constant on $U_j$. The defining property of $V_j^+$ says that each such column is nonconstant on $U_j$. This contradiction proves the lemma.

### An illustration with two matches

In the example of Section 1 the digit at position five gives this matrix.

| Row | Column 1 | Column 10 | Column 82 |
|---|---|---|---|
| $1$ | 0 | 0 | 0 |
| $4$ | 0 | 0 | 1 |
| $28$ | 0 | 1 | 0 |

For $(k,l)=(1,4)$ the nonconstant row on columns $1,82$ is row 4. At $(3,2)$ the nonconstant column on rows $1,28$ is column 10. A path passing through both matches takes neither of these particular children. The lemma also permits both chosen children to be taken at a single match.

<!-- page -->

## 6   An estimate for each digit

> **Lemma 4.** For each fixed integer $s$ the two paths satisfy

$$\mathbb E\sum_{k+l=s}\min\{p_k(x),q_l(y)\}\leq 2 .\qquad(3)$$

The sum is over levels from 1 to $D$. Unmatched pairs of levels contribute zero. Along the ordered matches let $a$ be the first index at which the first path takes its chosen child. Set $a=+\infty$ if it never does so. Let $c$ be the last index at which the second path takes its chosen child, with $c=-\infty$ if there is none.

By Lemma 3, $c\leq a$. Each match therefore occurs either in the initial portion through $a$ or in the final portion from $c$ onwards. We can afford to count a match in both portions.

### Starting at the first tree

Fix the entire second path. Reveal the first path in order of increasing $k$. Just before revealing the child at level $k$ we know the current node, whether there is a match, and whether any previous match has used a chosen first child. At a match we also know the prescribed child $U^+$.

Given this information the probability of taking $U^+$ is $|U^+|/|U|$, at least $p_k(x)$. Multiply by the indicator of a current match with no earlier such success. Its product with the conditional probability has expectation equal to the probability of a first success at this level.

Summing over $k$ gives expected sum of $p_k(x)$ over the initial portion at most one. Including the match at $a$ matters, since the indicator used above is determined before the random choice. The estimate persists upon averaging over the second path.

### Starting at the second tree

Now fix the first path and reveal the second in increasing $l$. This traverses the same matches in reverse order. The identical argument bounds the expected sum of $q_l(y)$ over the final portion by one. The minimum in (3) is bounded by the respective summand on each portion, proving the claim.

<!-- page -->

## 7   From two paths to the size of the table

The conditional entropy of choosing a child is $h_2(p_k(x))$ in the first tree. Along a path, the logarithms of the ratios of parent size to child size telescope. Their sum is $\log_2|X|$. Taking conditional expectations at the successive levels gives

$$\log_2|X|=\mathbb E\sum_{k=1}^D h_2(p_k(x)),\qquad
\log_2|Y|=\mathbb E\sum_{l=1}^D h_2(q_l(y)).$$

The paths are independent, so we can multiply these identities inside a single expectation. On $[0,1/2]$ the function $h_2$ is increasing and at most one. Thus

$$h_2(p)h_2(q)\leq h_2(\min\{p,q\}).$$

### Averaging over positions

Choose two levels $K,L$ uniformly and independently from 1 through $D$, independently of the paths. Put $Z=\min\{p_K(x),q_L(y)\}$. Equation (3) and the at most $2D-1$ possible sums of the levels give

$$\mathbb E Z\leq\frac{4D-2}{D^2}.$$

In particular the small probabilities at very uneven splits are kept in the average. Bounding the entropy of each level separately would lose information about how often these splits occur.

By concavity of binary entropy,

$$\log_2|X|\log_2|Y|\leq D^2\mathbb E h_2(Z)\leq D^2 h_2(\mathbb E Z).$$

When $D\geq8$ the bound on $\mathbb E Z$ is at most $1/2$. Applying monotonicity and then $h_2(t)\leq t\log_2(e/t)$ completes Theorem 1. The last inequality follows from $-(1-t)\log(1-t)\leq t$.

**Refinement.** One may average over just the two sets of split levels. If these have sizes $d_1,d_2$ and their sums take $r$ different values, replace $D^2$ by $d_1d_2$ and the argument of $h_2$ by $\min(1/2,2r/(d_1d_2))$. If one has no splits the product of logarithms is zero.

<!-- page -->

## 8   Intersections of multiplicative translates

Let $\mathcal C$ consist of all 3-adic integers with digits in $\{0,1\}$. Suppose $\mathcal X,\mathcal Y$ are nonempty subsets of $1+3\mathbb Z_3$ such that

$$\mathcal X\mathcal Y\subseteq\mathcal C.$$

Write $N_{\mathcal X}(D)$ for the number of classes modulo $3^{D+1}$ that meet $\mathcal X$, and similarly for $\mathcal Y$. Selecting one representative from each class and using Theorem 1 gives

$$\log_2 N_{\mathcal X}(D)\log_2 N_{\mathcal Y}(D)
\leq(4+o(1))D\log_2 D. \qquad (4)$$

The issue here is the simultaneous size of a family of multipliers and its common intersection. The bound does not require either set to be invariant under any map.

### Two consequences

If $\log_2 N_{\mathcal X}(D)\geq\gamma D$ for all sufficiently large $D$ with fixed $\gamma>0$, then

$$N_{\mathcal Y}(D)\leq D^{4/\gamma+o(1)}.$$

Conversely, if $\log N_{\mathcal Y}(D)/\log D\to\infty$, the common intersection

$$\{x\in1+3\mathbb Z_3:xy\in\mathcal C\ \mathrm{for\ every}\ y\in\mathcal Y\}$$

has upper box dimension zero when nonempty. To see this, take that intersection as $\mathcal X$. Equation (4) bounds its logarithmic covering number by $o(D)$. Residue classes modulo $3^{D+1}$ are balls of radius $3^{-D-1}$ in the 3-adic metric, which gives the dimension assertion.

This argument also permits translated targets $uxy+b$ and position-dependent pairs of allowed digits, as in Theorem 1. The choice of digits at each position must be common to the whole product set.

<!-- page -->

## 9   A cube of exponents

A Hilbert cube is the set obtained by starting at $n$ and adding an arbitrary subset of $h$ positive integer steps $d_1,\ldots,d_h$. Assume all resulting exponents are nonnegative and lie in an interval of length $N\geq1$. Let $D=1+\lfloor\log_3 N\rfloor$.

> **Theorem 5.** Suppose that all $2^h$ choices give powers of two with only 0 and 1 in the lowest $2D$ positions. The steps must be even. With $k_i=1+v_3(d_i)$, all entries of the following combined list are distinct.

$$k_i\quad(1\leq i\leq h),\qquad k_i+k_j\quad(1\leq i<j\leq h). \qquad(5)$$

All vertices are distinct, and $h\leq\sqrt{D}+O(D^{1/4})$.

### Digits on the cube

The units digit forces even exponents, including the starting exponent and each singleton increment from it. Set $X=2^n$ and $U_i=2^{d_i}$. By (1), $v_3(U_i-1)=k_i$ and $1\leq k_i\leq D$. For a vector $\epsilon$ of $h$ bits put

$$f_s(\epsilon)=\left[X\prod_{i=1}^h U_i^{\epsilon_i}\right]_s.$$

Write $\Delta_i$ for the change on switching the $i$th bit from zero to one. At every fixed choice of the other bits the original values have a difference of valuation $k_i$ in direction $i$. The mixed difference in distinct directions $i,j$ is a unit times $(U_i-1)(U_j-1)$.

Thus Section 3 applies to each two-dimensional face. The $k_i$ are distinct by the argument on equal split levels, and all pair sums are at most $2D-1$. In particular, on every face we have

$$\Delta_i\Delta_j f_s=0\quad(s<k_i+k_j),\qquad
\Delta_i\Delta_j f_{k_i+k_j}\ne0. \qquad(6)$$

<!-- page -->

## 10   Why no two pairs give the same position

At digit $k_i$ the value of $\Delta_i f_{k_i}$ is always nonzero and is independent of all other bits by (6). It is a difference of two bits, so knowing it determines both of those bits. Consequently $f_{k_i}$ depends only on the $i$th coordinate and changes when that coordinate changes.

Two different choices of a subset therefore give different vertices. Also, $k_i$ cannot equal $k_j+k_l$ with $j,l$ distinct. If all three indices were different, the mixed difference in directions $j,l$ at that position would be both zero and nonzero by (6). Equality when $i$ belongs to the pair is impossible by positivity.

### A collision of two pair sums

Suppose that two different pairs have the same sum. Their indices must be disjoint because the $k_i$ are distinct. Write

$$s=k_i+k_j=k_r+k_t,$$

where $k_j$ is the largest of the four. Both $k_j+k_r$ and $k_j+k_t$ exceed $s$. Hence $\Delta_j f_s$ is independent of coordinates $r,t$. But $\Delta_i\Delta_j f_s$ is nonzero for every fixed choice of the other coordinates.

Fix the bits outside these four. Choose a value of bit $i$ for which $\Delta_j f_s$ is nonzero. This same nonzero difference occurs for all choices of $r,t$. It determines the two values of $f_s$ when $j$ varies. In particular, for either fixed value of $j$ the digit is independent of $r,t$ on this slice. This contradicts $\Delta_r\Delta_t f_s\ne0$ there.

### The role of the powers of two

The argument establishing (5) used only $X$ a unit, $1\leq v_3(U_i-1)\leq D$, and the digit test on all subset products. It thus applies to arbitrary principal units $U_i$ with those valuations. The application to exponents uses (1) to identify the positions and control their size.

<!-- page -->

## 11   Counting the possible levels

The increasing rearrangement $u_1<\cdots<u_h$ of the $k_i$ is a weak Sidon set. That means all sums of two distinct elements have unique unordered representations. We include the short difference argument needed for the leading constant.

A positive difference can occur twice only on a three-term arithmetic progression. Two disjoint representations would give an equality between sums of distinct pairs. There cannot be three representations since among three edges of a fixed length on a line two must be disjoint. At any midpoint there is at most one such progression, since the endpoints sum to twice that midpoint. Thus at most $h$ repetitions occur beyond the first copies of the positive differences.

### Using short index gaps

Take $1\leq r<h$. Use just the $M=rh-r(r+1)/2$ differences $u_{i+j}-u_i$ with $1\leq j\leq r$ and $1\leq i\leq h-j$. There are at least $M-h$ distinct positive integers among them, giving

$$\frac{\max(0,M-h)^2}{2}\ \leq\
\sum_{j=1}^r\sum_{i=1}^{h-j}(u_{i+j}-u_i)
\ \leq\ \frac{r(r+1)}{2}(D-1).$$

For fixed $j$, the inner sum equals the sum of the last $j$ levels minus the sum of the first $j$ levels. This gives the upper bound.

Choose $r=\lceil D^{1/4}\rceil+1$. Either $h\leq r$ or we obtain

$$h\leq\frac{\sqrt{r(r+1)(D-1)}+r(r+1)/2}{r-1}
=\sqrt{D}+O(D^{1/4}).$$

This proves Theorem 5. The estimate uses the distinct pair sums. The additional prohibition against a singleton level equaling a pair sum can rule out specific configurations even when the size test alone does not.

<!-- page -->

## 12   An infinite cube would require large steps

Suppose one fixed $n$ and infinitely many positive steps yield clean powers for every finite subset sum. Order the steps by increasing $k_i=1+v_3(d_i)$. Every finite selection satisfies (5). Applying Section 11 to the first $i$ levels with $D=k_i$ shows that $k_i\geq(1-o(1))i^2$.

> **Corollary 6.** Along an unbounded sequence of indices, $\log d_i\gg i^2\log i$.

Let $A(x)$ count the levels at most $x$. For an integer $L\geq2$ split $[1,L^2]$ into $L$ consecutive intervals of $L$ integers each, with counts $a_1,\ldots,a_L$. Each positive difference occurs at most twice. The number of within-interval pairs is therefore at most $2(L-1)$. Counting all pairs similarly gives $A(L^2)\leq2L+1$. Consequently

$$\sum_{j=1}^L a_j^2\leq4(L-1)+A(L^2)\leq6L+1.$$

### Locating a sparse initial interval

Reverse the summations and apply Cauchy–Schwarz to obtain

$$\sum_{j=1}^L\frac{A(jL)}{j^{3/2}}
=\sum_{t=1}^L a_t\sum_{j=t}^L j^{-3/2}
\leq3\sum_{t=1}^L\frac{a_t}{\sqrt{t}}
\ll\sqrt{L\log L}.$$

The left side is a weighted sum of $A(jL)/\sqrt{j}$ with weights $1/j$ of total at least $\log L$. Some $x=jL\in[L,L^2]$ thus has $A(x)\ll\sqrt{x/\log x}$.

Taking $i=A(x)+1$ gives $k_i>x\gg i^2\log i$ along an unbounded sequence of indices. Finally $d_i\geq3^{k_i-1}$ gives the asserted growth. This is a necessary condition conditional on such a cube existing.

<!-- page -->

## 13   Sharp order for products of arbitrary units

The product of logarithms in Theorem 1 can have order $D\log D$ even when both logarithms have the same order and every digit of every product is tested. For integers $m,L\geq2$ let $D=mL$. Define

$$X=\left\{1+\sum_{i=1}^{m-1}3^{i+mj_i}: 0\leq j_i<L\right\},$$

$$Y=\left\{1+\sum_{j=1}^{L-1}\epsilon_j3^{mj}: \epsilon_j\in\{0,1\}\right\},$$

where all $j_i$ are integers. Each member of $X$ has one occupied position in every residue class modulo $m$. Every occupied position of a member of $Y$ is a multiple of $m$.

### Why there are no carries

In the product, the residue of a given position modulo $m$ determines the term of $x$ that could contribute to it. The position itself then determines the term of $y$. No two contributions coincide and every product is clean. All factors have positions below $D$, so they are separated even modulo $3^D$.

We have $|X|=L^{m-1}$ and $|Y|=2^{L-1}$. Taking $m=\lfloor L/\log_2 L\rfloor$ and letting $L$ tend to infinity gives

$$\log_2 |X|\sim\log_2 |Y|\sim L\sim\sqrt{D\log_2 D/2}.$$

In particular a bound of order $\sqrt{D}$ for the smaller logarithm is false in this model.

### A numerical instance

For $m=3,L=6$ the construction has 36 rows and 32 columns, giving 1,152 entries before coincidences are removed. For $m=4,L=5$ the sizes are 125 and 16. The accompanying code checks all digits of each product in both examples.

<!-- page -->

## 14   Two limitations of short tests

The order of 4 modulo $3^D$ is $3^{D-1}$ by (1). Its powers therefore represent all residues congruent to one modulo three. For each $x\in X$ and $y\in Y$ of Section 13 choose $a_x,b_y\in[0,3^{D-1})$ with

$$4^{a_x}\equiv x,\qquad 4^{b_y}\equiv y\quad(\mathrm{mod}\ 3^D).$$

Both maps are injective since all positions in the factors are below $D$. The exponent sets $\{2a_x\}$ and $\{2b_y\}$ give sums in $[0,4\cdot3^{D-1})$. The powers at all these sums pass a test of the lowest $D$ digits. This supplies no guarantee for the longer test of Corollary 2. It does not produce additional members of $\mathcal E$.

### Cubes at the square-root scale

For a test of precisely $2D$ low digits of products of principal units, the square-root order of Theorem 5 is attainable. Let $p$ be an odd prime, put $D=6p^2$, and take

$$k_i=4p^2+2pi+(i^2\bmod p),\qquad U_i=1+3^{k_i},\qquad 0\leq i<p.$$

Here remainders are nonnegative. The $k_i$ belong to $[2D/3,D)$ and have distinct unordered pair sums. In an equality of pair sums the sums of indices agree by division by $2p$, since two remainders add to less than $2p$. The sums of their squares also agree modulo $p$. As 2 is invertible, the products agree modulo $p$ as well. The two indices are the roots of the same monic quadratic, giving the same unordered pair.

Every sum of three distinct levels exceeds $2D$. Singletons and pairs occupy disjoint sets of positions. Expanding any subset product of the $U_i$ thus gives only zeros and ones below $2D$, with $p=\sqrt{D/6}$ generators. This familiar quadratic construction of a Sidon set is used here only for general multiplicative inputs and a specified precision.

<!-- page -->

## 15   A carry at the third difference

The second-order argument does not extend directly to three directions. Indeed a third difference of a binary digit can equal three. Consider the steps

$$(d_1,d_2,d_3,d_4)=(15140,6576,7776,13122).$$

The levels $1+v_3(d_i)$ are $1,2,6,9$, so the first three add to the last. The powers $2^{d_i}$ modulo $3^{10}$ are $2542,6598,9478,19684$. Start at exponent zero and take subsets of the first three steps. The lower digits in mask order are as follows, with mask $\epsilon_1+2\epsilon_2+4\epsilon_3$.

| Mask | Residue | Lowest ten trits |
|---|---|---|
| 0 | 1 | 0000000001 |
| 1 | 2542 | 0010111011 |
| 2 | 6598 | 0100001101 |
| 3 | 2200 | 0010000111 |
| 4 | 9478 | 0111000001 |
| 5 | 1084 | 0001111011 |
| 6 | 2953 | 0011001101 |
| 7 | 7303 | 0101000111 |

Adding the fourth step adds $3^9$ to each residue, since each is one modulo three. All sixteen powers therefore pass the ten-digit test. The digit at position 8 is one just for singleton choices among the first three steps. Its mixed difference of order three is $+3$. At position 9 the digit is just the fourth bit, with third difference zero.

This exhibits a lower digit supplying $3\cdot3^8=3^9$ in an alternating sum. The example tests only ten digits. Sections 24–26 give a construction in which every digit of every product is tested, with unrestricted principal units.

<!-- page -->

## 16   Bounded multiplicity at every fixed order

A single equality involving three terms is possible. The next result excludes arbitrarily many representations of the same sum, at each fixed order. The argument estimates multiplicity without assuming the absence of lower-digit carries.

Let $X,U_1,\ldots,U_h$ be 3-adic units congruent to one modulo three, with $U_i\ne1$. Put $k_i=v_3(U_i-1)$. The vertices are $X$ times all subset products of the $U_i$. A vertex passes a test of length $m$ if all its digits at positions zero through $m-1$ belong to $\{0,1\}$.

> **Theorem 7.** For every positive integer $r$ there exists a constant $C_r$ with the following property. Suppose that all vertices pass a test of length $K+1$. Then at most $C_r$ subsets of labels satisfy

$$|I|=r,\qquad \sum_{i\in I} k_i=K. \qquad (7)$$

The constant is uniform in $K$, the units and the dimension. No comparability between the levels is required. Sections 17–23 prove the result. Sections 34–36 give $C_3=27000$.

### A consequence for the original problem

**Corollary 8.** If the levels are at most $D$ and every vertex passes a test of length $rD+1$, then $h\ll_r D^{1/r}$. For a fully clean cube of exponents with steps at most $N$, its dimension is $O_r((\log(2N))^{1/r})$ for every fixed $r$.

Indeed, the sum for any $r$-element subset lies between 1 and $rD$. If $h\geq r$, we obtain

$$\left(\frac{h}{r}\right)^r\leq\frac{h(h-1)\cdots(h-r+1)}{r!}\leq C_r rD.$$

For the first inequality each factor $(h-i)/(r-i)$ is at least $h/r$. The case $h<r$ is immediate. For exponents use (1) with $D=1+\lfloor\log_3 N\rfloor$ as in Section 9.

<!-- page -->

## 17   Many rows of the same weight

We prove Theorem 7 by induction on $r$. For $r=1$ take $C_1=1$. If $k_i=K$, toggling bit $i$ changes the digit at $K$ by a fixed nonzero residue modulo three, independent of the other bits. The two choices of that digit are 0 and 1. The residue determines both endpoints. A second bit with the same level would have to change that digit independently, which is impossible.

Assume the statement at smaller positive orders and suppose it fails at order $r\geq2$. Take arbitrarily large families satisfying (7), allowing $K$ and the underlying cube to vary.

### Disjoint rows

At most $C_{r-1}$ of the subsets contain any fixed label $i$. Delete that label and use the smaller-order bound for the sum $K-k_i$. The required shorter test is available for the original cube.

Select one subset and discard all those meeting it. This costs at most $r C_{r-1}$ subsets per selection. Iteration gives arbitrarily long lists of pairwise disjoint rows, with $r$ entries in each. Enumerate the labels in each row in any order. For row $p$ and column set $B\subseteq[r]=\{1,\ldots,r\}$ write

$$k_p(B)=\sum_{j\in B} k_{p,j},\qquad V_{p,j}=U_{p,j}-1.$$

Thus $k_p([r])=K$. Leave all bits outside the rows equal to zero.

### Making column sums monotone

Color each pair $p<q$ by the signs of $k_q(B)-k_p(B)$ for all nonempty proper $B$. Finite Ramsey theory gives arbitrarily long subsequences with all signs fixed. On a sufficiently long such list none of the signs can be zero. A constant sum in columns $B$ would give more than $C_{|B|}$ different subsets of that smaller order.

Thin the rows so that $3^{-K}\prod_{j=1}^r V_{p,j}$ has a fixed residue $\sigma\in\{1,-1\}$ modulo three. This is possible since each product has valuation exactly $K$.

<!-- page -->

## 18   A function on finite words

For a 3-adic integer $z$ let $\lambda_K(z)$ be its least residue modulo $3^{K+1}$ divided by $3^{K+1}$, viewed in the circle $\mathbb T=\mathbb R/\mathbb Z$. This map is additive. A clean prefix puts the result in the closed arc $A=[0,1/2]$ modulo one.

A letter $L$ is a nonempty subset of $[r]$. It selects the columns of one row whose factors $U_{p,j}$ we use. A word is an ordered finite list of letters. We include the empty word and denote the monoid under concatenation by $M$. An empty column choice simply deletes that row.

### Passing to the limit

For each integer $m\geq2$ retain at least $m$ rows so that for every word of length $t\leq m$ the value

$$\lambda_K\left(X\prod_{a=1}^t\prod_{j\in L_a}U_{p_a,j}\right),
\qquad p_1<\cdots<p_t,\qquad (8)$$

varies by at most $1/m$ with the increasing choice of rows. Color each increasing $t$-tuple by the list of intervals of length $1/m$ containing (8) for all words of length $t$. Apply the finite Ramsey theorem successively for $t=1,\ldots,m$. The initial number of rows is unrestricted. All strict signs of Section 17 are preserved.

Pass to a sequence with $m$ tending to infinity on which the signs, including $\sigma$, are fixed. By a diagonal subsequence (8) converges for every fixed word, since $M$ is countable and the circle is compact. Include the empty word, with value $\lambda_K(X)$, in the selection.

Write $f:M\to A$ for the limiting function. Its value on a word can be obtained using any increasing choice of the required number of rows. For example, deleting one row from a fixed list leaves the same limit as reading the shortened word on consecutive rows. The parameters of the cubes may vary along the sequence.

<!-- page -->

## 19   Alternating sums with prescribed columns

Consider a nonempty list of nonempty column sets $B_1,\ldots,B_t$. Call the list heavy if for every placement on increasing rows of our retained lists, once $m$ is sufficiently large, we have

$$\sum_{a=1}^t k_{p_a}(B_a)>K.\qquad(9)$$

Allow arbitrary fixed words $w_0,\ldots,w_t$ before, between and after the specified letters. At each marked position take the alternating sum over all subsets $L_a\subseteq B_a$, with sign $(-1)^{|B_a|-|L_a|}$. Write $\mathcal D$ for the resulting sum in the circle,

$$\sum_{L_1,\ldots,L_t}(-1)^{\sum_a (|B_a|-|L_a|)}
f(w_0 L_1 w_1\cdots L_t w_t).$$

The empty choice deletes a marked letter. There are two identities, valid for all the intervening words.

> If the list is heavy, then $\mathcal D=0$. For the single marked set $B_1=[r]$ we have $\mathcal D=\sigma/3$ modulo one.

### Why these identities are exact

In a fixed finite model reserve the same rows for the marked positions in every summand, including when the choice there is empty. The alternating sum before taking $\lambda_K$ equals

$$X U_{\mathrm{rest}}\prod_{a=1}^t\prod_{j\in B_a}(U_{p_a,j}-1),$$

where $U_{\mathrm{rest}}$ is the product selected by the intervening words. This follows by distributivity. In (9) its valuation is greater than $K$, giving zero. For one full row its valuation is $K$, and after division by $3^K$ the residue is $\sigma$ since $XU_{\mathrm{rest}}\equiv1$ modulo three.

There are finitely many terms for the fixed words. Apply additivity and pass to the limit using Section 18. This proves both identities without treating an individual large mixed difference of digits as a small integer.

<!-- page -->

## 20   A group inside a compact semigroup

We need inverses for a factorization. The following standard compactness argument supplies them. The shift semigroup can contain discontinuous maps, so we give the continuity details.

Take $Y=\mathbb T^M$ with the product topology. For $u\in M$ define $T_u:Y\to Y$ by $(T_u z)(v)=z(vu)$. These maps are continuous and $T_uT_v=T_{uv}$ under composition. The empty word gives the identity map.

Let $S$ be their closure in $Y^Y$ with the topology of pointwise convergence. It is compact Hausdorff by the product theorem. For fixed $q$, the map $p\mapsto pq$ is continuous, and so is $q\mapsto T_u q$ for fixed $u$. It follows first that $T_u q\in S$ for $q\in S$, then that $pq\in S$ for $p,q\in S$.

### An idempotent

Choose an inclusion-minimal nonempty compact left ideal $L$ in $S$. A left ideal satisfies $SL\subseteq L$. Existence follows by the chain intersection argument and Zorn's lemma. For $q\in L$, the compact left ideal $Sq$ is contained in $L$ and hence equals it.

Inside $L$ choose a minimal nonempty compact subsemigroup $C$ by the same argument. For $a\in C$, the set $Ca$ is a nonempty compact subsemigroup contained in $C$, so $Ca=C$. The set of $x\in C$ satisfying $xa=a$ is now a nonempty compact subsemigroup, also equal to $C$. In particular $a^2=a$. Fix such an idempotent $e$.

### Obtaining inverses

The set $G=eSe$ is a monoid with identity $e$ and lies in $L$. For each $q\in G$, choose $p\in S$ with $pq=e$ since $Sq=L$. Then $(epe)q=e$. Every element has a left inverse. This makes $G$ a group, since a left inverse of a left inverse gives the original element by associativity.

<!-- page -->

## 21   Extending the identities to the group

Write $\varepsilon$ for the empty word. For $p\in S$ set

$$\Phi(p)=(p f)(\varepsilon).$$

Evaluation is continuous and $\Phi(T_u)=f(u)\in A$. Hence $\Phi(p)\in A$ for all $p\in S$. On the integer group ring $\mathbb Z[G]$ extend $\Phi$ by addition to a map into $\mathbb T$. A formal sum need not have image in $A$. We use this constraint only on individual group elements.

For each nonempty set of columns $L$ let $g_L=eT_L e$, with $T_L$ denoting the shift for the one-letter word. Use the identity shift for the empty choice, so $g_\emptyset=e$. Put

$$E_B=\sum_{L\subseteq B}(-1)^{|B|-|L|}g_L.$$

For arbitrary background elements $q_0,\ldots,q_t$ of $G$, the value

$$\Phi(q_0 E_{B_1} q_1\cdots E_{B_t} q_t) \qquad (10)$$

is zero for a heavy list. It is $\sigma/3$ for one marked set $[r]$.

### The order of extension

Expand (10). Each $e$ next to a background element can be absorbed, since $eq=qe=q$ in $G$. It remains to evaluate the alternating sum with products $q_0 T_{L_1} q_1\cdots T_{L_t} q_t$. This latter expression is defined for backgrounds in all of $S$.

When all backgrounds are word shifts the two assertions hold by Section 19. Extend them to arbitrary backgrounds one slot at a time, starting with the rightmost slot. At each step all factors to its left are continuous word shifts and those on its right are fixed. The expression is therefore continuous in the current slot. Density of the word shifts gives the assertion at this slot.

After reaching the left end we have the identities on $S$ and can specialize back to $G$. This use of density does not assume joint continuity of composition.

<!-- page -->

## 22   An ordered factorization

Give the nonempty column sets a total order with every strictly decreasing set first and every strictly increasing set last. Here the direction refers to the function $p\mapsto k_p(B)$ along the selected rows. Only $[r]$ is constant. Break ties within each class arbitrarily. Recursively define $b_L\in G$ by

$$g_L=\prod_{\emptyset\ne B\subseteq L}^{\mathrm{order}} b_B.$$

Indeed all factors except $b_L$ are already known by induction on cardinality. If $P_L$ and $Q_L$ are the products of the proper factors before and after $b_L$, respectively, then $g_L=P_L b_L Q_L$. Empty products equal $e$. Put $Z_B=b_B-e$ in the group ring.

### Tracking the union of selected sets

Expand the factorization for each $g_T$ with $T\subseteq L$ by writing $b_B=e+Z_B$. An ordered sublist of factors chosen to supply $Z_B$ appears once precisely when the union of its column sets is contained in $T$. In the alternating sum defining $E_L$ it thus survives exactly when its union equals $L$.

Terms involving the full set $L$ sum to $P_L Z_L Q_L$. All other surviving terms are products of differences on proper sets. Therefore

$$Z_L=P_L^{-1}\left(E_L-
\sum_{\mathcal B} Z_{B_1}\cdots Z_{B_a}\right)Q_L^{-1},\qquad(11)$$

where $\mathcal B$ runs over strictly ordered lists of nonempty proper subsets of $L$ with union $L$. A list has at least two members. The sets may overlap. The order on any such list is the restriction of our one fixed order.

This identity is exact in the group ring. No independent algebraic variables or commutations between factors are required.

<!-- page -->

## 23   Why the other terms disappear

Recursively expand (11) to products of marked factors $E_B$ with arbitrary group elements in between and at the ends. Keep every term separately with its sign. In the expansion of $Z_L$ the direct term is $P_L^{-1} E_L Q_L^{-1}$ with sign $+1$.

**Claim.** Place the marked sets of any term on increasing rows, with weight the sum in (9). Some row $p$ among them has weight $k_p(L)$ at most this sum. The inequality is strict except for the direct term.

The direct term gives equality. For any other term use induction on $|L|$. It comes from a proper cover $B_1,\ldots,B_a$ in (11). Each block of marked factors has weight at least $k_{p_i}(B_i)$ for a representative row $p_i$ within that block. The representative rows strictly increase.

### Comparing all blocks at one row

Take $p_*$ to be the representative of the last decreasing block, or of the first increasing block if none is decreasing. Every decreasing block has its representative at or before $p_*$. Every increasing one has its representative at or after $p_*$. Hence

$$\sum_i k_{p_i}(B_i)>\sum_i k_{p_*}(B_i)\geq k_{p_*}(L).$$

At least one comparison is strict since there are two or more blocks and all proper sets vary strictly. The last inequality uses coverage and positivity. This proves the claim even for overlapping sets.

### Three points in a half circle

For $L=[r]$ every nondirect term is heavy since $k_p([r])=K$. Even with arbitrary surrounding group elements, the direct term has image $\sigma/3$ by (10). Thus for $b=b_{[r]}$ we have

$$\Phi(qb)-\Phi(q)=\sigma/3\qquad(q\in G).$$

Apply this with $q=e$ and $q=b$. The three points $\Phi(e),\Phi(b),\Phi(b^2)$ are equally spaced and cannot all belong to the closed arc $A$ of length $1/2$. They are images of group elements, a contradiction. This proves Theorem 7.

<!-- page -->

## 24   Which single equalities are possible?

Theorem 7 bounds multiplicities. A different question asks whether a specified equality between two subsets of labels can occur at all. Cancel common labels first and assume both sides are nonempty.

> **Proposition 9.** A single equality between sums of levels on disjoint sets of sizes $r,s$ is impossible if both sizes are at most two. For every $r\geq3,s\geq1$ it occurs in a cube with $X=1$ and positive integer generators, every digit of every subset product lying in $\{0,1\}$.

The prohibition follows from (5). This proposition concerns arbitrary principal units and one prescribed equality at a time. It prescribes no numerical values of the levels.

### A construction with three initial factors

Use independent symbols $A_1,A_2,A_3$ and write $T=A_1A_2A_3$. Work with Laurent polynomials over the rationals. Start with three factors $F_i=1+A_i+T/3$.

For each $i<j$ and $h=0,1,2$, introduce a fresh symbol $Z_{ij,h}$. Add $Z_{ij,h}$ to $F_i$ and $3^{-e_h}T/Z_{ij,h}$ to $F_j$, where $e_0=1$ and $e_1=e_2=0$. Finally introduce independent $H,J$. Add $H$ to $F_1$, $J$ to $F_2$ and $T^2/(3HJ)$ to $F_3$. Each factor has ten terms.

For each subset product $P$ of these factors, the coefficients of both $P$ and $(1+T)P$ will be sums of distinct powers of three, with integer exponents of either sign.

### Separating the choices

Group terms by their exponents of the $Z$ variables and of $H,J$. For any $Z$, a nonzero exponent fixes the chosen term, while zero permits both paired terms or neither. The three special terms have exponent vectors $(1,0),(0,1),(-1,-1)$ in $H,J$. Their six nonempty proper subset sums are distinct and nonzero. The zero vector permits all three or none.

<!-- page -->

## 25   The coefficient calculation

Remove all fixed terms as a common monomial times a power of three. Of the available factors choose a subset $L$ in which to select $A_i$, and remove those terms as well. If $n$ factors remain, the possible selections sum to the following polynomials.

$$P_0=1,\qquad P_1=1+T/3,$$

$$P_2=(1+T/3)^2+7T/3=1+3T+T^2/9,$$

$$P_3=(1+T/3)^3+7T(1+T/3)+T^2/3.$$

Using the two terms of a pair contributes $T/3+T+T=7T/3$ summed over its three choices. With three available factors there are three pairs and a possible full triple involving $H,J$. No two pairs can be used simultaneously.

### The only overlap in the remaining symbols

Two choices of $L$ can yield a common monomial only when their products of $A_i$ differ by a power of $T$. This condition persists after multiplication by $1+T$. The only distinct such choices are the empty set and all three labels. They coexist only with all three factors initially available. Combine their contributions by replacing $P_3$ by

$$P_3^*=P_3+T=1+9T+3T^2+T^3/27.$$

The desired coefficient property is now immediate for $P_0,P_1,P_2,P_3^*$. For their products with $1+T$, the corresponding four expressions are

$$1+T,\qquad 1+(4/3)T+T^2/3,$$

$$1+4T+(3+1/9)T^2+T^3/9,$$

$$1+10T+12T^2+(3+1/27)T^3+T^4/27.$$

Use $4=1+3$, $10=1+9$ and $12=3+9$. Restoring the common power of three just shifts the occupied positions. This proves the assertion of Section 24 about $P$ and $(1+T)P$.

<!-- page -->

## 26   Extending and specializing the construction

Adjoin independent symbols $Q_4,\ldots,Q_r$ and $R_1,\ldots,R_{s-1}$. Write $Q=\prod Q_i$ and $R=\prod R_j$, with empty products one. On the left use the three $F_i$ and all $1+Q_i$. On the right use all $1+R_j$ and one final factor $1+TQ/R$.

In any partial product the choices omitting $TQ/R$ have exponents 0 or 1 on the new symbols. Choices using it have $Q_i$ exponents 1 or 2 and $R_j$ exponents $-1$ or 0. In either class the vector of new exponents determines all new choices. The only possible common vector has every $Q_i$ exponent one and every $R_j$ exponent zero. If both classes contribute there, their sum is $QP(1+T)$. Elsewhere we have a monomial times $P$. All coefficients therefore retain the required property.

### Assigning integer positions

Give each independent symbol a real weight $w$, additive on Laurent monomials. Set $\alpha_i=w(A_i)>0$ and $K=w(T)$. Require

$$\alpha_i<w(Z_{ij,h})<K-\alpha_j,\qquad w(H)>\alpha_1,\qquad w(J)>\alpha_2,$$

$$2K-w(H)-w(J)>\alpha_3,\qquad w(Q_i),w(R_j)>0,\qquad K+w(Q)>w(R).$$

This is a nonempty open cone. Start with all $\alpha_i=1$, weights $3/2$ for all $Z,H,J$, positive $Q_i$ weights and sufficiently small positive $R_j$ weights. Exclude the finitely many proper hyperplanes on which distinct formal monomials occurring in the products have equal weights, including the constant monomial. Choose a rational point, clear denominators and scale the weights to separate distinct monomials by more than the full range of coefficient digit offsets. Make all strict inequalities have slack greater than three.

Substitute $3^{w(V)}$ for each symbol $V$. Every nonconstant generator term has positive integral position, and the first positive position of $F_i$ is $\alpha_i$. The translated digit sets are disjoint in every product. Both sums of levels equal $K+w(Q)$, proving Proposition 9.

<!-- page -->

## 27   A restriction on simultaneous equalities

The four-generator construction permits a triple sum to be a single level. Two different triples cannot both hit the same single level in a fully clean cube.

**Proposition 10.** If $k_d=K$, there is at most one three-element subset $I$ with $\sum_{i\in I}k_i=K$. A test of length $K+1$ suffices.

Write $x$ for the vertex and $F=(x\bmod 3^K)/3^K$. Its clean digits imply $0\leq F<1/2$. The digit at $K$ depends only on the bit $d$, by the endpoint argument of Section 17. The set $I$ excludes $d$ by positivity.

For any fixed choice of bits outside $I$, the third mixed difference $\Delta_I x$ has valuation $K$. Thus $\Delta_I F$ is an integer. Its absolute value is less than 2 because each side of the alternating sum contains four terms in $[0,1/2)$. Since the digit at $K$ contributes zero mixed difference, $\Delta_I F$ is congruent modulo three to $3^{-K}\Delta_I x$, a fixed nonzero residue independent of the other bits. Hence $\Delta_I F=\sigma_I\in\{-1,1\}$ on every slice.

### Two characters on independent bits

Choose the bits uniformly and set $\chi_I=\prod_{i\in I}(2\epsilon_i-1)$. Averaging first over the three bits gives

$$\mathbb E[F\sigma_I\chi_I]=1/8.$$

For another such triple $J$, the two different nonempty characters are independent uniform signs. Indeed each has mean zero and their product is a nonempty character, also of mean zero. Consequently $\sigma_I\chi_I+\sigma_J\chi_J$ is 2 with probability $1/4$, and is otherwise nonpositive. The range of $F$ gives

$$\mathbb E[F(\sigma_I\chi_I+\sigma_J\chi_J)]<1/4,$$

contradicting the sum of the two identities. This proves the assertion.

<!-- page -->

## 28   Prime bases and varying forbidden positions

There is a version in any odd prime base $p$. Let $X$ be a $p$-adic unit, $c$ any $p$-adic integer, $U_i\in1+p\mathbb Z_p$ different from one, and $k_i=v_p(U_i-1)$. Consider the values

$$c+X\prod_i U_i^{\epsilon_i}.$$

**Proposition 11.** Suppose that at every position from 0 through $K+1$ these values omit at least one common base-$p$ digit. The digit omitted can vary with the position. Then the number of $r$-element sets with level sum $K$ is bounded in terms of $p,r$ only.

At any one level $k\leq K$ there are at most $p-2$ labels. Selecting the labels at that level changes the digit at $k$ by subset sums of nonzero residues modulo $p$. Adding the choice of a nonzero increment increases the set of attainable residues by at least one unless it is already full. This follows since a nonzero translation generates the additive group. This proves the first-order bound.

### Changes to the proof of Theorem 7

Use the same induction and disjoint rows. Discard rows containing a level-one label. At most $p-2$ rows are lost. All remaining $U_i$ are one modulo $p^2$. After making the proper column sums strictly monotone, keep alternate rows so that any strict change is at least two. Pass to rows with a fixed unit residue of $p^{-K}X\prod_j V_{a,j}$ modulo $p^2$. Fix this residue and a missing digit at position $K+1$ on a subsequence.

Use phases modulo $p^{K+2}$ divided by $p^{K+2}$. All vertex phases lie in a closed arc of length $1-1/p$. The translation $c$ cancels in every nonempty alternating sum. The direct term now gives a fixed unit multiple of $1/p^2$, since all surrounding factors are one modulo $p^2$. The other terms have valuation at least $K+2$ by the strict comparison of Section 23. The group argument forces $p^2$ equally spaced points into this arc, which is impossible.

<!-- page -->

## 29   Different vertices may omit different digits

In base three a further reduction allows a different missing digit for each vertex. First consider $X\prod_i U_i^{\epsilon_i}$ as in Section 16, with $k_i\leq D$. Suppose every vertex omits some digit within its lowest $rD+2$ positions.

Let $k$ be the least level, and suppose at least eight labels have this level. Modulo $3^{k+2}$ the residues congruent to one modulo $3^k$ form a group of order nine. Each of the eight factors has order nine, by the cubing argument of (1). Successively adjoining the choice to multiply by each factor increases the number of products by at least one until the group is filled.

Thus, starting at $X$, positions $k,k+1$ could be set to the two digits different from its units digit. This contradicts the omission. There are at most seven minimum-level labels. Fix their bits so that digit $k$ differs from the units digit. This is possible since even one of them changes digit $k$. No remaining label changes either of these positions.

The other vertices must now all omit the same third digit. Apply Proposition 11 to their cube at each sum up to $rD$. As in Corollary 8, the original number of labels is $O_r(D^{1/r})$.

### Ordinary powers without leading zeros

**Corollary 12.** Suppose each exponent of a Hilbert cube in an interval of length $N$ gives a power of two that omits some ordinary ternary digit. The dimension is $O_r((\log(2N))^{1/r})$ for every fixed $r$.

Let $M$ be the actual sum of the positive steps and $D=1+\lfloor\log_3 M\rfloor$. For bounded $M$ use $h\leq M$. Fix the largest $\lceil h/2\rceil$ steps to be present. Every remaining exponent is at least $M/2$, so for sufficiently large $M$ all powers have at least $rD+2$ ordinary digits. Keep each remaining even step and combine odd steps in pairs, dropping at most one. At least $h/4-1$ steps remain, all even, so the factors are principal units. The starting power may be two modulo three. The argument above only needs it to be a unit, as allowed in Proposition 11.

<!-- page -->

## 30   A second set of levels from the leading digits

A clean cube of exponents satisfies a restriction from the other end of its words. Let $\|x\|$ be distance to the nearest integer and put

$$\rho_i=3^{\|d_i\log_3 2\|},\qquad
l_i=\left\lceil-\log_3(\rho_i-1)\right\rceil.$$

**Proposition 13.** For each fixed $r$ the number of $r$-element subsets with $\sum_{i\in I}l_i=K$ is bounded in terms of $r$ only, uniformly in $K$ and the fully clean cube.

Divide each power by the largest power of three not exceeding it. The normalized values lie in $[1,3/2)$ and have ternary digits 0 or 1. Their logarithms to base three lie in an interval of length $\log_3(3/2)<1/2$. In direction $i$ the change of logarithm is congruent to $d_i\log_3 2$ modulo one. Its value is therefore uniquely determined and independent of the other bits. It is nonzero by unique factorization.

Reverse the bits with negative change. The normalized values now have the form $Y\prod_i\rho_i^{\epsilon_i}$, with $Y\geq1$ and $Y\prod_i\rho_i<3/2$. In particular $l_i\geq1$ and

$$1\leq 3^{l_i}(\rho_i-1)<3.$$

### Reducing to long disjoint lists

Suppose the claim fails, taking $r$ minimal. For $r=1$ the rows are already disjoint. For larger $r$ use the lower orders as in Section 17 to obtain arbitrarily many disjoint rows of common sum $K$. The product bound implies that only a bounded number of factors can have $\rho_i-1$ above any fixed positive threshold.

We can therefore take lists tending to infinite length on which $\rho_i\to1$ uniformly. In particular $K\to\infty$. The columns of any fixed nonempty proper subset can be made strictly monotone in their sums of levels as in Section 17. By further thinning make all strict changes tend to infinity.

<!-- page -->

## 31   An increasing phase at the leading end

In each row $a$, form the real number

$$\theta_a=3^{K-r-2}Y\prod_{j=1}^r(\rho_{a,j}-1).$$

It lies between $3^{-r-2}$ and $1/6$, since the levels sum to $K$. By dividing this bounded interval into finer subintervals, retaining sufficiently many rows and taking a subsequence, make all $\theta_a$ tend uniformly to one $\theta$ in the same closed interval. All thinnings here can be performed for any prescribed finite length and tolerance, starting with sufficiently many rows.

Use the phase $3^{K-r-2}z$ modulo one in place of $\lambda_K(z)$. For all large $K$ this is a nonnegative integer shift of the ternary point, so every normalized vertex still gives a phase in $[0,1/2]$. Form the limiting function of Section 18 and the same group.

### Limits of the alternating sums

For a single marked full row, the alternating sum before reduction modulo one is $\theta_a$ times the product of the factors from the surrounding words. For fixed words that product tends uniformly to one. Thus the limiting difference is $\theta$.

Order the sets as in Section 22 using the new levels $l_i$. When $r>1$, for every other term of the full-set expansion the argument in Section 23 gives a sum of levels at least $K$ plus the least strict change between retained rows for any proper set. This change tends to infinity. There are only finitely many marked factors in each term. Each factor $\rho_i-1$ is less than $3^{1-l_i}$, so the corresponding scaled alternating sums tend to zero. At $r=1$ only the direct term occurs.

The extension by continuity gives $\Phi(qb)-\Phi(q)=\theta$ for all $q$ in the group. Hence the entire forward orbit $\Phi(e)+j\theta$ lies in the closed half circle. This is impossible. Starting in $[0,1/2]$, the first increment that crosses $1/2$ lands below 1 since $0<\theta\leq1/6$. This proves Proposition 13.

<!-- page -->

## 32   Verification and limits

The proofs above do not assume a search result. The program `src/rectangles.py` performs finite checks on the path argument, the examples, and the ordered factorization. At $D=3$ it takes the set of all numbers of the form $1+3t$ with $0\leq t<27$ and all trits of $t$ in $\{0,1\}$. It examines pairs of nonsingleton subsets of this set, both containing the integer 1. Of the 16,129 ordered pairs, 20 pass the six-digit product test, comprising 108 entries counted with multiplicity.

For a full-word illustration of Section 24 take generators formed by summing powers of three over the following four supports.

`0 10096 11598 14697 19201 21461 21887 22194 23438 39144`

`0 13637 14070 18269 18734 19877 19944 24447 27547 39144`

`0 15412 15706 16951 17258 19267 20411 20876 39144 42758`

`0 39145`

The first three levels add to the fourth. The code verifies all sixteen products by integer multiplication and ternary division. The largest occupied position is 160191. The mixed third difference at 39144 equals three. These are ordinary integers with no assertion that the generators are powers of two.

### An algebra check

The same program tests (11) in the integer group ring of permutations of four objects. It checks the ordered factorization, alternating sums and contributions grouped by the union of selected sets. It verifies the representative comparison for small lists. These examples do not check the compactness argument or supply numerical constants in Theorem 7.

### What remains open

If one infinite cube existed, in order of increasing step size $d_i$ we would have $\log d_i/i^A\to\infty$ for each fixed $A>0$, by applying Corollary 8 to the first $i$ steps with $r>A$. Even ruling out all infinite cubes would still leave open the finiteness of the exceptional exponents.

<!-- page -->

## 33   A terminating procedure for the constants

One can obtain computable, possibly very large upper bounds for $C_r$ in Theorem 7. This section describes a termination argument. The accompanying examples do not run this procedure.

Start with $C_1=1$. Given all smaller constants, fix an assignment of strictly increasing or decreasing to each nonempty proper column set and fix $\sigma=\pm1$. Order the sets as in Section 22. In the expansion (11) recursively list the sequences of marked sets in all nondirect terms for $L=[r]$, ignoring their group backgrounds. This finite list of sequences depends only on the order.

### A finite feasibility problem

For $n$ rows use one real variable in $[0,1/2]$ for each assignment of a subset of columns, possibly empty, to each row. Impose the two alternating sum constraints of Section 19 at every choice of marked rows and every fixed assignment to the other rows. Require zero modulo one for the listed sequences and $\sigma/3$ for a single marked full set.

This is decidable. Each alternating sum is bounded, so one can enumerate finitely many integer shifts of each equation and decide feasibility of the remaining rational linear inequalities by elimination. Increase $n$ until the system is infeasible.

If this never happened, the row coloring and limiting procedure of Section 18 would apply to these arrays alone, leaving unselected positions blank. Section 19 would follow directly from the imposed constraints. Sections 20–23 then give the same contradiction, since all required nondirect terms are on the list. Thus the procedure terminates.

### Returning to arbitrary rows

Let $m$ be at least two, at least all the first infeasible sizes, and larger than all smaller constants. Take $R$ a finite Ramsey bound for a monochromatic $m$-set with $3^{2^r-2}$ pair colors. Such a bound is computable even by finite enumeration. We may take $C_r=(2R-2)r C_{r-1}$. More subsets give at least $2R-1$ disjoint rows. Retain $R$ with common sign $\sigma$, then $m$ with homogeneous pair colors. The lower orders exclude zero signs. Section 23 gives the prescribed strict inequalities on those rows, contradicting infeasibility.

<!-- page -->

## 34   An explicit bound for triple sums

For triples, the ordered rows of Section 17 also give a direct numerical bound, without compactness or a feasibility calculation.

> **Theorem 14.** In Theorem 7 we may take $C_3=27000$. In particular a test of length $3D+1$ with all levels at most $D$ gives $h(h-1)(h-2)\leq486000D$.

Fix the sum $K$. Two different triples with this sum are disjoint. Otherwise deleting a shared label gives two distinct pairs with common sum smaller than $K$, which is impossible by the proof of (5). That proof needs only digits through the position of the collision. Similarly every level occurring in the triples is distinct.

### Three partial orders

Write the entries of each triple in three columns, in any order. For each column use the strict partial order requiring that this column increase and both others decrease. Any two triples are comparable in one of the three orders. Indeed all three coordinates differ, but the sum is constant.

Assign to each triple three ranks, the lengths of the longest chains ending there in these orders. This is an injection since two comparable elements have different ranks in the relevant order. It suffices to show that a chain has length at most 30.

### A chain of disjoint triples

Take a chain of length $t$ and name the levels in row $i$ by $a_i,b_i,c_i$, with the $a_i$ increasing and the $b_i,c_i$ decreasing. Write the corresponding factors as $A_i,B_i,C_i$ for this argument. Put

$$Z=X\prod_{i=1}^t A_i^{x_i}B_i^{y_i}C_i^{z_i},\qquad
H_m=\exp(2\pi\mathrm{i}m\lambda_K(Z)),\quad m=1,2.$$

Use independent uniform bits throughout. The labels outside the chain are fixed to zero. We will bound each of the two Fourier averages by the same quantity tending to zero with $t$.

<!-- page -->

## 35   Averaging over two columns

Fix $m\in\{1,2\}$ and write $H=H_m$. At stage $i$ use two independent copies of the first $i$ bits in the $y$ column and two in the $z$ column. Keep the suffixes and the whole $x$ column common. Let $H_{ab}$ be the function evaluated with copies $a,b\in\{0,1\}$ and put

$$M_i=\mathbb E H_{00}\overline{H_{01}}\ \overline{H_{10}}H_{11}.$$

This is an average of fourth powers of box norms. We have $M_0=1$ and $M_t\geq|\mathbb E H|^4$, by two applications of Cauchy–Schwarz on the columns followed by Jensen's inequality on $x$.

### The phase of the new square

Fix all common suffix bits, all $x$ bits except $x_i$, and the four new bits $y_i^0,y_i^1,z_i^0,z_i^1$. The ratio of the four-corner products when $x_i$ is turned on and off is the phase of

$$mU(A_i-1)(Y_0-Y_1)(W_0-W_1),$$

with the map $v\mapsto\exp(2\pi\mathrm{i}\lambda_K(v))$. Here $Y_a$ and $W_b$ are the products of the first $i$ selected $B$ and $C$ factors in the indicated copies. The common product $U$ is one modulo three.

Since the earlier $b$ levels are strictly greater than $b_i$, we have

$$Y_0-Y_1\equiv(y_i^0-y_i^1)(B_i-1)\quad(\mathrm{mod}\ 3^{b_i+1}).$$

The corresponding formula holds for the $c$ levels. As $a_i+b_i+c_i=K$, the ratio is independent of all earlier copy bits. It equals one unless both new pairs differ. In that event the ratio is a primitive cube root of unity. Hence averaging over $x_i$ saves a factor $1/2$ in absolute value on this event, also after averaging over the earlier copy bits.

<!-- page -->

## 36   The contraction for a chain

For fixed new bits and common data, let $R_0,R_1$ be the two four-corner averages over the earlier copy bits with $x_i=0,1$. By Section 35 their absolute values agree and

$$\left|\frac{R_0+R_1}{2}\right|=\alpha\frac{|R_0|+|R_1|}{2},$$

where $\alpha=1/2$ if both new pairs differ and $\alpha=1$ otherwise.

### Comparing the four slices

Each $R_d$ is a box average of four functions on the earlier $y,z$ prefixes. Its absolute value is at most the arithmetic mean of the four individual box norms to the fourth power. Indeed, first pair the two functions using each common $z$ copy, then apply Cauchy–Schwarz over the two $y$ copies. Each resulting square average is bounded by the geometric mean of the two individual fourth powers by Cauchy–Schwarz over the two $z$ copies. This gives the product of the four norms. Apply the arithmetic-geometric mean inequality.

Each individual fourth power depends only on the new bits at its own corner and the common data. Conditional on that corner, the other two new bits are independent and uniform. Thus the conditional average of $\alpha$ is $7/8$. Averaging the bound gives

$$M_i\leq(7/8)M_{i-1},\qquad |\mathbb E H_m|^4\leq(7/8)^t.$$

### Clean digits give a lower bound

Put $u=\lambda_K(Z)$ in $[0,1/2]$. Its first ternary digit after the point places it in $[0,1/6]\cup[1/3,1/2]$. Therefore $0\leq\sin(2\pi u)\leq\sqrt{3}/2<7/8$. Write $b=\max_m|\mathbb E H_m|$. Using $\sin(2\pi u)\geq(8/7)\sin^2(2\pi u)$ gives $b\geq(4/7)(1-b)$, hence $b\geq4/11$.

Since $(7/8)^{31}<(4/11)^4$, the chain length is at most 30. The rank injection gives $30^3$ and proves Theorem 14 by counting triple sums up to $3D$.

<!-- page -->

## 37   Sources and context

The starting problem is the question of Erdős on powers of two with only zeros and ones in base three. We study a property of the set of exponents and do not assert that no further powers exist. The manuscript and verification code were generated by OpenAI Codex at the request of the publishing account holder. They have not undergone independent human review. We make no priority claim.

[Statement and background on Erdős problem 406](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0406)

### The ternary orbit and multiplicative intersections

J. C. Lagarias studies the ternary orbit, the 3-adic analog and counting problems for exceptional exponents. Sections 1–8 here concern a complete product of two sets and simultaneous covering numbers.

[J. C. Lagarias, Ternary expansions of powers of 2](https://arxiv.org/abs/math/0512006)

For the study of multiplicative translates of the ternary Cantor set over the 3-adics, see the following papers.

[W. Abram and J. C. Lagarias, Multiplicative translates](https://arxiv.org/abs/1308.3133)

[W. C. Abram, A. Bolshakov and J. C. Lagarias, Two infinite families](https://arxiv.org/abs/1508.05967)

### Standard tools

The difference count of Section 11 and the quadratic construction in Section 14 use classical Sidon set methods. For an overview see the survey below.

[Sidon sets from Erdős and Turán to yesterday](https://doi.org/10.1112/jlms.70702)

Sections 17–18 use the finite Ramsey theorem. Section 20 gives the needed compact semigroup argument in full. For the general theory see N. Hindman and D. Strauss, *Algebra in the Stone-Čech Compactification*, second edition, Chapters 1–2, in particular Theorem 2.8.

[Hindman and Strauss, compact right topological semigroups](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Hindman_Strauss%20-%20Algebra%20in%20the%20Stone-Cech%20compactification%20%282012%20-%202nd%20ed%29.pdf#page=61)

[Verification guide and companion notes](https://github.com/lizisama0712-cell/erdos-406-ternary-weights)
