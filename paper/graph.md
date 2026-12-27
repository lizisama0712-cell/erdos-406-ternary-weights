# Simultaneous ternary digit tests and distance graphs

**Research note XII**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Let $\Sigma$ be the set of 3-adic integers whose digits all belong to $\{0,1\}$. For $J\geq2$, let $V_J$ consist of those $x\in\Sigma$ for which there are positive integers

$$1=M_1<M_2<\cdots<M_J,\quad M_i\equiv1\pmod{3},\quad M_ix\in\Sigma\quad(1\leq i\leq J).$$

The multipliers may depend on $x$. For $s\geq1$ let $\rho_s$ be the unique positive root of $2\rho_s^2+\rho_s^{2s+1}=1$. Put $d_s=-\log_3\rho_s$ and $d_*=\frac{1}{2}\log_3 2$.

> **Theorem A.** For every $J\geq2$, the Hausdorff and packing dimensions are

$$\dim_H V_J=\dim_P V_J=d_{J-1}.\tag{1}$$

The single family consisting of $1$ and $1+3^{2i-1}$ for $1\leq i\leq J-1$ attains the bound. In particular the approach to the limiting dimension satisfies

$$\dim_H V_J-d_*\sim\frac{2^{-J}}{\sqrt{2}\ln3}.$$

We prove a finite-word bound that allows arbitrary intercepts and also gives estimates for translates of prescribed patterns of exponents.

### An extremal problem on the line

Among graphs on the integers with $s$ forbidden positive distances, the first $s$ odd distances maximize the exponential growth rate of independent sets in long intervals. The rate is $1/\rho_s$. We prove a weighted version and use a related entropy argument on the tree of multipliers.

**Partial result on Erdős problem 406.** The formula allows the starting point and multipliers to vary. We do not settle finiteness of the exponents $n$ with $2^n\in\Sigma$. This AI-generated manuscript has not been peer reviewed.

<!-- page -->

## 1   What the two counts measure

In Erdős problem 406 the starting point is fixed at 1 and we ask about powers of two. The generalized problem allows other starting points, other multipliers and simultaneous tests. In (1) the number $J$ includes the identity. The starting point and the multipliers have different roles.

### Earlier results

Abram and Lagarias [1] considered the analogous infinite-visit question, recording the lower bound $d_*$ from a construction of Bolshakov. Iuzhakov [2, §15] established the matching upper bound and the limiting value of the finite-visit dimensions. His working manuscript gives an upper estimate for the excess on the scale $1/\ln\ln J$. We use the same convention for $V_J$ as in [2]. We determine each finite-visit dimension.

The $J=2$ Hausdorff bound was known from Abram, Bolshakov and Lagarias [5]. The proof below works directly with finite words. It uses a bipartite double cover as in Zhao [3] and the digit identity from the two-tree argument of Note VI [4]. We include the arguments needed here.

### The main steps

**Step 1.** Normalize the slopes of the tests. Record the distinct orders of their pairwise differences. For each such order $d$, a split in the input tree forces the absence of a split $d$ positions later in at least one child. This gives a graph bound with $s$ forbidden distances, where $s$ is the number of distinct orders.

**Step 2.** Order the $2s$ signed distances. At each successive neighbor one can charge a conditional entropy cost at a previously revealed prefix. A choice of weights gives exactly the growth rate of the odd-distance example.

**Step 3.** A binary tree with $J$ leaves can split more than once at the same level. Unless the input count is already small, a recursion within the slope tree forces it to shed only one leaf at a time until at most five leaves remain.

**Step 4.** A second entropy calculation uses the shape of the slope tree. It recovers the full exponent corresponding to $J-1$ distances even when the actual number of distances is smaller. The estimates for prefixes then give uniform covering bounds.

<!-- page -->

## 2   Digit tests over an arbitrary base

Let $b\geq3$ be an integer. Write $\mathbb Z_b$ for compatible systems of residues modulo the powers of $b$. For nonzero $z$ let $v_b(z)$ be the greatest $k$ with $b^k$ dividing $z$. A unit is an element invertible modulo $b$.

Fix $L\geq1$. For $0\leq t<L$ choose $u_t\in\{1,\ldots,b-1\}$ coprime to $b$. Consider the requirements on $x$ modulo $b^L$ given by

$$M_i x+c_i\equiv\sum_{t=0}^{L-1} u_t f_t(x,i)b^t\pmod{b^L},\qquad f_t(x,i)\in\{0,1\}.\tag{2}$$

All $J$ slopes $M_i$ are units and the $c_i$ are arbitrary elements of $\mathbb Z_b$. At each place the allowed pair of actual digits may be translated separately for each test, as long as its positive difference is $u_t$. Simply subtract the integer having the smaller endpoints as its digits from the intercept for that test.

### Normalization

Suppose two solutions first differ at position $r$. For each $i$ their output difference first appears at $r$ as well, and its leading residue is $\pm u_r$. Thus the leading residue of the input difference is a unit. Moreover the slopes all agree up to sign modulo $b$. If this fails there is at most one solution.

Scale $x$ by the first slope. For a slope with the opposite sign, replace the output $y$ by $\sum_t u_t b^t-y$. This reflection preserves (2) by complementing the bits and replacing the slope by its negative. We can now assume $M_i\equiv1\bmod b$ for all $i$. These changes preserve the number of solutions, including within a given input prefix after rescaling that prefix.

For the normalized slopes set

$$D=\{v_b(M_i-M_j):M_i\ne M_j\}.$$

These are positive integers. Orders at least $L$ do not affect the graph at the current precision.

<!-- page -->

## 3   A mixed digit identity

For a finite set $D$ of positive integers let $G_L(D)$ have vertices $0,\ldots,L-1$, with an edge when the absolute difference belongs to $D$. Write $i(G)$ for the number of independent vertex subsets, including the empty set.

> **Theorem 1.** There are at most $i(G_L(D))$ solutions of (2). The same estimate with $L$ replaced by $L-a$ holds for continuations of any fixed $a$-digit input prefix. For every $D$ a single family of slopes attains equality for all $L$.

Here and below we understand $G_0(D)$ to have one independent set. We begin with the effect of a slope pair at a specific distance.

Let $x,x'$ first differ at position $r$, and $d=v_b(M_i-M_j)$ for distinct slopes. Put

$$F_t=f_t(x',i)-f_t(x,i)-f_t(x',j)+f_t(x,j).$$

The alternating sum of the outputs is congruent to $(M_i-M_j)(x'-x)$, of order $r+d$ before truncation. This use of additivity is valid in composite base because the leading residue of $x'-x$ is a unit. Consequently at the tested positions

$$F_t=0\quad(t<r+d),\qquad F_{r+d}\ne0\quad(r+d<L).\tag{3}$$

For the first part, proceed by induction from the lowest digit. Once all lower alternating sums vanish, $u_tF_t$ is zero modulo $b$. Since $u_t$ is a unit and $|F_t|\leq2<b$, the integer $F_t$ is zero. At $t=r+d$ the residue is nonzero. This accounts for all carries.

### Reading the tree

At level $r$ a node consists of those solution words with a prescribed prefix in places below $r$. It has at most two children since a single unit slope separates distinct input children. If the node splits, the difference

$$f_{r+d}(x,i)-f_{r+d}(x,j)$$

is constant within each child and takes different values in the two children by (3). For equal slopes the corresponding difference is constant over all solution words by the same induction.

<!-- page -->

## 4   The finite comparison

In at least one of the two children the displayed difference is nonzero. There both bits are determined, so at position $r+d$ there is no split in any continuation of that child. This reasoning works for each remaining neighbor of $r$, with the choice of child allowed to depend on the neighbor.

### Counting leaves

Keep a set $S$ of positions still allowed to split. If the node splits at $r\in S$, put $S'=S\setminus\{r\}$. Let $A_0,A_1\subseteq S'$ be the positions ruled out in its two children. Their union covers the remaining neighbors of $r$. With $i(U)$ denoting the independent-set count on an induced vertex subset, we have

$$i(S'\setminus A_0)+i(S'\setminus A_1)\leq i(S')+i(S'\setminus N(r))=i(S).\tag{4}$$

In fact each set on the left is counted at least once on the right. A set counted twice avoids every remaining neighbor of $r$. The last equality separates independent sets according to whether they contain $r$.

Induction over the unexamined positions proves the upper bound. A node with just one child needs no sum. The same proof can start at any input prefix, using the induced graph on the remaining consecutive positions.

### Simultaneous sharpness

Use the digit set $\{0,1\}$, zero intercepts, and the slopes

$$\{1\}\cup\{1+b^d:d\in D\}.$$

They have exactly the indicated set of orders. For the identity slope the input must itself be a binary word. Addition of two such words has digits at most two and gives no carries. Hence the other tests say precisely that the positions occupied by ones form an independent set. This proves Theorem 1.

<!-- diagram distances -->

For example, at one forbidden distance $d$ the graph is a union of paths. If $\ell_j$ counts the positions congruent to $j$ modulo $d$, the count is $\prod_{j=0}^{d-1}F_{2+\ell_j}$, where $F_0=0$, $F_1=1$ and $F_{k+2}=F_{k+1}+F_k$.

<!-- page -->

## 5   An extremal result for distance graphs

Write $s=|D|\geq1$, $m=\max D$. In this part the weights of independent sets may vary with their sizes. For a graph $G$ and $z>0$ let

$$Z(G,z)=\sum_{S\ \mathrm{independent}} z^{|S|}.$$

Let $R=R_s(z)$ be the unique root in $(0,1)$ of

$$(1+z)R^2+zR^{2s+1}=1.$$

> **Theorem 2.** For all positive integers $L$ and all $z>0$,

$$Z(G_L(D),z)\leq R^{-(L+m)}.\tag{5}$$

The largest possible exponential growth rate at fixed $s$ is $1/R$. The maximizers are precisely the dilates of $\{1,3,\ldots,2s-1\}$. In particular, taking $z=1$,

$$\log_2 i(G_L(D))\leq (L+m)\log_2(1/\rho_s).$$

For a given finite set $D$ one can apply the bound to any nonempty subset, keeping the best result. A smaller maximum distance can be useful when $L$ is short. The weight $z$ is needed only for the graph generalization. No weight is put on digit tests in Theorem 1.

### Entropy conventions

We write $H$ for Shannon entropy in bits. If a random independent set $S$ has probability proportional to $z^{|S|}$, then

$$H(S)+(\log_2 z)\,\mathbb E|S|=\log_2 Z(G,z).$$

For any distribution on independent sets the left side is at most the right side by the nonnegativity of relative entropy. We will use the elementary binary version of this fact. If $h_2(p)$ is the entropy of a bit of mean $p$, then

$$h_2(p)+(\log_2 z-u)p\leq\phi(u),\qquad \phi(u)=\log_2(1+z\,2^{-u}).$$

This follows by maximizing the left side at $p=z/(2^u+z)$. The function $\phi$ is convex.

<!-- page -->

## 6   Two layers and ordered neighbors

Let $G=G_n(D)$ with $n>2m$. The bipartite double cover $G'$ has two copies of the vertices. For every edge of $G$ include the two corresponding edges across the layers. By the double-cover argument of Zhao [3],

$$Z(G,z)^2\leq Z(G',z).$$

Indeed, start with two independent sets of $G$. Vertices belonging to both are isolated in their union and are kept in both layers. Each component of the symmetric difference is bipartite. Put that entire component in the layer specified by the original membership of its least vertex. This gives an independent set of $G'$. The bipartition and the choice for the least vertex recover the input. This injection preserves total size.

Choose an independent set of $G'$ with probability proportional to $z$ raised to its size. Denote the two binary vectors by $X,Y$. Put $T=2s$ and let $v_1<\cdots<v_T$ be the signed distances in $D\cup(-D)$.

Let $I$ be independent and uniform on $0,\ldots,n-1$. For $0\leq j\leq T$ define $a_j$ as the probability of

$$m\leq I<n-m,\qquad X_{I+v_1}=\cdots=X_{I+v_j}=0.$$

Thus $a_0=1-2m/n$. Given $X$, any neighbor in the first layer forces a zero in the second. There are at most $2m$ boundary positions, so with $c_0=\log_2(1+z)$,

$$H(Y\mid X)+(\log_2 z)\mathbb E|Y|\leq(2m+n a_T)c_0.$$

Here $|X|,|Y|$ denote the numbers of occupied vertices. To estimate the first layer, set

$$Q=\Pr(X_I=1\mid I,X_0,\ldots,X_{I-1}).$$

The chain rule gives

$$\frac{H(X)+(\log_2 z)\mathbb E|X|}{n}=\mathbb E[h_2(Q)+(\log_2 z)Q].$$

The conditioning is always in order of increasing position. We do not require a stationary process.

<!-- page -->

## 7   Charging each neighbor once

For $0\leq j<T$ let $E_j$ be the event

$$m+v_{j+1}\leq I<n-m+v_{j+1},\qquad X_{I+v_l-v_{j+1}}=0\quad(1\leq l\leq j).$$

All the indicated coordinates precede $I$. Translation of the center to the next neighbor gives

$$\Pr(E_j)=a_j,\qquad \mathbb E[Q\,\mathbf{1}_{E_j}]=a_j-a_{j+1}.\tag{6}$$

Indeed the second expectation is the probability of $E_j$ together with $X_I=1$. Translating back, this is exactly the loss of probability when the next zero is required.

Take nonnegative numbers $\alpha_0,\ldots,\alpha_{T-1}$. Put $A_{-1}=0$, $A_j=\sum_{l=0}^j\alpha_l$ and $U=\sum_{j=0}^{T-1}\alpha_j\mathbf{1}_{E_j}$. By convexity,

$$\phi(U)\leq\phi(0)+\sum_{j=0}^{T-1}\mathbf{1}_{E_j}[\phi(A_j)-\phi(A_{j-1})].$$

At step $j$ the partial sum before the step is at most $A_{j-1}$. The increment of a convex function over a fixed nonnegative step is increasing in the starting point. Summation proves the inequality without any nesting assumption on the events.

Apply the binary inequality of Section 5 with $p=Q$ and $u=U$. By (6) the first-layer expression per vertex is at most

$$c_0+\sum_{j=0}^{T-1} a_j[\phi(A_j)-\phi(A_{j-1})]
+\sum_{j=0}^{T-1}\alpha_j(a_j-a_{j+1}).$$

We choose the weights so that

$$\alpha_j+\phi(A_j)=\log_2 B\quad(0\leq j<T),\qquad \alpha_{T-1}=c_0.$$

All intermediate $a_j$ then cancel. The bound simplifies to

$$c_0+a_0(\log_2 B-c_0)-c_0a_T.$$

The last term cancels the contribution of the interior positions of the second layer.

<!-- page -->

## 8   Solving for the weights

Take $B=R^{-2}$. Since $T=2s$, the defining equation for $R$ is equivalent to

$$B=1+z+z B^{(1-T)/2}.$$

Put $b_{-1}=1$, $b_j=B b_{j-1}-z$ for $0\leq j<T$. The sequence is strictly increasing because $B>1+z$. Set $A_j=\log_2 b_j$, $\alpha_j=A_j-A_{j-1}$. Then

$$\alpha_j+\phi(A_j)=\log_2\left(\frac{b_j+z}{b_{j-1}}\right)=\log_2 B.$$

Write $w=B-1-z$. Iteration and $w^2 B^T=z^2 B$ give

$$b_{T-1}=\frac{w B^T+z}{B-1}=\frac{z(1+z)}{w}.$$

Hence $\phi(A_{T-1})=\log_2(B/(1+z))$, proving $\alpha_{T-1}=c_0$ as required.

### Removing the boundary

On adding the two entropy estimates and using the double cover we get

$$2\log_2 Z(G_n(D),z)\leq 4m c_0+(n-2m)\log_2 B.$$

Now place $k$ independent words of length $L$ in a word of length $n=k(L+m)$, padding each with $m$ zeros. There is no forbidden distance between distinct occupied blocks. Total size is additive, so

$$Z(G_L(D),z)^k\leq Z(G_{k(L+m)}(D),z).$$

Divide the logarithmic bound by $2k$ and let $k$ tend to infinity. This proves (5) since $B^{1/2}=1/R$. It also proves the corresponding upper limit for the growth rate. In fact the rate exists for each $D$, by subadditivity of $\log Z(G_n(D),z)$ on cutting words into two parts.

<!-- page -->

## 9   Attainment by the first odd distances

Take $D=\{1,3,\ldots,2s-1\}$. A word is legal precisely when the gaps between consecutive ones belong to

$$\mathcal R=\{2,4,6,\ldots\}\cup\{2s+1,2s+3,\ldots\}.$$

Indeed, if the distance between any two ones is odd, it contains at least one odd consecutive gap. Under the stated condition that gap alone has length at least $2s+1$.

By the equation for $R$ we have

$$\sum_{d\in\mathcal R}zR^d=z\frac{R^2+R^{2s+1}}{1-R^2}=1.$$

Put a one at position zero. Choose the successive gaps independently, with gap $d$ having probability $zR^d$. For a length $L$ prefix with $k\geq1$ ones and last one at position $t$, the specified gaps contribute a probability factor $z^{k-1}R^t$. The next gap must be at least $L-t$. Its probability of being this large is at most $zR^{L-t}/(1-R)$. Thus

$$\Pr(\mathrm{prefix})\leq z^k R^L/(1-R).$$

Sum over prefixes. Since their probabilities add to one, we obtain

$$Z(G_L(D),z)\geq(1-R)R^{-L}.$$

This gives the claimed rate. Section 9A proves the assertion about equality. We will use the same prefix measure at $z=1$ for the Hausdorff dimension lower bound.

### Dependence on the number of distances

For $z=1$, the equation $2\rho_s^2=1-\rho_s^{2s+1}$ gives $\rho_s\leq2^{-1/2}$ and then $\rho_s=2^{-1/2}(1+O(2^{-s}))$. In particular $\rho_s^{2s+1}\sim2^{-s}/\sqrt{2}$. Hence

$$d_s-d_*=-\frac{\ln(1-\rho_s^{2s+1})}{2\ln3}\sim\frac{2^{-s}}{2\sqrt{2}\ln3}.$$

This computation uses a fixed number of distances at a time in the limiting word count.

<!-- page -->

## 9A   Which distance sets maximize growth?

Let $T=2s$ and use the signed distances $v_1<\cdots<v_T$ of Section 6. If they form an arithmetic progression, symmetry forces them to be the positive and negative odd multiples of $v_{s+1}$. In this case split the vertices into residue classes modulo $v_{s+1}$. The independent-set sum factors over those classes, and Section 9 gives growth rate $1/R$.

Suppose they are not in arithmetic progression. Put $d=v_2-v_1$ and choose the first $j\geq2$ with $v_{j+1}-v_j\ne d$. The preceding gaps are all $d$, so

$$d\notin\{v_{j+1}-v_i:1\leq i\leq j\}.$$

At any index $I$ at least $2m$ places from both ends, prescribe $X_{I-d}=1$ and zeros at the $j$ positions in $E_j$ of Section 7. This is consistent by the displayed exclusion. It gives $E_j$ but excludes $E_{j-1}$.

The probability of this joint event is bounded below uniformly in $n$ and in the indicated index. To see this, also prescribe zeros at all neighbors of the occupied site in the other layer. There are at most $1+j+2s$ prescribed vertices. Whatever the configuration outside them in the random independent set, this pattern is admissible and has conditional probability at least $z/(1+z)^{1+j+2s}$.

Since $\phi$ is strictly convex and every $\alpha_l>0$, the convexity estimate of Section 7 loses a fixed positive amount when $E_j$ occurs and $E_{j-1}$ does not. At step $j$ the previous partial sum is at most $A_{j-1}-\alpha_{j-1}$. The difference between the two increments at these two starting values is positive and independent of $n$.

Thus for large $n$ the expected inequality has a positive gap per vertex. In the last estimate of Section 8 this gives a loss proportional to $n$ in the logarithm, proving strict inequality for the growth rate. This completes Theorem 2.

<!-- page -->

## 10   Two bounds from the tree of slopes

Retain $J\geq2$ distinct normalized slopes in (2), with arbitrary intercepts. Let $X$ now denote a nonempty set of solutions, $D$ the set of orders, $s=|D|$ and $m=\max D$.

> **Theorem 3.** If $J>s+2$, then

$$\log_2|X|\leq(L+m)/2.\tag{7}$$

> **Theorem 4.** For every $J\geq2$ the following bound has the sharp exponential rate.

$$|X|\leq 2^m\rho_{J-1}^{-(L-m)}.\tag{8}$$

We may suppose $L>m$ since there are at most $2^L$ solutions and $2\rho_{J-1}\geq1$. The proof uses (3) on two prefix trees as in Note VI [4] and is independent of the graph growth calculation.

Use one tree for the inputs in $X$, and another for the slopes, reading both from the lowest position. In the slope tree each node is a set of labels $i$ agreeing in their slopes modulo the corresponding power of $b$. It splits at a level $e$ if the next slope digits are not all equal. Its split levels over the whole tree are precisely the elements of $D$.

For an input $x$ the vector $(f_t(x,i))_i$ is called its row at $t$. We will often restrict a row to a node of the slope tree.

### A nonconstant row prevents a split

If the row is nonconstant on any label subset, the input path through $x$ cannot split at $t$. Indeed if $x'$ first differed from $x$ there, the output digit changes at that position would all be the same nonzero residue modulo $b$, because the slopes equal one modulo $b$. Dividing by $u_t$, the bit changes would have to agree in $\{-1,1\}$ since $b\geq3$. This is impossible from a nonconstant binary row.

For a uniform input $x$ let $p_k=p_k(x)$ denote the conditional probability of the smaller child of its node at level $k$, or zero if the node does not split. The chain rule gives

$$\log_2 |X|=\sum_{k=0}^{L-1}\mathbb E h_2(p_k).$$

Each summand is at most the probability of a split at the indicated position.

<!-- page -->

## 11   Trimming the split probabilities

If $\log_2 |X|\leq(L+m)/2$, both conclusions follow from $\rho_{J-1}<1/\sqrt{2}$. Assume the strict reverse inequality. Sort the $L|X|$ numbers $p_k(x)$ in increasing order with repetitions, and keep the first $(L-m)|X|$. Let $P$ be the increasing step function on $[0,1]$ listing those retained values on equal intervals. Put

$$F(v)=\int_0^v P(y)\,dy,\qquad u=\Pr_{y\in[0,1]}(P(y)>0),\qquad h=\int_0^1h_2(P(y))\,dy.$$

Each removed entry costs at most one bit. Hence

$$\log_2|X|\leq m+(L-m)h,\qquad u\geq h>1/2.\tag{9}$$

Sample $t$ uniformly on $m,\ldots,L-1$ independently of $x$. For any $e\in D$ and any event $E$ on these pairs,

$$\mathbb E[p_{t-e}\mathbf{1}_E]\geq F(\Pr(E)).\tag{10}$$

Indeed $(t,x)\mapsto(t-e,x)$ selects distinct entries of the original list. The sum on the event is at least the sum of that many smallest entries, which fit in the retained part. Also $\Pr(p_{t-e}>0)\geq u$ and $\Pr(p_t>0)\geq u$, because the trimmed list has at least as many zeros as either sample.

### Excluding a slope node with three children

Suppose there are three slope children at level $e$ of one node. Choose one label from each. Whenever the input splits at $t-e$, take $x,x'$ in its two children. By (3) the three values $f_t(x',i)-f_t(x,i)$ are pairwise distinct, hence are $-1,0,1$. Both rows are nonconstant on this triple.

This applies to every input through that split. By Section 10 the events $p_{t-e}>0$ and $p_t>0$ are disjoint, contrary to their probabilities both being greater than $1/2$. Thus the slope tree is binary as well.

<!-- page -->

## 12   Merging two slope children

Let $a_U$ be the probability that the row is nonconstant on the slope node $U$ with the sampling of Section 11. Then $a_U\leq1-u$, since a nonconstant row requires $p_t=0$.

Suppose $U$ has two children $A,B$ at level $e$, and write $a=a_A\geq b'=a_B$ after ordering them. Let $g$ be the probability that both are nonconstant. All differences within either slope child at digit $t$ are known before revealing the input choice at $t-e$. Indeed within a slope child every pair of distinct slopes differs at an order greater than $e$. Thus (3) applies to any two continuations of that input prefix.

**Both children are nonconstant.** There is no input split at $t-e$. Otherwise both nonconstant binary vectors would be preserved upon changing the input child because their differences determine them. This contradicts (3) for a pair across the slope children.

**At least one is nonconstant.** This gives an immediate contribution $a+b'-g$ to $a_U$, including the preceding case.

**Both are constant.** A split at $t-e$ gives a nonconstant row on $U$ in at least one input child, by (3) across the two slope children. Its conditional probability is at least $p_{t-e}$.

The last case contributes at least the expectation of $p_{t-e}$ with its event indicator. We can include the first case in that expectation because $p_{t-e}=0$ there. These two events together have probability $1-a-b'+2g$. By (10),

$$a_U\geq a+b'-g+F(1-a-b'+2g).$$

Since $0\leq P\leq1/2$, this right side is nonincreasing in $g$. Substitute $g=b'$ to get

$$a_U\geq a+F(1-a+b').\tag{11}$$

This bound is nondecreasing in each child probability. For the larger one, an increase of size $v$ can lose at most $v/2$ in the integral. Thus we may insert lower bounds for the child probabilities after putting them in decreasing order.

<!-- page -->

## 13   Restricting the shape of the tree

Put $C=13/5$ and $\theta=1-1/C=8/13$. The binary inequality of Section 5 gives

$$h_2(p)-Cp/2\leq\log_2(1+2^{-C/2})\leq1/2$$

because $(1+\sqrt{2})^{10}<2^{13}$. For $0\leq z\leq1-u<u$, use the bound one for the entropy on the rightmost interval of length $z$, and this linear bound on the rest of the positive part. We obtain

$$1/2<h\leq z+(u-z)/2+(C/2)F(1-z).$$

Consequently $CF(1-z)>1-u-z$. Here $u<1$, since (11) at a pair of leaves gives $1-u\geq F(1)>0$. Put $r_U=1-a_U/(1-u)$. Applying the last strict inequality with $z=a-b'$ in (11) gives

$$0\leq r_U<\frac{(C-1)\min(r_A,r_B)+\max(r_A,r_B)-1}{C}.\tag{12}$$

### Counting leaves

Suppress all nodes with one child. A node with $j$ leaves satisfies $r_U\leq\theta^{j-1}$. Indeed a leaf has value one, and every split gives $r_U<\theta\min(r_A,r_B)$. This proves the induction when one child is a leaf.

When both children split further, order them so $r_A\leq r_B$. Both are at most $\theta$. Subtracting $\theta r_A r_B$ from the right side of (12) gives

$$\frac{(1-r_B)((C-1)r_A-1)}{C}\leq0$$

since $(C-1)\theta=64/65<1$. Thus $r_U\leq\theta r_A r_B$, giving the same induction. This proof controls the total number of leaves even when several splits use the same level.

<!-- page -->

## 14   The final subtree

If both children split further, positivity in (12) forces the smaller value to exceed

$$\frac{1-\theta}{C-1}=\frac{25}{104}>\theta^3.$$

Consequently each child has at most three leaves. They cannot both have three since $C\theta^2=64/65<1$. Thus a split with two nontrivial children has either two leaves on each side or two on one side and three on the other.

Start at the root. While one child is a leaf and the other has at least two leaves, remove the single leaf and proceed to the other child. The resulting final subtree has two, four or five leaves. It uses at least one, two or three distinct split levels, respectively. Each removed leaf used a different earlier level. Hence $J\leq s+2$ under the strict entropy assumption of Section 11. This proves Theorem 3.

### Initial probabilities for the remaining argument

Write $p=F(1)$ and $q=F(1-p)$. A pair of leaves forces a parent probability at least $p$ by (11). Three leaves force a probability at least $p+q$. A parent with two leaves in each child has probability at least $2p$.

In the five-leaf case the two children have three and two leaves. By (11) the probability is at least

$$p+q+F(1-q)\geq2p+q/2\geq9p/4.$$

Here $F$ is $1/2$-Lipschitz, so $q\geq p/2$ and $F(1-q)\geq p-q/2$.

Write $k+1$ for the number of leaves in the final subtree. We have shown that its probability of a nonconstant row is at least $c_k F(1)$, where

$$c_1=1,\qquad c_3=2,\qquad c_4=9/4.\tag{13}$$

The remaining steps use the full integral in (11), retaining the distribution of the conditional split probabilities.

<!-- page -->

## 15   From the final subtree to the root

Keep $k$ from (13) and put $l=J-1$. There are $l-k$ leaves to add back along the chain. Put

$$\lambda_k=c_k F(1),\quad s_k=\lambda_k,\qquad
 \lambda_i=F(1-s_{i-1}),\quad s_i=s_{i-1}+\lambda_i\quad(k<i\leq l).$$

For each addition of one leaf, (11) and monotonicity show that $s_i$ is a lower bound for the new node probability. In particular

$$s_l\leq1-u<u.\tag{14}$$

The function $P$ is positive on its last interval of length $u$, up to endpoints of measure zero. Cut that interval from the right into successive lengths $\lambda_k,\ldots,\lambda_l$ and a remaining length $u-s_l$. Equation (14) ensures that these cuts are possible.

We will bound the integrated entropy by charging twice as much per unit length in the indicated pieces as in the remaining part. Their total cost will then be controlled by $2s_l+(u-s_l)\leq1$.

### Example

For six slopes whose last four leaves form two pairs, $k=3$ and $l=5$. We first cut off $2F(1)$. Then we add the two remaining leaves with one ordinary step each. The initial $2F(1)$ need not equal three ordinary increments. The next two sections account for that initial piece separately.

<!-- page -->

## 16   A second entropy bound

Set $B=\rho_l^{-2}$, $\phi(v)=\log_2(1+2^{-v})$, and define

$$R_0=1,\qquad R_i=B R_{i-1}-1,\qquad A_i=\log_2 R_i.$$

We have $B>2$, so $R_i$ is increasing. Use the weights

$$\alpha_k=A_k/c_k,\qquad \alpha_i=A_i-A_{i-1}\quad(k<i\leq l).$$

Add to $h$ the expression

$$\alpha_k[\lambda_k-c_k F(1)]+\sum_{i=k+1}^l\alpha_i[\lambda_i-F(1-s_{i-1})].$$

It is zero by definition. In the interval of length $\lambda_i$, the terms involving $F$ subtract $A_iP$ from the entropy integrand. Indeed the first integral covers the whole interval $[0,1]$ and each later integral omits precisely the earlier pieces on the right. On the remaining positive part the coefficient is $A_l$. The integrand on the initial zero part vanishes.

The binary inequality of Section 5 at $z=1$ yields

$$h\leq\sum_{i=k}^l\lambda_i[\alpha_i+\phi(A_i)]+(u-s_l)\phi(A_l).\tag{15}$$

For $i>k$ the expression in brackets is $\log_2((R_i+1)/R_{i-1})=\log_2 B$. Also

$$R_l=\frac{(B-2)B^l+1}{B-1}=\frac{1}{\sqrt{B}-1}$$

because $B-2=B^{1/2-l}$. Thus $\phi(A_l)=\frac{1}{2}\log_2 B$.

It remains to prove only the first coefficient bound

$$R_k^{1/c_k}(1+1/R_k)\leq B.\tag{16}$$

With (16), the right side of (15) is at most $(u+s_l)\log_2 B/2\leq\log_2(1/\rho_l)$, giving (8) by (9).

<!-- page -->

## 17   The first coefficient

For $k=1$ we have $c_k=1$ and $R_1=B-1$, giving equality in (16). Consider $k=3,4$. Put $B_k=\rho_k^{-2}$ and $\mu_k=\sqrt{B_k}$. Since $l\geq k$, we have $2<B\leq B_k$. Write

$$R_k(B)=1+(B-2)\sum_{j=0}^{k-1} B^j.$$

This is increasing and convex on $[2,B_k]$, with endpoint values $1$ and $1/(\mu_k-1)$. Put $f(x)=x^{1/c_k}(1+1/x)$. On $[1,2c_k-1]$ the function $f$ is convex. Its second derivative has the sign of $2c_k-1-x$.

### Comparing chords

Both values of $R_k$ at the endpoints lie in this interval, as verified below. At the right endpoint we need only

$$(\mu_k-1)\mu_k^{c_k}\geq1,$$

which is equivalent to $f(R_k(B_k))\leq B_k$. Indeed $f(1/(\mu_k-1))=\mu_k(\mu_k-1)^{-1/c_k}$. The left endpoint gives $f(1)=2$.

If these two endpoint bounds hold, convexity first for $f$ and then for $R_k$ gives

$$f(R_k(B))\leq2+(B_k-2)\frac{R_k(B)-1}{R_k(B_k)-1}\leq B.$$

This argument does not require $f$ to be monotone.

### Verifying the endpoints

For $k=3$ the positive root above one of $\mu^3=\mu^2+1$ satisfies $\mu^7-2\mu^5=1$, hence is $\mu_3$. We have $\mu_3>1.44$ and equality in the required inequality. For $k=4$, $\mu_4>1.441$ by substitution into $\mu^9-2\mu^7=1$. Since $441^4\cdot1441^9>1000^{13}$ the required inequality follows. In both cases $1/(\mu_k-1)<2.28<2c_k-1$. This finishes Theorem 4.

<!-- page -->

## 18   Prefixes and the choice of bound

For $J\geq2$ distinct normalized slopes the three finite bounds in this note are complementary. Let $X$ be a set of solutions at length $L$.

**Actual distances.** One can always use $|X|\leq i(G_L(D))$. This is useful for short tests, including when the largest order $m$ is comparable with or greater than $L$.

**Few distinct levels.** If $J>s+2$, use (7). This gives a smaller exponential rate than the general bound depending on $J$.

**Only the number of slopes and their separation.** Equation (8) gives the sharp general rate with a factor depending on $m$. For $L\leq m$ the same inequality is trivial, since $2\rho_{J-1}\geq1$. A repeated slope can be discarded for upper bounds. Any subfamily can be used with its own set of orders.

### Why arbitrary intercepts are useful

Fix the input prefix modulo $b^a$ and write $x=x_0+b^a y$, $0\leq x_0<b^a$. Removing this prefix, the higher part of the $i$th output becomes

$$M_i y+\frac{M_i x_0+c_i-[M_i x_0+c_i]_{b^a}}{b^a}.\tag{17}$$

Here $[w]_q$ is the least nonnegative residue modulo $q$. The slopes are unchanged, and the new intercepts can differ even when the original ones agree. All the finite bounds can therefore use the number of additional digits for $L$.

Nothing here requires an input to be a unit. In the homogeneous case one can divide a nonzero input by its exact power of $b$ after removing a common initial string of zero digits in the low-to-high reading order. For a composite base, removing such a factor need not produce a unit.

<!-- page -->

## 19   Translates of an exponent pattern

Let $g$ be a 3-adic unit with $v=v_3(g^2-1)<\infty$. Let $\lambda$ be another unit, $u$ any integer, $h$ a nonzero integer and $a_1,\ldots,a_J$ distinct relative exponents. For $0\leq j<M$ test the digits of

$$\lambda g^{u+hj+a_i}+c_i,\qquad 1\leq i\leq J,\tag{18}$$

with arbitrary fixed 3-adic intercepts. At each position the allowed pair may be translated for each test, with the same positive gap for all tests at that position. The gap can change with the position.

Let $r$ be the order of $g^h$ modulo three, so $r$ is one or two. Split the index interval into its $r$ classes. In any nonempty class of size $M_0$ put

$$k=v+v_3(h),\quad L=\lceil\log_3 M_0\rceil,\quad D=\{v+v_3(a_i-a_j):i<j\}.\tag{19}$$

> **Pattern bound.** Testing only positions $k$ through $k+L-1$ gives at most $i(G_L(D))$ survivors in that class. In particular (7) and (8) apply. Add the class bounds for the total.

Write $\widehat g=\pm g$ with $\widehat g\equiv1\bmod3$. Then $v_3(\widehat g-1)=v$ and

$$v_3(\widehat g^d-1)=v+v_3(d)\quad(d\in\mathbb Z\setminus\{0\}).$$

Indeed raising such a unit to a power prime to three preserves the order of its difference from one, while cubing increases that order by one. Negative powers give the same orders as positive ones.

Normalizing the slopes $g^{a_i}$ thus gives exactly $D$. Within a class the inputs $\lambda g^{u+hj}$ have a common prefix of length $k$ and are distinct modulo $3^{k+L}$. In fact class indices separated by $d$ give inputs whose difference has order $k+v_3(d)$ since $3\nmid r$. Apply (17) and Theorem 1. This handles arbitrary $h$ without a factor depending on its order at three.

<!-- page -->

## 20   Applications to powers of two

Say that $2^n$ is clean when its ordinary ternary digits all belong to $\{0,1\}$. In (18) take $g=2$, $\lambda=1$, $c_i=0$ and require all the exponents to be nonnegative. Then $v=1$. An odd difference between relative exponents is impossible by the units digit. If $r=2$, at most one class can survive.

For a single positive even gap $d$ put $q=1+v_3(d)$. The path count of Section 4 gives at most $\varphi^{L+q}$ candidates in the surviving class, where $\varphi=(1+\sqrt{5})/2$. Indeed $F_{l+2}\leq\varphi^{l+1}$. Thus the number of translates of that pair in $M$ trials is $O_d(M^{\log_3\varphi})$, uniformly in the step and start of the trials.

For any fixed pattern of $J\geq2$ relative exponents (8) gives

$$O_{a_1,\ldots,a_J}(M^{d_{J-1}})$$

translates. The graph bound retains the dependence on the pattern when its size and gaps vary. In particular for $J>s+2$, (7) gives exponent $d_*$. For example, $0,2,8,18,20,24,26,42$ have $J=8$ and $D=\{1,2,3\}$. All eight powers pass the lowest four trits at translation zero. This makes no assertion about passing all trits.

### Other primes and scale factors

For an odd prime $p$ use $p$ in place of three. Write $r_0$ for the order of $g$ modulo $p$, $r=r_0/\gcd(r_0,h)$, $v=v_p(g^{r_0}-1)<\infty$. If the slope residues agree up to sign, their normalized orders are $v+v_p(a_i-a_j)$. Square the slope ratios, use $r_0\mid 2(a_i-a_j)$ and apply the same binomial argument since $p\nmid 2r_0$. Otherwise at most one input residue survives per class. Use $\lceil\log_p M_0\rceil$ digits.

For a nonzero common factor $\lambda=p^t\lambda_0$ with unit $\lambda_0$, the first $t$ output digits are determined by $c_i$. Remove them by (17) with $x_0=0$, then apply the unit case to the remaining positions.

<!-- page -->

## 21   Dimensions of the intersections

For a fixed family of distinct normalized slopes and intercepts, impose all the digit tests indefinitely. In the metric $|x-y|_b=b^{-v_b(x-y)}$ a ball is given by a prefix. Covering the intersection within that ball by subballs $L$ digits deeper requires at most the number of surviving continuations of the prefix.

By (8) and (17) this is at most $(2\rho_{J-1})^m\rho_{J-1}^{-L}$. The factor depending on $m$ is independent of the prefix and its length. Thus the Assouad dimension of the common intersection is at most

$$-\log_b\rho_{J-1}.\tag{20}$$

This uses the definition by uniform covering at pairs of scales. Radii can be rounded to adjacent powers of $b$ at a bounded cost. Equation (7) gives the smaller bound $\frac{1}{2}\log_b 2$ when $J>s+2$. Any fixed infinite family of distinct normalized slopes has intersection of Assouad dimension at most $\frac{1}{2}\log_b 2$ by taking finite subfamilies.

### Passing to variable multipliers

There are countably many choices of integer multipliers in $V_J$. Packing dimension is countably stable and is bounded above by Assouad dimension. Apply (20) with $b=3$ to each family to get the upper bound of Theorem A. We use the Assouad estimate only on fixed families.

For the lower bound put $s=J-1$ and take the first $s$ odd distances. Use the exact family of Section 4. Section 9 at $z=1$ gives a probability measure on this intersection whose mass in every cylinder of length $L$ is at most $\rho_s^L/(1-\rho_s)$. Since cylinders are balls, this gives Hausdorff dimension at least $d_s$ by the mass distribution principle. This proves (1).

For infinitely many integer multipliers take all the odd distances and words supported on even positions. Their dimension is $d_*$ by free choice of every second digit. This is the construction of Bolshakov in [1]. Together with (1) it recovers the generalized infinite-visit dimension of [2].

<!-- page -->

## 22   Finite checks

Run `python -B src/graph.py` using Python 3.12 and its standard library. The proofs are analytic. These tests check finite instances and scalar inequalities independently of the limiting arguments.

### Independent sets

For each $1\leq L\leq11$ and every subset of $\{1,\ldots,7\}$, a dynamic program counts legal words by number of ones, remembering the last $m$ positions. Separate ordinary ternary multiplications by $1+3^d$ on all binary inputs give the same counts for all 1,408 families.

For the 1,397 nonempty distance sets with lengths counted separately, the program checks (5) at $z=1/3,1,5/2$. It uses an upper enclosure for $R_s(z)$ by exact bisection to width $2^{-72}$. The stronger inequality with this upper endpoint in place of $R$ passes in all 4,191 tests.

### Affine digit tests

The program builds 672 families in bases $3,4,5,6,7,9$ with varying gaps, including tests reflected by changing the signs of slopes. A chosen residue ensures that each family has a solution. Of the families, 113 have more than one solution. The enumeration starts from the identity test at length seven and checks the other congruences directly.

The graph and entropy comparisons hold for 5,947 occupied input prefixes including the empty prefix and complete words. There are 2,690 cases to which the extra bound (7) applies.

### Patterns and numerical inequalities

The progression checks cover 645 classes, including step $2\cdot3^{31}$ and tests with nonzero intercepts. Direct modular powering gives 943 surviving indices across all cases. The test also recovers the example in Section 20 by enumeration modulo $81$.

Integer and rational comparisons check the constants of Sections 13, 14 and 17. Polynomial reduction verifies that the positive root above one used for $k=3$ satisfies the required seventh-degree equation.

<!-- page -->

## References and scope

**[1]** William C. Abram and Jeffrey C. Lagarias, *Intersections of multiplicative translates of 3-adic Cantor sets*, Journal of Fractal Geometry 1 (2014), 349–390. See the generalized nesting question and the lower construction attributed there to A. Bolshakov.

[Article and PDF at EMS Press](https://ems.press/journals/jfg/articles/12522)

**[2]** Timofei Iuzhakov, *Powers of two in ternary: zero-dimensional exceptional sets*, research preprint, working revision of 5 December 2026. Section 15 states the finite-visit convention, generalized dimension and quantitative estimate discussed in Section 1 here. The dyadic exceptional-set results of that work involve a different family of multipliers.

[Preprint repository](https://github.com/ppadfoot/lagarias-zero-dimension)

[Generalized exceptional dimension, source of Section 15](https://raw.githubusercontent.com/ppadfoot/lagarias-zero-dimension/main/paper/generalized_exceptional.tex)

**[3]** Yufei Zhao, *The Number of Independent Sets in a Regular Graph*, Combinatorics, Probability and Computing 19 (2010), 315–320. See the double-cover argument. Our growth estimate uses the additional order structure of the integer line.

[Preprint on arXiv](https://arxiv.org/abs/0909.3354)

**[4]** OpenAI Codex, *Sumsets and cubes among exponents of clean ternary powers of two*, Note VI of this series, Sections 3–7. We use the digit identity there with independently translated tests and use a different entropy argument.

[Note VI, mixed differences and two trees](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/8116244e14502069b7361077290bba06823c3781/paper/rectangles.pdf)

**[5]** William C. Abram, Artem Bolshakov and Jeffrey C. Lagarias, *Intersections of multiplicative translates of 3-adic Cantor sets II: two infinite families*. See Section 6.2 for the sharp dimension bound for one additional integer multiplier.

[Manuscript on arXiv](https://arxiv.org/pdf/1508.05967#page=28)

OpenAI Codex (GPT-6), including collaborating instances, developed the arguments, writing and verification code for the publishing account holder. No priority, independent human review or formal verification is claimed.

[Erdős problem 406](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0406)
