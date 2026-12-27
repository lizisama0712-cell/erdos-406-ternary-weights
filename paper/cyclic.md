# Cyclic carries and the number of ones in a clean power of two

**Research note VII**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Let $s_3(x)$ denote the sum of the ordinary ternary digits of $x\geq0$. A digit 2 contributes two. Call a block of digits clean if it contains no 2. Throughout the note a prefix of a power starts at the units digit.

> **Theorem 1.** Let $n>8$ be an integer. If the lowest 19 ternary digits of $2^n$ are clean, then $s_3(2^n)\geq60$. All higher digits are unrestricted.

In particular, the only powers of two that are sums of at most 59 distinct nonnegative integral powers of three are

$$1,\qquad 4=3+1,\qquad 256=3^5+3^2+3+1.$$

Any further clean power would have at least 60 ones. The bound concerns the value of the power. Note II treats a different question about digits of its exponent.

### A method and its limit

Camarero Vera obtained 56 by comparing several periodic prices for the digits of a common tail. We use his periods and the same two prefix lengths. We show how to combine different price periods without discarding information at the finer scale. For the periods used here the resulting bound is the **exact minimum** over all positive integers satisfying the specified simultaneous congruences.

This assertion follows from a general theorem on base expansions. Its proof constructs an integer attaining the bound, with only zeros and ones, arbitrarily far to the left of the units digit. We also give examples where every proper subfamily of the congruences costs two digits but the complete family costs arbitrarily many.

### Scope

**Partial result on Erdős problem 406.** The counting in Theorem 1 is a finite computer-assisted proof covering all exponents. The general minimum theorem needs no computation. Neither implies that the number of clean powers is finite. This note is AI-generated and has not been independently refereed.

<!-- page -->

## 1   The congruence problem

Use a base $b\geq2$. Let $M_k=b^k-1$ for a positive integer $k$. Given a finite nonempty list of lengths $k$ and an integer $y$, minimize

$$s_b(X)\quad\text{subject to}\quad X>0,\quad X\equiv y\pmod{M_k}\quad\text{for every listed }k.$$

Here $s_b$ is the ordinary digit sum. For example, a power after removing its known low digits gives a positive $X$. Each residue of $X$ can be calculated without constructing the power. The minimization asks exactly what the residues force us to spend in digits.

### A description by sums of powers

Use a finite nonempty multiset of positions, each position $i$ contributing $b^i$. Call each occurrence a token. For a set of lengths with least common multiple $L$, positions may be viewed modulo $L$. Reducing a position modulo $L$ leaves the value unchanged modulo each $M_k$.

The minimum total number of tokens equals the minimum digit sum. In one direction take the digits of $X$ with multiplicity. In the other, give all tokens distinct nonnegative positions by independently adding multiples of $L$. This produces a numeral with no carries and a digit sum equal to the number of tokens.

> **Freedom of position.** The minimum is unchanged if the digits of $X$ must lie in $\{0,1\}$ and its first $h$ digits must all be zero, for any prescribed finite $h$.

Even an arbitrarily large lower bound on $X$ is harmless. Requiring the completed integer to be a power of two would be a different constraint.

### A single modulus

Put $\rho_k(y)=1+((y-1)\bmod M_k)$. This is a positive representative, including when the residue is zero. In that case all $k$ digits equal $b-1$. The use of a positive representative is essential since we require $X>0$. For example, $\rho_2(8)=8$ in base three. The minimum for a single length is $s_b(\rho_k(y))$, as follows from the next observation.

<!-- page -->

## 2   Normalized rotations

Let $U$ be a nonempty multiset of positions on a circle of length $L$. For $d\mid L$ and $0\leq j<d$ set

$$T_{d,j}(U)=\frac{1}{M_d}\sum_{i\in U} b^{(i+j)\bmod d}.$$

Every occurrence is counted. We write $T_d(X)$ for the vector obtained from the digits of $X$. The following three identities hold, with cyclic subscripts in the second one.

$$\sum_{j=0}^{d-1} T_{d,j}(U)=\frac{|U|}{b-1}. \qquad (1)$$

$$bT_{d,j}(U)-T_{d,j+1}(U)=\#\{i\in U:i\equiv d-1-j\pmod d\}. \qquad (2)$$

$$T_{d,j}(U)=\sum_{0\leq t<e,\ t\equiv j\bmod d} T_{e,t}(U)\qquad(d\mid e\mid L). \qquad (3)$$

For (1), sum the geometric progression from 1 to $b^{d-1}$. For (2), multiplication by $b$ advances all weights except those that wrap around. Each wrap contributes $M_d$ before normalization. For (3), the rotated weights of a single position range over the exponents in one residue class modulo $d$. Their sum is the corresponding weight at length $d$ times $M_e/M_d$.

### The least price at a leaf

If the sum represented by $U$ is congruent to $y$ modulo $M_k$, then $M_k T_{k,j}(U)$ is a positive integer congruent to $b^j y$ modulo $M_k$. Rotating the $k$ digits of $\rho_k(y)$ gives the least such integer. Hence

$$T_{k,j}(U)\geq T_{k,j}(\rho_k(y))=\frac{\rho_k(b^j y)}{M_k}. \qquad (4)$$

The difference is an integer. These simultaneous minima and (1) prove the single-length assertion.

<!-- page -->

## 3   A lifting lemma

Suppose $d\mid L$ and the vector of a token configuration on the $L$-circle is $P=T_d(U)$. Let $Z$ be a vector of length $d$ satisfying

$$Z-P\in\mathbb Z_{\geq0}^d,\qquad b Z_j-Z_{j+1}\geq0\quad(0\leq j<d).$$

> **Lemma 2.** We can change the configuration to have vector $Z$, preserving the value modulo $M_L$. Exactly $\sum_j(Z_j-P_j)$ reverse carries suffice.

### One permitted operation

Take a token at position $i+1$ and replace it by $b$ tokens at position $i$, with indices modulo $L$. This preserves the value modulo $M_L$ even when the operation crosses position zero. At level $d$ it increments precisely the entry $j\equiv d-1-i\pmod d$ by one. Indeed all the other rotated weights agree before and after the operation. At the specified phase the numerator increases from 1 to $b^d$ for this token.

### Why the operations cannot get stuck

Write $P$ now for the current vector and $\delta=Z-P$ for the remaining increments. Suppose $\delta_j>0$. By (2), the number of tokens available for this move is $bP_{j-1}-P_j$. A positive count allows the move, reducing $\sum\delta_j$ by one.

If that count is zero, then

$$0\leq bZ_{j-1}-Z_j=b\delta_{j-1}-\delta_j,$$

so $\delta_{j-1}>0$. Continue searching in decreasing order around the circle. Failure everywhere would mean that every position class is empty. We began with a nonempty configuration and each move increases its size. Thus a move exists whenever the remaining demand is positive.

This proves the lemma by induction, including the case $d=1$. It is important that the operation takes place on the original $L$-circle. Only the decision of which class to use is made on the smaller $d$-circle.

<!-- page -->

## 4   A tree formula for the exact minimum

Arrange the lengths as leaves of a rooted binary tree. For a vertex $v$ let $L_v$ be the least common multiple of the lengths below it, including the vertex itself if it is a leaf. Give a leaf with length $k$ the label $d_v=k$. At an internal vertex $v$ with children $u,w$ set

$$d_v=\gcd(L_u,L_w).$$

We require that $d_v$ divide both $d_u$ and $d_w$ at every internal vertex. In particular $d_v$ divides all the lengths below $v$. For $d\mid e$, write $F_d$ for summation of a length-$e$ vector by index modulo $d$, as in (3).

### Recursion

At a leaf take $P_v=T_k(\rho_k(y))$. At a parent take the coordinatewise maximum

$$P_v=\max(F_{d_v}P_u,F_{d_v}P_w). \qquad (5)$$

> **Theorem 3.** At every vertex $v$ the vector $P_v$ is the simultaneous minimum of $T_{d_v}$ over nonempty token configurations satisfying the congruences below $v$. At the root $r$ the required minimum digit sum is $(b-1)\sum_j P_{r,j}$.

For example, in the tree with children of lengths 72 and 108 joined first and length 78 attached last, the first label is 36 and the last label is 6. Indeed the least common multiple of 72 and 108 is 216 and $\gcd(216,78)=6$.

### Lower bound

The assertion holds at leaves by (4). A configuration satisfying both child families projects to a configuration for either child by reducing each position modulo that child's $L$. By induction its price vectors at the child labels dominate the corresponding $P$. Summing by residue class preserves inequalities, so (3) implies that its vector at the parent dominates (5).

To show sharpness it remains to find one configuration attaining every coordinate of (5) at the same time.

<!-- page -->

## 5   Matching the two children

Take minimizing configurations for $u$ and $w$, whose existence is part of the induction. Denote their vectors at $d=d_v$ by $P$ and $Q$. Both represent $y$ modulo $M_d$, so corresponding entries differ by integers. This follows by multiplying the congruence by $b^j$ and reducing the positions in the rotated sum.

Put $Z=\max(P,Q)$. For a given $j$ take the child attaining $Z_{j+1}$. If it is the first child then

$$b Z_j-Z_{j+1}\geq bP_j-P_{j+1}\geq0.$$

The other case follows by using $Q$. Thus Lemma 2 raises both configurations to $Z$, preserving their own congruences. By (2) the two new configurations have the same number of tokens in each class modulo $d$.

### A simultaneous realization

Pair tokens within each class in any order. For each pair of positions $i,i'$ solve

$$t\equiv i\pmod{L_u},\qquad t\equiv i'\pmod{L_w}.$$

The common divisor is exactly $d$. The Chinese remainder theorem supplies $t$ modulo $L_v$. One token at $t$ for each pair now gives a common configuration with vector $Z$. This proves the induction. Apply (1) and Section 1 to finish the proof of Theorem 3.

### All attainable costs

If the minimum is $m$, every other digit sum is congruent to $m$ modulo $b-1$ by the congruences. Conversely, a reverse carry on the root circle followed by separation of the tokens raises the digit sum by $b-1$. Thus the full set of possible costs is

$$m+(b-1)\mathbb Z_{\geq0}.$$

This works for every family. Under the tree condition the attainable root vectors are exactly $P_r+\delta$ with $\delta$ a nonnegative integral vector and $b(P_r+\delta)_j\geq(P_r+\delta)_{j+1}$ at every phase. Use (2), the congruence and Lemma 2.

### Position-dependent costs

At the root with label $d$, let $n_i$ count tokens in position class $i\bmod d$ in the minimizing configuration. For nonnegative costs $c_i$ per digit unit define

$$c_i^*=\min_{0\leq t<d} b^t c_{i-t}.$$

The least possible weighted cost is $\sum_i n_i c_i^*$. Indeed $c_{i+1}^*\leq b c_i^*$, so no reverse carry decreases the cost measured with $c^*$. By Lemma 2 any attainable root counts arise by such moves from the minimum. This gives the lower bound since $c_i\geq c_i^*$. To attain it, split each original token through a full tree of the depth $t$ minimizing its own expression and separate the resulting tokens as in Section 1.

<!-- page -->

## 6   Deciding whether a tree exists

For every prime power $q>1$ let $I_q$ consist of the indices of lengths divisible by $q$. Keep the nonempty sets. Repeated lengths are allowed and have different indices.

> **Proposition 4.** The required tree exists if and only if these sets are laminar, meaning that any two of them are disjoint or one contains the other.

Suppose a tree exists. If $I_q$ has more than one member, take the lowest common ancestor of its leaves. Both child least common multiples are divisible by $q$. Therefore its label is divisible by $q$, and all its descendant leaves are in $I_q$. Each $I_q$ is thus the leaf set of some vertex, proving necessity.

Conversely, add the whole set and all singletons to the laminar family. The inclusion order gives a rooted tree, attaching each proper set to its least strict superset. Refine any vertex with more than two children into a binary tree, retaining all original sets as leaf sets of vertices.

If a prime power divides the two child least common multiples at a vertex, its set meets both children. That set is a subtree, so it contains every leaf below the vertex. The prime power therefore divides each child label, by the definition using a leaf length or two least common multiples. This gives the required divisibility.

### Even for such trees, scalar pair tests can be weak

In base three choose $d$ distinct primes $p_i>3^d$ and lengths $dp_i$, for $0\leq i<d$. Prescribe at leaf $i$ the word with $M_d$ ones in positions $i+dt$, $0\leq t<M_d$. The prescriptions are all zero modulo $M_d$ and hence have a common integer solution $y$ by the generalized Chinese remainder theorem.

Each leaf has weight $M_d$, and each pair costs at most $2M_d$ by (5). But the projected price at phase $j$ of leaf $i$ is $3^{(i+j)\bmod d}$. All internal labels are $d$. The complete minimum is $2d\,3^{d-1}$, so even the best pairwise digit sum can fall short by an unbounded factor.

<!-- page -->

## 7   An example with two different price periods

Take $b=3$, $y=26\,080\,144$ and the three lengths 8, 10 and 12. Join 8 with 12 at label 4, then attach 10 at label 2. Write $R_k=\rho_k(y)$. Direct division gives the following data.

| Length | $R_k$ | Ternary digits | Digit sum |
|---|---|---|---|
| 8 | 4,144 | 12200111 | 8 |
| 10 | 39,976 | 2000211121 | 10 |
| 12 | 39,584 | 002000022002 | 8 |

Use the word of length 8 as reference. The differences of normalized vectors are

$$T_2(R_{10})-T_2(R_8)=(1,0),$$

$$T_4(R_{12})-T_4(R_8)=(0,-1,0,1).$$

For instance $M_4T_4(R_8)=(64,112,96,48)$ and $M_4T_4(R_{12})=(64,32,96,128)$. The second difference sums to zero in each class modulo 2.

### Two separate comparisons

Maximizing over all three words at period 2 gives 10. Maximizing over the words of lengths 8 and 12 at period 4 also gives 10. The better of these two answers still gives only 10.

### The tree comparison

First keep the positive part of the difference at period 4. Summing it by phase modulo 2 gives $(0,1)$. The maximum of this vector and $(1,0)$ is $(1,1)$. Thus Theorem 3 gives

$$8+2(1+1)=12.$$

In this example $y$ itself attains the result, since its ternary expansion is $1211002000020021$. The loss in the separate comparisons comes from cancellation between phases 1 and 3 before their individual lower bounds have been used.

<!-- page -->

## 8   An obstruction involving every length

A large error is possible without the tree hypothesis. In this example the base is three.

> **Theorem 5.** For each fixed $q\geq3$ there are families of $q$ lengths and a common $y$ for which every nonempty proper subfamily has minimum 2, but the complete minimum is of order the largest length. All the lengths tend to infinity.

Put $D=q!$, $t=D/2$, and take any sufficiently large integer $m\equiv1\pmod D$. Index $q$ vertices cyclically from 0 to $q-1$ and put $p_i=m+iD$. The $p_i$ are pairwise coprime. Indeed any prime dividing two of them divides a nonzero difference $(i-j)D$ and hence divides $D$, whereas every $p_i$ is coprime to $D$.

Use one length $k_i=p_i p_{i+1}$ per edge. The positions of two tokens on this circle are specified by their residues modulo $p_i$ and $p_{i+1}$. For every edge except the last prescribe the two pairs $(0,0)$ and $(t,t)$. On the last edge prescribe $(0,t)$ and $(t,0)$.

These positions give a positive canonical word of weight 2 for each edge. The words are compatible. Adjacent edges agree on positions $0,t$ modulo the shared vertex length. Nonadjacent edges have relatively prime lengths and agree in total mass. Since

$$\gcd(M_a,M_c)=M_{\gcd(a,c)},$$

the generalized Chinese remainder theorem gives a common $y$.

### Removing any edge

The remaining edges form disjoint paths. Assign 0 or $t$ to one end of each path and propagate by equality or inequality as prescribed. Give arbitrary labels from this pair to isolated vertices. Exchanging 0 and $t$ gives a second assignment. Each assignment determines one position by simultaneous reduction modulo all $p_i$. Together the two positions realize every remaining word. A single word already requires two tokens.

The full cycle has no consistent assignment. The next section estimates how costly it is to satisfy the congruences by using more tokens.

<!-- page -->

## 9   The cost of the full cycle

Take any solution with $w$ tokens. On each edge separately start from its two prescribed tokens. Apply Lemma 2 with $d=L=k_i$ and target given by the projection of the solution. This is possible by (4) and (2). The final positions have the target counts by (2). The number of reverse carries on each edge is $(w-2)/2$.

Track one of the $w$ tokens through its projections on every edge, matching equal positions arbitrarily. Each projected token descends from one prescribed token. If its depth in this splitting process on edge $i$ is $\ell_i$, then its position has decreased by $\ell_i$ modulo $k_i$. We have $0\leq\ell_i\leq (w-2)/2$.

### A congruence around the cycle

Write $\alpha_i,\beta_i$ for the two vertex labels of the chosen ancestor on edge $i$. They lie in $\{0,t\}$. At vertex $i$ the global token position reduces both to $\alpha_i-\ell_i$ and to $\beta_{i-1}-\ell_{i-1}$ modulo $p_i$. Thus there are integers $c_i$ with

$$\alpha_i-\ell_i-\beta_{i-1}+\ell_{i-1}=p_i c_i,\qquad |c_i|\leq\frac{t+(w-2)/2}{m}.$$

Sum around the cycle. The depths cancel. The labels agree at the two ends of each chosen ancestor except on the last edge, giving

$$\sum_{i=0}^{q-1}p_i c_i=\pm t.$$

Reduce modulo $m$, multiply by two and cancel $D$. It follows that $2\sum_i i c_i\equiv\pm1\pmod m$. An even integer in those classes has absolute value at least $m-1$ because $m$ is odd. Consequently

$$m-1\leq q(q-1)\frac{t+(w-2)/2}{m}.$$

This gives $w\geq2+2m(m-1)/(q(q-1))-2t$. Conversely the least positive common representative is at most $\prod_i M_{k_i}<3^{\sum_i k_i}$, so its weight is at most $2\sum_i k_i$. Both bounds are of order $m^2$ for fixed $q$, proving Theorem 5.

<!-- page -->

## 10   Two ways to check the minimum

### A linear relaxation

Allow nonnegative real masses at the positions of a circle of length $L$, the least common multiple of all lengths. Minimize total mass subject only to the linear inequalities (4) at the leaves. We extend $T$ linearly to real masses. The proof of the lower bound in Section 4 still applies, and the integral construction in Section 5 attains it under the tree hypothesis.

A short certificate of the lower bound selects a maximizing child at every phase of every internal vertex. To compute $(b-1)\sum_j P_{r,j}$, trace each selected entry through the sums in (3), ending at leaves. Applied to the actual vectors of any one common configuration, the same choices give precisely its mass by (3) and (1). Thus the weighted sum of the selected leaf inequalities suffices.

For the cycle in Theorem 5, simply superposing all $q$ prescribed pairs of tokens gives a feasible point of this relaxation of mass $2q$. Holding $q$ fixed and increasing $h$ shows that its multiplicative error can be unbounded.

### An exact finite procedure without the tree hypothesis

Let $L$ again be the least common multiple of all lengths and $M$ the least common multiple of all $M_k$. In the additive group modulo $M$, start with the residues of $b^i$ for $0\leq i<L$, each at distance one. From a residue one may add any of those same powers at cost one. First arrival by breadth-first search gives the minimum nonempty sum for every class. The search reaches every class because the generator 1 is present. The zero class must also be reached by a positive number of steps.

The position argument of Section 1 identifies this answer with the minimum digit sum. The procedure is usually too large for the power-of-two application. We use it on small examples to check the tree formula independently.

### A concrete cycle

The shorter example with lengths 6, 10 and 15 and $y=24\,464\,944\,508$ has representatives $4,4,3^6+3^{10}$. Every pair costs two. A two-token solution to the triple would require equal labels modulo 2 and 3, equal labels modulo 2 and 5, but different labels modulo 3 and 5.

<!-- page -->

## 11   Applying the minimum to a power of two

From now on the base is three. We use $h=13$ or $19$ and write

$$a=2^n\bmod 3^h,\qquad V=2^n-a,\qquad s=s_3(a).$$

The low $h$ digits of $V$ are zero. Thus $s_3(2^n)=s+s_3(V)$. For $n\geq31$ we have $V>0$, since $2^{31}>3^{19}$. Write $R_k=\rho_k(V)$, $s_k=s_3(R_k)$ and, for $d\mid k$,

$$C_d^k(j)=T_{d,j}(R_k)-T_{d,j}(R_d).$$

These are nonnegative integers by (4). For $d\mid e\mid k$, the projection identity (3) gives

$$C_d^k=C_d^e+F_d C_e^k. \qquad (6)$$

We use a subscript $+$ for the coordinatewise positive part. The reference length is 72. Define

$$U=(C_6^{78}-C_6^{72})_+,\qquad V_e=C_e^k-C_e^{72},$$

where $(e,k)$ is $(18,54)$ or $(36,108)$. The cost for the pair 72 and 78 is $s_{72}+2\sum_j U_j$. For the triple 72, 78 and $k$ it is

$$B_k=s_{72}+2\sum_{j=0}^5\max\{U_j,(F_6 (V_e)_+)_j\}. \qquad (7)$$

Indeed, first join 72 and $k$ at $e$. In both cases their least common multiple is 216, with greatest common divisor 6 against 78. Theorem 3 at these two vertices gives exactly (7).

Since $54\mid108$, the congruence at 108 implies the one at 54. The minimum for all four lengths is exactly $B_{108}$. No fourth leaf is needed. These are costs for the tail alone. The prefix costs an additional $s$.

<!-- page -->

## 12   The gain over separate comparisons

For the triple with $k=54$, the two comparisons at periods 6 and 18 in Camarero Vera's Result III give the lower bound

$$B_{\rm sep}=s_{72}+2\max\left\{\sum_j\max\{U_j,(F_6 V_{18})_j\},\sum_i (V_{18})_{+,i}\right\}.$$

Here $j$ runs from 0 to 5 and $i$ from 0 to 17. At period 6 the difference for length 54 against the reference is $F_6 V_{18}$ by (6). Formula (7) takes positive parts before summing by classes. It dominates both terms of this comparison. The example in Section 7 illustrates a strict gain for a smaller set of lengths.

At length 108 we also make the comparison at 36 and then 6. The minimum $B_{108}$ dominates $s_{108}$ and $B_{54}$. Retaining only the individual digit sum $s_{108}$ can lose information even after all previous conditions have been applied.

### A cyclic way to evaluate the vectors

Fold the digits of $R_k$ by position modulo $d$, obtaining counts $f_i$. Let $r_i$ be the digits of $R_d$ padded to length $d$, with index zero at the units digit. Put $c_i=C_d^k(d-1-i)$. By (2),

$$f_i+c_{i-1}=r_i+3c_i \qquad (i\bmod d). \qquad (8)$$

Thus the carry counts in the implementation are indexed by position, in reverse order to the phase convention. Reversing by $j=d-1-i$ at every level is consistent with folding because $d$ divides the longer period. The components can be added, compared and maximized using integers.

Equation (8) determines the cyclic vector uniquely. The difference of two solutions would satisfy $z_{i-1}=3z_i$ around the whole circle, forcing it to be zero. The next section verifies the short evaluation used in the search.

<!-- page -->

## 13   Computing the carries in three passes

Let $q=k/d$ and $A_f=\sum_{i=0}^{d-1} f_i 3^i$. We have

$$A_f=R_d+(3^d-1)c_{d-1},\qquad 0\leq c_{d-1}\leq q-1.$$

The identity follows by weighting (8) and summing. The bound follows from $A_f\leq q(3^d-1)$ and $R_d\geq1$.

One pass from position 0 to position $d-1$ with initial incoming carry $t$ ends with

$$J(t)=\left\lfloor\frac{A_f+t}{3^d}\right\rfloor.$$

Write $c=c_{d-1}$. Then $J(c)=c$. For every pair used here $q<3^d$, so $J(0)$ is $c$ or $c-1$. If it is $c-1$, then $J(c-1)=c$ because $R_d\geq1$. Consequently $J(J(0))=c$. A third pass computes the whole cyclic vector. The code checks all target digits and the closing carry on that pass.

### From a trial budget to an exclusion

For $0\leq n<31$ direct evaluation of $2^n\bmod3^{19}$ gives a clean word only for $n=0,2,8$. For larger $n$, suppose the low 19 digits are clean and $s_3(2^n)\leq W$. Both prefix cuts are then clean and the tail for each cut must have cost at most $W-s$.

All comparisons below discard a class only when cleanliness fails or a necessary cost exceeds this allowance. As $3\equiv1\pmod2$, the digit sum of $2^n$ is even for every $n\geq1$. Thus excluding a trial budget $W$ with $W$ even gives a lower bound $W+2$ for the powers in Theorem 1.

<!-- page -->

## 14   Covering all exponents

We use the following steps from Camarero Vera, Result III. Each is a sufficient period after an initial range. Minimality is unnecessary.

| Data fixed | Step | Value | Ratio |
|---|---|---|---|
| Low 13 | $H$ | 1,062,882 | — |
| $M_{72}$ | $A$ | 70,607,251,260 | 66,430 |
| $M_{78}$ | $B$ | 1,596,218,129,234,820 | 22,607 |
| $M_{54}$ | $C$ | 2,486,907,845,347,849,560 | 1,558 |
| Low 19 | $D$ | 1,812,955,819,258,582,329,240 | 729 |
| $M_{108}$ | $F$ | 1,372,407,555,178,746,823,234,680 | 757 |

For the step $S$ of a row and its modulus $m$ the direct repeated-squaring check is

$$2^{S+8}\equiv2^8\pmod m.$$

For low digits the modulus is $3^h$. Multiplication by $2^{n-8}$ proves the period for $n\geq8$. Some moduli are even, so canceling the initial factor would be invalid. A class represented by $t$ can always be evaluated with exponent $t+F$, even if $t=0$. All the checks for this table appear in `src/cyclic.py`.

### The clean extensions

Every class $t\bmod S$ has $r$ children $t+iS$ modulo $rS$ for $0\leq i<r$. At $C$ the additional identity

$$2^C\equiv1+668\cdot3^{13}\pmod{3^{19}}$$

makes the next stage especially simple. Write $2^t\bmod3^{19}=a+3^{13}z$ with $0\leq a<3^{13}$. Then $t+jC$ has six new trits given by $z+668aj\bmod729$. This is a bijection since $3\nmid668a$. Exactly 64 extensions are clean. We enumerate them by their six-trit values and recover $j$ by modular inversion.

<!-- page -->

## 15   Exhaustion for the first two budgets

Start with all $H$ classes. Test the clean low 13 trits, then successively introduce lengths 72, 78 and 54. At each stage test the new individual lower bound $s+s_k$. Apply the pair test after 78 and the triple test after 54. Extend to 19 trits as in Section 14. Recompute every word and repeat all three individual tests and both comparisons for the new tail. Finally introduce length 108.

### Reproducing the earlier calculation

At $W=54$ we used $B_{\rm sep}$ at the two triple tests and only the individual test at 108. The numbers match the corresponding stages of Result III. The row for 19 trits counts just the clean extensions in its first column.

| Stage | Tested | After individual tests | Retained |
|---|---|---|---|
| Low 13 | 1,062,882 | 4,096 | 4,096 |
| 72 | 272,097,280 | 91,411 | 91,411 |
| 78 | 2,066,528,477 | 100,026 | 7,514 |
| 54 | 11,706,812 | 3,711,502 | 188,043 |
| Low 19 | 12,034,752 | 2,053,767 | 643,050 |
| 108 | 486,788,850 | 0 | 0 |

### Using the tree at $W=56$

We now use (7) at both triple stages, and also at 108 when a class passes the individual condition.

| Stage | Tested | After individual tests | Retained |
|---|---|---|---|
| Low 13 | 1,062,882 | 4,096 | 4,096 |
| 72 | 272,097,280 | 252,799 | 252,799 |
| 78 | 5,715,026,993 | 798,233 | 66,015 |
| 54 | 102,851,370 | 44,233,288 | 1,539,873 |
| Low 19 | 98,551,872 | 19,857,321 | 6,064,003 |
| 108 | 4,590,450,271 | 0 | 0 |

Each potential exception reaches a tested class at every stage. No final class remains. This already gives a lower bound of 58 by Section 13.

<!-- page -->

## 16   Exhaustion at the higher budgets

We repeated the complete progression with the same tree test at each higher budget. The first count for 19 trits again includes only the clean extensions.

### Budget $W=58$

| Stage | Tested | After individual tests | Retained |
|---|---|---|---|
| Low 13 | 1,062,882 | 4,096 | 4,096 |
| 72 | 272,097,280 | 644,705 | 644,705 |
| 78 | 14,574,845,935 | 5,465,429 | 506,332 |
| 54 | 788,865,256 | 431,994,443 | 19,860,325 |
| Low 19 | 1,271,060,800 | 296,929,676 | 87,596,806 |
| 108 | 66,310,782,142 | 35 | 0 |

The least $s+s_{108}$ at the final stage was 54. The individual test left 35 classes. Formula (7) excluded all of them. Rows give the individual cost and columns the joint cost, both including the prefix.

| Individual cost | 60 | 62 | 64 | 66 | 68 | 70 | 72 | Count |
|---|---|---|---|---|---|---|---|---|
| 54 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 2 |
| 56 | 1 | 1 | 0 | 2 | 1 | 0 | 0 | 5 |
| 58 | 0 | 1 | 8 | 9 | 4 | 4 | 2 | 28 |

For instance, $t=241692628264873236$, $j=7$ and $i=743$ give $n=t+jC+iD+F$. The individual cost is 54 and the joint cost is 64. Both numbers measure only the digit requirements of the congruences.

Every class modulo $F$ satisfying the necessary conditions would reach the last column. Its zero count for $W=58$ excludes all the eligible exponents by Section 13. This proves Theorem 1.

<!-- page -->

## 16.1   What the final test measures

The smallest $s+s_{108}$ among classes actually tested at the last stage was 62 for the first run and 58 for the second. These minima depend on the earlier filters. For instance the first minimum alone does not prove a lower bound of 62. A class rejected earlier may have failed only by exceeding 54.

### Necessity and sharpness of the residue test

Fix any class modulo $F$ with a clean 19-trit prefix. The residues for all four lengths are well defined for exponents at least 31. If (7) for 108 plus the cost of this prefix is at most $W$, there is an ordinary integer meeting all those residue conditions, with digit sum at most $W$ and only zeros and ones.

To see this, keep the prescribed prefix. Realize the minimum for the tail using Theorem 3 and place its tokens in distinct positions above the prefix. Its residue for 54 is automatic. Adding the prefix gives an integer in the required classes. The tests at 13 trits hold too, because the digits between the two cuts are already part of this integer.

Thus any improvement after reaching a nonempty terminal list would need more information about the powers, such as another congruence. Passing all the tests would say nothing about whether that integer is itself a power of two.

### Checking the exhaustion

Sections 17–20 describe the arithmetic used to obtain the counts. They can also be replaced in a slower implementation by modular exponentiation for each child with exponent increased by $F$, followed by direct division and (7). The reference tables are in `results/cyclic.csv`. Rerunning the search is necessary for a computational verification of the empty terminal sets. The row identities in the table alone cannot certify that every child was tested.

<!-- page -->

## 17   Splitting the moduli

To avoid a full modular exponentiation for each child, write $X=3^{k/2}$ at each even length and split

$$M_k=(X-1)(X+1)=LP,\qquad N=(X+1)/P,\qquad L=(X-1)N.$$

In every row $\gcd(L,P)=1$. The outer step $S$ fixes the value modulo $L$ and the current prefix. The last two columns give the outer and inner loop sizes.

| $k$ | $P$ | $S$ | Outer | Inner |
|---|---|---|---|---|
| 72 | 282,429,005,041 | $A/73$ | 910 | 73 |
| 78 | 29,277,067 | $47A$ | 47 | 481 |
| 54 | 19,927 | $38B$ | 38 | 41 |
| 108 | 150,094,634,909,578,633 | $D$ | 1 | 757 |

An outer index $i$ and inner index $j$ give child number $i+rj$ when there are $r$ outer indices. This visits all children once. For each outer choice let $z$ be the residue of the power modulo $L$, and let $u$ be the representative of $z-a$ in $[1,L]$. With $v$ the current power residue modulo $P$ set

$$c=(v-a-u)L^{-1}\bmod P,\qquad R_k=u+cL.$$

This gives the required positive representative by the Chinese remainder theorem, since $0\leq c<P$. As the exponent advances by $S$, putting $\beta=2^S\bmod P$ gives

$$c\ \longmapsto\ \beta c+(\beta-1)(a+u)L^{-1}\pmod P.$$

A table of powers of $\beta$ gives another way to perform the same evaluation. We describe that version in Section 20. All inverses used here are checked by the extended Euclidean algorithm. The factors $P$ need not be prime.

<!-- page -->

## 18   Tables and prefix changes

We use short tables of powers of two modulo the following factors. For each factor in the middle column, entries run from exponent 8 through one period starting there, indexed cyclically. Closure is checked at the next exponent.

| $k$ | Factor | Period | Extra factor | Extra period |
|---|---|---|---|---|
| 72 | $L$ | 1,326,780 | — | — |
| 78 | $L/7333$ | 1,195,740 | 7,333 | 2,444 |
| 54 | $L$ | 1,292,760 | — | — |

For 78, combine the two residues by ordinary coprime reconstruction. All the indicated periods divide their outer steps. The odd factors use tables starting at exponent zero. For the factors $P$ at lengths 78 and 54 we use periods 375,180 and 9,963, respectively. Powers for $P$ at 72 are evaluated by repeated squaring.

### Updating the prefix

When the prefix increases by $\delta$, replace each old representative $R_k$ for $k=72,78,54$ by the positive representative of $R_k-\delta$. Only one modular correction can be needed since $0\leq\delta<3^{19}<M_k$. The exponent changes by a multiple of $C$, preserving the three power residues.

For the last modulus write $X=3^{54}$ and $Z=3^{18}$. We have

$$L=(X-1)(Z+1)=\operatorname{lcm}(M_{54},M_{36}).$$

The updated $R_{54}$ and $R_{36}$ are available, the latter by reducing $R_{72}$. Let $\eta=(R_{36}-R_{54})\bmod M_{36}$. Then

$$u=R_{54}+\frac{\eta}{Z-1}(X-1).$$

Indeed $\eta$ is a multiple of $Z-1$, and $X-1\equiv Z-1\pmod{M_{36}}$. The quotient runs from 0 to $Z$, giving $1\leq u\leq L$. For $P$ at 108 we use the starting power modulo $P$ and multiply by $(2^C)^j$ for the chosen extension $j$.

<!-- page -->

## 19   Keeping the integer arithmetic exact

Write $u=u_0+Xu_1$, with $0\leq u_0<X$, and set $f=cN$. Since $0\leq c<P$, we have $0\leq f<X+1$ and in fact $f\leq X+1-N<X$ for every row of the table. Define $\epsilon=1$ if $u_0<f$ and zero otherwise. Then the two halves of $R_k$ are

$$x=u_0+\epsilon X-f,\qquad y=u_1+f-\epsilon.$$

Indeed $x+Xy=u+cL$, and the range of the positive representative implies $0\leq x,y<X$. Even at length 108 we need only the two halves. Digit sums are evaluated in blocks of at most nine trits, using the table generated from $s_3(3t+i)=s_3(t)+i$.

### Widths

The C code uses unsigned 64-bit words and the compiler extension for 128-bit integers. Through the $C$ stage, exponent representatives are below $C<2^{62}$. The next two indices are held separately. An updated prefix is below $3^{19}<2^{31}$.

For $k\leq78$, $X\leq3^{39}<2^{62}$ and $3^{78}<2^{124}$. At the last stage $X=3^{54}<2^{86}$ and $L<3^{54}(3^{18}+1)<2^{115}$. Products modulo a factor $P$ use a reduction between multiplications. Every $P$ is below $2^{58}$. For 78 and 54 the smaller modular recurrences use only 64 bits, since the factors are below $2^{25}$. Extended Euclidean coefficients here fit signed 128-bit integers.

### Counters

Before the final lifts even the crude bound $4\,096\cdot66\,430\cdot22\,607\cdot1\,558\cdot64$ fits 64 bits. The program checks the total number at length 108 against 757 times the retained count at 19 trits using a 128-bit product. All terminal subset counts are bounded by this total.

<!-- page -->

## 20   A second implementation of the inner loop

The ordinary version advances $c$ by the modular recurrence of Section 17. The `CYFAST` version changes the 757 final lifts and the digit sums of the two 54-trit halves. The following estimates justify its use without floating point.

### Multiplication by a fixed residue

Here $P$ is the factor at length 108, $S=D$, and $v$ is the starting power residue modulo $P$. Precompute $f_i=(2^D)^i\bmod P$ and $\mu_i=\lfloor2^{64}f_i/P\rfloor$. Put

$$z=vL^{-1}\bmod P,\qquad t=-(a+u)L^{-1}\bmod P.$$

The coefficient at lift $i$ is $(zf_i+t)\bmod P$. For the quotient estimate $q=\lfloor z\mu_i/2^{64}\rfloor$, the real product prior to flooring differs from $zf_i/P$ by less than $z/2^{64}$ when $z>0$, and agrees for $z=0$. Thus $q$ is at most one below the integer quotient and never above it.

The residual $zf_i+t-qP$ lies in $[0,3P)$ and $3P<2^{64}$. Computing the expression with unsigned 64-bit wraparound gives exactly this residual. Subtracting $2P$ and then $P$ when applicable gives the required residue.

### Splitting a half into 27-trit parts

Set $J=3^{27}$. For $0\leq x<J^2$ use the estimate

$$q=\left\lfloor\frac{\lfloor x/2^{22}\rfloor\lfloor2^{86}/J\rfloor}{2^{64}}\right\rfloor.$$

Both factors fit 64 bits. Before the last floor the shortfall from $x/J$ is bounded above by $3^{54}/2^{86}+2^{22}/J<1$. The residual $x-qJ$ is in $[0,2J)$, so one comparison and correction suffice. This also justifies the low-word subtraction used by `limb`.

<!-- page -->

## 20.1   An optional early test

With `CYFAST` the additional flag `CYSCREEN` can reject a lift using only 18 low trits. Here $X=3^{54}$, $Z=3^{18}$ and $N=Z+1$. Keep the notation of Sections 17–19 and let $r=R_{54}$. The halves of $R_{108}$ satisfy

$$x+y=r+(X-1)e,\qquad e\in\{0,1\}.$$

This follows from $1\leq x+y\leq2(X-1)$ and the positive residue convention. The ordinary carries when adding $x$ and $y$ starting with $e$ and ending with $e$ are the cyclic borrows when subtracting $x$ from $r$. Indeed, if $c_{-1}=e$, they obey

$$x_i+y_i+c_{i-1}=r_i+3c_i,\qquad c_{53}=e.$$

The cost $s_{108}$ is thus $s_{54}+2\sum_{i=0}^{53}c_i$. A borrow at position $i$ occurs precisely when $x_i+c_{i-1}>r_i$. Starting at zero instead of $e$ can only decrease each borrow.

### A computable lower bound

Set $r_0'=r\bmod Z$, $x_0'=(u-c)\bmod Z$, where $c$ is the coefficient in Section 17. Then $x_0'=x\bmod Z$ since $N\equiv1\pmod Z$ and $Z\mid X$. Put $y_0'=(r_0'-x_0')\bmod Z$ and $\delta=1$ if $x_0'>r_0'$ or zero otherwise. Subtracting with no incoming borrow gives outgoing borrow $\delta$. Summing the 18 digit equations now gives

$$s_{108}\geq s_{54}+s_3(x_0')+s_3(y_0')-s_3(r_0')-\delta.$$

The four terms after $s_{54}$ equal twice the number of these 18 borrows, including the last one. The code skips the full calculation only if the lower bound with the prefix added exceeds the budget and is at least the smallest individual cost seen so far. Thus neither the reported minimum nor the count of individual successes changes.

<!-- page -->

## 21   Verification

The repository contains two build modes of a C enumeration and two Python checks. The command sequence is in `VERIFY.md`. Both modes use the same progression and carry logic. They provide different evaluations of the expensive last stage.

### Integer tests independent of the enumeration

The script `src/costtree.py` solves the additive problem of Section 10 by breadth-first search, then compares every residue against (5). This covers 143,929 classes in six cases. The smallest case is the one-element group in base two.

| Base | Tree | Classes | Maximum minimum |
|---|---|---|---|
| 2 | $(1,1)$ | 1 | 1 |
| 2 | $((4,6),5)$ | 9,765 | 6 |
| 3 | $(3,6)$ | 728 | 12 |
| 3 | $(4,6)$ | 7,280 | 12 |
| 3 | $((3,4),5)$ | 125,840 | 10 |
| 4 | $(2,3)$ | 315 | 9 |

### Arithmetic checks on the power problem

The script `src/cyclic.py` checks the period and factor identities, the small powers, 276 direct examples including all-twos words, and the table arithmetic. With `src/cyclic_probe.c` compiled in each mode we tested 2,048 specified cases per mode against Python integer powers with exponent increased by $F$. We checked the prefix, the four representatives, the cost calculations via direct rotations and the two tree minima via positive modular residues.

The two methods in Sections 17 and 20 gave identical counters at $W=54,56$. For $W=58$ we ran the ordinary recurrence and the accelerated version with the early test of Section 20.1. Every counter agreed. The file `results/terminal58.csv` lists all 35 final individual successes. The Python check reconstructs both prefix cuts, the residues, both costs and each earlier decision for these cases from $n=t+jC+iD+F$. Full verification still requires the loops and the coverage proof of Sections 13–16.

No Lean verification of Theorem 1 is claimed here. The Lean files accompanying other notes have different scopes.

<!-- page -->

## 22   Sources, credit and scope

The original question asks whether only finitely many powers of two have ordinary ternary digits restricted to 0 and 1.

[Statement and context for Erdős problem 406](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0406)

### Earlier thresholds

V. S. Dimitrov and E. W. Howe, *Powers of 3 with few nonzero bits and a conjecture of Erdős*, Theorem 1.2, classified the powers of two that can be written using at most 25 distinct powers of three.

[Dimitrov and Howe, Theorem 1.2](https://arxiv.org/pdf/2105.06440#page=3)

Jorge Camarero Vera's Result III, dated 18 December 2026, gives the lower bound 56 with the same clean-prefix condition. Sections 1–4 of that manuscript supply the earlier cyclic price inequalities, the exponent progression, the two cuts and the data for the $W=54$ comparison. Its repository also gives a Lean proof of that earlier bound.

[Camarero Vera, At least 56 ones in any further power of two omitting the ternary digit 2](https://github.com/Shagai/erdos406-results/tree/bb4b97e06f0b8496c425025b61de256548f50c266163e450b9d39b4be0434138/results/003-56-ones)

### This note

The tree formula and its constructive proof explain when a collection of rotated prices gives the full minimum forced by simultaneous congruences. The cycle example exhibits families for which all smaller subproblems omit a global constraint. For powers of two we combine the rotations in two stages, implement the search with split moduli and increase the tested budget. The check at $W=54$ uses the earlier tests to make an arithmetic comparison possible.

OpenAI Codex generated this manuscript, the programs and the calculations at the request of the publishing account holder. The comparison with earlier work does not imply endorsement by its authors. No priority, human verification or peer review is claimed.

[Source, data and verification guide](https://github.com/lizisama0712-cell/erdos-406-ternary-weights)
