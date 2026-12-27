# Long blocks in the ternary words of powers of two

**Research note V**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Bugeaud [5] showed that the longest repeated block in the ternary word of $2^n$ has length $o(n)$, allowing overlaps. We give a quantitative bound on the exceptional scales, compare blocks across powers and study simultaneous relations among several blocks.

> **Uniqueness.** Fix $\eta>0$. For all sufficiently large integers $L$, each block of length at least $\eta L$ occurring among the ternary words for $2^1,\ldots,2^L$ determines both its exponent and its position.

We use the interval form of the quantitative Subspace Theorem of Evertse and Ferretti [1]. It bounds how many dyadic intervals of exponents can contain exceptions. Their locations need not be known. Throughout, the digits are ordinary ternary digits and no block may extend outside a word.

### More than equality of two blocks

Choose blocks of the same length at $d$ distinct starting positions in one word. Write them as columns in the same order of reading. For fixed $d$ and length at least $\eta n$, eventually these columns and the column of ones are linearly independent. For several powers a relation can survive, but it forces an exact arithmetic relation. For two blocks the only possibility at large scales is consecutive powers, the same start and constant carry on doubling.

### Why this leaves problem 406 open

For $2^8=(100111)_3$ the word doubles to $(200222)_3$. Every hypothetical further power omitting 2 would also double with no carries. This is precisely one of the permitted relations. The results constrain repetitions and linear relations in the words. They do not prove there are only finitely many powers omitting 2.

This AI-generated research note has not been independently reviewed by a human. The mathematical input and the scope of the accompanying tests are specified in the final section.

<!-- page -->

## 1   Words, occurrences and exceptional scales

Let $\alpha=\log_3 2$, $M_n=\lfloor\alpha n\rfloor$ and $2^n=\sum_{i=0}^{M_n} b_i(n)3^i$, for integers $n\geq1$. Positions start at the units digit. For integers $G\geq1$ and $0\leq i\leq M_n+1-G$ write

$$B_n(i,G)=(b_i(n),\ldots,b_{i+G-1}(n))^{\mathsf{T}}.$$

An occurrence is specified by $(n,i)$ for a given $G$. Let $I_q=[2^q,2^{q+1})$ for $q=0,1,\ldots$. A scale is one such interval. Unless indicated, logarithms are natural and $0<\eta\leq1$.

### Repetitions inside one power

Let $R(n)$ be the greatest length of a block with two occurrences in the same word, or zero if there are none.

> **Theorem 1.** The number of $q$ for which some $n\in I_q$ has $R(n)\geq\eta n$ is at most $10^{16}\eta^{-4}\log^2(216/\eta)$.

This recovers $R(n)=o(n)$ from [5], since any finite collection of these intervals contains only finitely many integers. A quantitative consequence is

$$\sum_{q\geq0}\left(\max_{n\in I_q}\frac{R(n)}{n}\right)^s<\infty\qquad(s>4).$$

Indeed, integrate the bound in Theorem 1 against $s\eta^{s-1}\,d\eta$ from zero to one. All summands are nonnegative and the integral converges.

### Repetitions across the family

**Theorem 2.** The number of scales containing $N=\max(n,m)$ for a pair of distinct occurrences $(n,i),(m,j)$ with $B_n(i,G)=B_m(j,G)$ and $G\geq\eta N$ is $O(\eta^{-5}\log^2(2/\eta))$.

This follows from the two-column case of Theorem 3 below. It implies the uniqueness assertion on page 1 since $M_n+1\leq n$ and a block of length at least $\eta L$ requires $N\geq\eta L$.

<!-- page -->

## 2   Affine independence and its exceptions

Fix $d\geq1$. Consider distinct pairs $(n_i,s_i)$ with $N=\max_i n_i$ and valid columns $B_{n_i}(s_i,G)$ where $G\geq\eta N$. The exponents need not be distinct. An affine relation means real numbers $c_i$, including $c_0$, such that

$$c_0+\sum_{i=1}^d c_i b_{s_i+t}(n_i)=0\qquad(0\leq t<G).$$

> **Theorem 3.** Outside at most $O_d(\eta^{-(2d+1)}\log^2(2/\eta))$ scales of $N$, every affine relation forces $\sum_i c_i 2^{n_i}3^{-s_i}=0$, where the sum runs from 1 to $d$.

There is a second necessary condition. There is a finite list $\mathcal D_d$ of integer pairs, with first coordinate nonzero, depending only on $d$. Outside the same scales, any nontrivial affine relation requires a difference $(n_i-n_j,s_i-s_j)$ on this list. Section 10 gives a cardinality bound. Its entries need not be known.

In particular the columns and the column of ones are independent when distinct exponent values are sufficiently far apart. For $d=2$, dependence is possible only with identical starts in consecutive powers. Section 11 determines the carries and proves Theorem 2.

### Several positions in a single word

**Theorem 4.** In the special case $n_1=\cdots=n_d=N$, the number of scales permitting a nontrivial relation is at most

$$C(d+1)^{12}\eta^{-2}(200/\eta)^d\log^2\!\left(48(d+1)^2/\eta\right)$$

for an absolute constant $C$. Thus for fixed $d$ the bound is $O_d(\eta^{-(d+2)}\log^2(2/\eta))$.

Equivalently, outside these scales the rows of the $G$ by $d$ matrix of digits affinely span $\mathbb Q^d$. This holds even if some of the windows overlap almost completely. A rational matrix has the same rank over the reals and the rationals.

<!-- page -->

## 3   A quantitative interval theorem

We use Evertse and Ferretti [1, Theorem 1.2 and (1.7)]. Here is the specialization we need. Use the places $S=\{\infty,2,3\}$ of the rationals and $|p|_p=p^{-1}$. In dimension $D\geq2$ choose at each place $D$ linearly independent forms $L_{iv}$ from the coordinate forms and their sum. Choose weights $c_{iv}$ with

$$\sum_i c_{iv}=0\quad(v\in S),\qquad\sum_{v\in S}\max_i c_{iv}\leq1.$$

For $Q>1$ use the twisted height

$$H_Q(x)=\prod_{v\in S}\max_i\{|L_{iv}(x)|_v Q^{-c_{iv}}\}\prod_{v\notin S}\max_i|x_i|_v.$$

The second product is at most one for integral vectors. Suppose $0<\delta\leq1$.

> If $H_Q(x)\leq Q^{-\delta}$ and **no nonempty subsum** of the coordinates of $x$ vanishes, then $Q$ lies below $D^{1/\delta}$ or in one of at most $1+10^5\,4^D D^{10}\delta^{-2}\log(6D/\delta)$ intervals $[Q_a,Q_a^\omega)$ with $\omega=\delta^{-1}\log(6D)$.

The same intervals work for every such vector with this fixed system and fixed $\delta$. Indeed the exceptional proper subspace of [1] satisfies at least one nonempty coordinate subsum equation. This is where the condition on subsums enters.

### A convenient normalization

Take $Q=3^{hN}$ and upper bounds $|L_{iv}(x)|_v\leq3^{N d_{iv}}$. Set $\bar d_v=D^{-1}\sum_i d_{iv}$ and $c_{iv}=(d_{iv}-\bar d_v)/h$. Then

$$H_Q(x)\leq3^{N\sum_v\bar d_v},\qquad\sum_v\max_i c_{iv}=\frac{1}{h}\sum_v(\max_i d_{iv}-\bar d_v).$$

Each interval in $Q$ corresponds to a range in $N$ with endpoint ratio $\omega$, meeting at most $2+\log_2\omega$ scales. The initial range is $N<\log_3 D/(h\delta)$.

<!-- page -->

## 4   Two equal blocks

We use the cancellation behind [5, (2.2)]. Suppose $B_n(i,G)=B_n(j,G)$ with $i<j$ and $G\geq\eta n$. Put $p=j-i$, $Y=2^n$, $X=3^pY$ and

$$Z=3^{j+G}\left(\left\lfloor Y/3^{i+G}\right\rfloor-\left\lfloor Y/3^{j+G}\right\rfloor\right).$$

Subtracting cancels the two blocks, leaving

$$X-Y-Z=3^p(Y\bmod3^i)-(Y\bmod3^j),\qquad |X-Y-Z|<3^j.$$

Here $0<Z<X$ since $X\geq3Y$ and $3^j\leq3^{M_n}<Y$. The difference $X-Y-Z$ is nonzero modulo three. Thus no nonempty subsum of $x=(X,-Y,-Z)$ vanishes. Neither the case $i=0$ nor overlap requires a change.

### Freezing the weights

Set $N=n$ and $h=2$ in Section 3. Use the first two coordinates and the sum at infinity, and coordinates at both finite places. Put $p/n,j/n$ in grid intervals $[u_-,u_+]$, $[v_-,v_+]$ of width at most $\eta/4$ in $[0,1]$, using $\lceil4/\eta\rceil$ equal divisions. Use these upper exponents.

| Place | First | Second | Third |
|---|---|---|---|
| $\infty$ | $\alpha+u_+$ | $\alpha$ | $v_+$ |
| $2$ | $-\alpha$ | $-\alpha$ | $0$ |
| $3$ | $-u_-$ | $0$ | $-v_- -\eta$ |

The sum of all nine exponents lies in $[-\eta,-\eta/2]$. The normalization holds because $\alpha+1+\eta/3<2$. Consequently $H_Q(x)\leq Q^{-\eta/12}$.

Apply Section 3 in each of at most $(5/\eta)^2$ cells. The initial range $n<6/\eta$ is common to them. Each cell costs at most $1+10^5\cdot64\cdot3^{10}\cdot12^2\eta^{-2}\log(216/\eta)$ further intervals, each meeting at most $2+\log_2(36/\eta)\leq2\log(216/\eta)$ scales. Adding gives Theorem 1.

<!-- page -->

## 5   A sparse sum separated into two parts

We prove a lemma uniform in the coefficients and the starting positions. Let $B\geq1$ be a fixed integer. Select $1\leq k\leq d$ of the occurrences of Section 2 and relabel them $(a_i,s_i)$. Use nonzero integers $h_i$ of magnitude at most $B$. Let $\max_i s_i\leq j\leq N$ and $q_i=j-s_i$.

> **Lemma 5.** Except on $O_{d,B}(\eta^{-(2d+1)}\log^2(2/\eta))$ scales of $N$, every sum in (1) below is zero.

$$\sum_{i=1}^k h_i 2^{a_i}3^{q_i}=Z+E,\quad 3^{j+G}\mid Z,\quad |E|\leq B3^j.\qquad(1)$$

Here $Z,E$ are integers. If the sum is nonzero, discard vanishing nonempty subsums until none remain. Renumber and reuse $k$. Divide by $3^{\min_i q_i}$, subtracting $\min_i q_i$ from $j$ and from each $q_i$. The right side terms are separately divisible by this power of three. From now on $z_i=h_i2^{a_i}3^{q_i}$ denotes a surviving term and $\min_i q_i=0$.

### Counting parameter choices

Set $\tau=\eta/(32(d+1))$. We may assume $N\geq(1+\log_3 B)/\tau$, at a cost of $O_{d,B}(\log(2/\eta))$ initial scales. Put

$$\beta_i=\alpha a_i/N,\qquad u_i=q_i/N,\qquad v=j/N.$$

Since $s_i+G\leq\lfloor\alpha a_i\rfloor+1$, we have

$$\beta_i+u_i\geq v+\eta-1/N.\qquad(2)$$

Use a grid of mesh at most $\tau$ on $[0,1]$ with $O(1/\tau)$ cells, including the endpoint $\alpha$ for the $\beta_i$. Use subscripts $-,+$ for the lower and upper endpoints. Fix one $u_i=0$ exactly. If $k=d$, also fix one $\beta_i=\alpha$ exactly since no original term was removed. There are at most $2d-1$ free parameters including $v$, hence $O_d(\eta^{-(2d-1)})$ possibilities.

<!-- page -->

## 5.1   Three systems of forms

For a coordinate $z_i$ in the preceding proof, use upper exponents in powers of $3^N$ given by

$$d_{i,\infty}=\beta_i^++u_i^++\tau,\qquad d_{i,2}=-\beta_i^-,\qquad d_{i,3}=-u_i^-.$$

Here $\log_3 B\leq\tau N$. The sum of the three bounds is in $[0,3\tau]$. Start with coordinate forms at every place.

### The high part is zero

If $Z=0$, take the vector of the $z_i$. There must be at least two coordinates by (2) and $|E|\leq B3^j$. At infinity replace one coordinate form by the sum of all coordinates, with bound $v^++\tau$. By (2) and $1/N\leq\tau$ this lowers the total by at least $\eta-2\tau$.

### A subsum equals the high part

If $Z\neq0$ and a nonempty subset of the $z_i$ sums to $Z$, use this subset as the vector. It contains at least two terms since $v_3(z_i)\leq j+\log_3 B<j+G$. At 3 replace one coordinate form by the sum, with bound $-v^- -\eta$. This lowers the total by at least $\eta-\tau$ because $u_i\leq v$. This includes the case $E=0$.

### All other cases

Use all the $z_i$ and append $-Z$. At infinity replace the last form by the full sum. The last slot has bounds $v^++\tau,0,-v^- -\eta$ respectively, adding to at most $-\eta+2\tau$.

In all three cases no nonempty coordinate sum vanishes. The dimension satisfies $2\leq D\leq d+1$. The sum of the bounds lies between $-2$ and $-\eta/2$. The forms are independent at each place. Apply Section 3 with $h=3$. The normalization follows from $1+\alpha+\tau+2/D<3$ and the height satisfies $H_Q(x)\leq Q^{-\eta/(6D)}$.

Per grid cell there are boundedly many systems depending on $d$. Each costs $O_d(\eta^{-2}\log^2(2/\eta))$ scales. Multiplying by the cell count proves Lemma 5.

<!-- page -->

## 6   From columns to a gap in a polynomial

Return to the matrix whose rows are $(1,b_{s_1+t}(n_1),\ldots,b_{s_d+t}(n_d))$ for $0\leq t<G$. Its real kernel has a spanning set of integral vectors satisfying

$$\sum_{i=0}^d |c_i|\leq C_d=(d+1)!\,2^{d+1}.$$

Indeed, take a largest invertible minor of order $r$. For each free column, solve for the pivot coordinates by determinants, with the other free coordinates zero. Each determinant has size at most $r!\,2^r$ and there are at most $r+1$ nonzero entries. Fix one such nonzero vector. Some $c_i$ with $i>0$ must be nonzero.

### Aligning the starts

Let $J$ be the largest $s_i$ with $i>0$ and $c_i\neq0$. For every exponent $a$ with an active column set

$$P_a(T)=\sum_{i>0:\ n_i=a,\ c_i\neq0}c_i T^{J-s_i},\qquad B_a(T)=\sum_{j=0}^{M_a}b_j(a)T^j.$$

The exponents in each $P_a$ are distinct. The digit relations say that the coefficients of $\sum_a P_a(T)B_a(T)$ at $J,\ldots,J+G-1$ are all $-c_0$. Therefore

$$\sum_a(1-T)P_a(T)B_a(T)$$

has zero coefficients at every position from $J+1$ to $J+G-1$.

### Why direct evaluation may lose the relation

A nonzero polynomial $P_a$ can have value zero at three. For example the coefficient list of $T-3$ gives such a polynomial. If every group vanishes in this way, evaluation at three yields no nonzero terms. This matters for the claimed independence of columns from a single power.

We next remove the common root at three while keeping a long interval of zero coefficients. Then we regroup the remaining evaluation into at most $d$ terms, with coefficients bounded solely in terms of $d$.

<!-- page -->

## 7   Removing a root at three

Let $m$ be the least multiplicity of the root three among the $P_a$, allowing zero. Define

$$F_a(T)=\frac{(1-T)P_a(T)}{(T-3)^m},\qquad L=\lceil\log_3(4C_d+1)\rceil,\qquad m_0=\lfloor\log_2(2C_d)\rfloor.$$

Every $F_a$ has integral coefficients by monic division and at least one has $F_a(3)\neq0$. For the sum of absolute coefficients, $\|(T-3)U\|_1\geq2\|U\|_1$ by the triangle inequality. It follows that $m\leq m_0$ and $\sum_a\|F_a\|_1\leq2C_d$.

### Effect of one division

At every division the sum of the quotient polynomials multiplied by the corresponding digit polynomials has coefficients bounded by $4C_d$ in absolute value. Write $w_k$ for these coefficients. Where the old coefficients vanish, the new ones satisfy

$$w_{k-1}=3w_k.$$

On a vanishing interval starting at $k_0$, we have $3^{t+1}w_{k_0+t}=w_{k_0-1}$. Since these are integers, after discarding at most $L$ positions at the beginning all new coefficients in the interval vanish too.

### The remaining gap

Take $N>(1+m_0 L)/\eta$, so $G>1+m_0 L$. The omitted range costs $O_d(\log(2/\eta))$ initial scales. The product sum $\sum_a F_a(T) B_a(T)$ has zero coefficients in $[J+1+mL,J+G)$. Evaluate it at three and separate terms above and below this gap. We obtain

$$\sum_a 2^a F_a(3)=Z+E,\qquad 3^{J+G}\mid Z,\qquad |E|\leq2C_d 3^{J+1+mL}.\qquad(3)$$

The error bound uses the geometric sum of all lower powers of three. It imposes no assumption on the propagation of carries in the evaluated integer.

<!-- page -->

## 8   Preserving the original positions

In each $P_a$, sort the exponents $J-s_i$ and split them at every gap of at least $L$. Each resulting group $U$ has least exponent $q_U$ and span at most $(d-1)L$. Let $P_U$ be its polynomial and $a_U$ the corresponding exponent of two.

**Claim.** Each $P_U$ is divisible by $(T-3)^m$. For $m>0$, the evaluation of any prefix of whole groups within $P_a$, ending at exponent $r$, is divisible by $3^{r+L}$ since $P_a(3)=0$ and later terms start at $r+L$ or above. Its magnitude is at most $C_d3^r<3^{r+L}$. Therefore every prefix, and hence every group, vanishes at three.

On division by $T-3$ each group's support stays in its old interval, since this divisor has a nonzero constant term. The coefficient norm cannot increase. The prefix argument thus applies at each further division, proving the claim.

### The sum to which Lemma 5 applies

Factor $T^{q_U}$ out of $P_U/(T-3)^m$, and let $f_U$ be $-2$ times the value of the resulting polynomial at three. Then

$$|f_U|\leq A_d=2C_d 3^{(d-1)L},\qquad \sum_a 2^a F_a(3)=\sum_U f_U 2^{a_U}3^{q_U}.\qquad(4)$$

After ignoring zero coefficients there is at least one term, and each uses an original pair $(a_U,J-q_U)$. Take $j=J$ and $B=\max(A_d,2C_d3^{1+m_0 L})$ in Lemma 5. By (3) the sum on the right of (4) must be zero outside the indicated scales.

If $m=0$, this vanishing is exactly $\sum_i c_i 2^{n_i}3^{-s_i}=0$ after division by $-2\cdot3^J$. If $m>0$, that equation already follows from every $P_a(3)=0$. This holds for each bounded kernel vector and hence for every real relation.

With a single exponent the sum in (4) cannot vanish, since it is $2^a F_a(3)$ with $F_a(3)\neq0$. We sharpen the number of exceptional scales in this case next.

<!-- page -->

## 9   One exponent and many starts

For a single exponent $N$ we apply (1) to (4) with a tighter grid. Keep the notation $B$ of Section 8 and $k$ of Section 5. Divide out the least $3^{q_i}$ as before. The sum is nonzero and we may assume no nonempty coordinate sum vanishes. Write $D=k+1$, $\rho=\eta/(8D)$ and take $N\geq(1+\log_3 B)8(d+1)/\eta$.

The case $Z=0$ cannot occur. The magnitude of the sum is at least $2^N\geq3^{j+G-1}> B3^j$, exceeding the error bound. No nonempty subset of the $z_i$ sums to $Z$. Dividing such a subsum by $2^N$ would give a nonzero integer divisible by $3^{j+G}$ and of magnitude at most $dB3^j<3^{j+G}$.

### A grid ordered by positions

Use $(z_1,\ldots,z_k,-Z)$, with coordinates at finite places and the sum replacing the last form at infinity. Set $u_i=q_i/N$ and $v=j/N$. Fix $u_1=0$. After ordering, assign $u_2,\ldots,u_k,v$ to nondecreasing cells in a common grid of $E=\lceil8D/\eta\rceil$ equal parts of $[0,1]$. Assign boundaries consistently. Use the following upper exponents.

| Place | For $i\leq k$ | Last form |
|---|---|---|
| $\infty$ | $\alpha+u_i^++\rho$ | $v^++\rho$ |
| $2$ | $-\alpha$ | $0$ |
| $3$ | $-u_i^-$ | $-v^- -\eta$ |

The total lies between $-\eta$ and $-3\eta/4$ since $(k+D)\rho\leq\eta/4$. With $h=3$ the normalization follows from $1+\alpha+\rho+\eta/D<3$. Thus we may take $\delta=\eta/(8D)$ in Section 3.

There are $\binom{E+k-1}{k}\leq(e(E+k-1)/k)^k\leq(50/\eta)^k$ choices of cells. The order of the terms is free because we number coordinates after sorting. We need no separate system for each coefficient list.

<!-- page -->

## 9.1   Dependence on the number of columns

For each grid choice the number of scales in Section 3, apart from the common initial range, is at most an absolute constant times

$$4^{k+1}D^{12}\eta^{-2}\log^2(48D^2/\eta).$$

Here $D^{10}$ comes from the interval theorem and $D^2$ from $\delta^{-2}$. The second logarithm accounts for the number of scales met by one interval. Multiply by the grid count and sum the resulting geometric majorant from $k=1$ through $d$.

The initial ranges impose only $O(\log((d+1)/\eta))$ scales in total. Indeed $\log C_d=O(d\log(d+1))$, $m_0$ and $L$ have the same upper bound, and $\log B$ is at most polynomial in $d$. This proves the absolute-constant bound of Theorem 4.

### Simultaneous independence for a growing number of starts

Fix $\eta$ and $0<c<1/\log(200/\eta)$. For a set of $q$ of natural density one, every $N\in I_q$ and every $G\geq\eta N$ give independence of the columns and the column of ones simultaneously for all choices of

$$d\leq c\log(q+2)$$

distinct valid starts. To prove this, count the failing $q<Q_0$ by summing Theorem 4 up to $\lfloor c\log(Q_0+2)\rfloor$. The result is at most

$$Q_0^{c\log(200/\eta)+o(1)}=o(Q_0).$$

The density is taken among indices $q$. Each good index gives a statement about every exponent in its interval.

### A fixed number of errors

If a fixed nontrivial affine relation fails at at most $H$ positions of $G$ rows, the other rows split into at most $H+1$ stretches where it holds. One has length at least $(G-H)/(H+1)$. When $N\geq2(H+1)/\eta$ this is at least $\eta N/(2(H+1))$. Theorem 4 applies with this smaller fraction, as the same offset is added to all starts.

<!-- page -->

## 10   A finite list of differences

Return to (4) for several exponents. No nonempty subsum of the surviving terms from a single exponent can vanish. After removing the common $2^a$, the last selected group contributes a nonzero multiple of $3^{q_U}$. All earlier selected groups together have magnitude at most $2C_d3^{q_U-L}<3^{q_U}$, by the coefficient norms and the gaps.

Outside the scales of Lemma 5, partition (4) into minimal vanishing subsums. Every one of them uses at least two exponent values. For a subsum of $h+1$ terms, $1\leq h\leq d-1$, number its terms from zero and divide by the negative of term zero. This gives

$$\sum_{i=1}^h(-f_i/f_0)x_i=1,\qquad x_i=2^{a_i-a_0}3^{q_i-q_0}.$$

No nonempty subsum on the left vanishes. For each fixed coefficient tuple, the number of normalized solutions in the group $\langle2,3\rangle^h$ is at most

$$U_h=\exp\!\left((6h)^{3h}(2h+1)\right).$$

For $h=1$ the solution is unique if it exists. For $h\geq2$ use Evertse, Schlickewei and Schmidt [2, Theorem 1.1]. The group in the $h$ coordinates has rank $2h$ by unique factorization.

### Recovering the positions

Set $x_0=1$. The 2-adic and negative 3-adic valuations of $x_i/x_j$ give the exponent and starting-position differences for two of the original columns. Collect these ordered differences over every solution as above with nonzero integer $f_i$ of magnitude at most $A_d$. Discard pairs whose first coordinate is zero. This constructs a set $\mathcal D_d$ with

$$|\mathcal D_d|\leq\sum_{h=1}^{d-1}(2A_d)^{h+1}(h+1)^2 U_h.$$

Each minimal vanishing subsum supplies a pair on the list. This proves the remaining assertion of Theorem 3. The bound controls the number of pairs. It gives no bound on their largest spacing.

<!-- page -->

## 11   Carries and two columns

For a bounded integer kernel vector as in Section 6, define

$$K_t=\sum_{i=1}^d c_i\left\lfloor 2^{n_i}/3^{s_i+t}\right\rfloor,\qquad 0\leq t\leq G.$$

Under the arithmetic condition of Theorem 3 the unrounded sum is zero, so $|K_t|\leq C_d$. The relation on the digits is equivalent to $K_t-3K_{t+1}=-c_0$ for $0\leq t<G$. Therefore

$$2K_0-c_0=3^G(2K_G-c_0).$$

If $3^G>3C_d$ this forces $K_G=c_0/2$ and then $K_t=c_0/2$ at every position. Conversely these equalities give the digit relation. In particular, satisfying the arithmetic condition alone need not produce a relation.

### The two-column case

Outside the exceptional scales of Theorem 3 with $d=2$, neither column can be constant. A relation using a single column and the column of ones would contradict the arithmetic condition. Thus dependence is of the form $y=\lambda x+\mu\mathbf{1}$. For pairs $(n,s)$ and $(m,t)$ in this order the theorem gives

$$\lambda=2^{m-n}3^{s-t}>0.$$

Two rows with unequal entries of $x$ force $\lambda\in\{1/2,1,2\}$ since these entries and those in $y$ are trits. Hence $s=t$ and $|m-n|=1$ by unique factorization and distinctness. In particular equality of the blocks is impossible. This proves Theorem 2 with exponent $2d+1=5$.

Order the powers so $m=n+1$. Then $\lambda=2$, forcing either $\mu=0$ with $x$ taking values 0 and 1, or $\mu=-2$ with $x$ taking values 1 and 2.

Let $r_j\in\{0,1\}$ be the carry entering digit $j$ on doubling. The correction $r_j-3r_{j+1}$ equals 0 exactly for $(r_j,r_{j+1})=(0,0)$ and equals $-2$ exactly for $(1,1)$. Thus dependence occurs precisely for a constant carry throughout, including both boundary carries.

<!-- page -->

## 12   Two limits of the method

### Why count scales?

Suppose $2^n=A3^{j+G}+B$ with $A>0$ and $0\leq B<3^j$. An internal run of $G$ zeros survives in part under repeated doubling. For $0\leq t\leq G/4$ integral,

$$2^{n+t}=2^t A3^{j+G}+2^t B,\qquad 2^t B<3^{j+t}.$$

There is still a zero run of length at least $G-t$, giving a repeated block of length at least $G-t-1$. If $G\geq4$ and $G\geq\eta n$, this is at least $\eta(n+t)/3$, using $G\leq n$.

Thus a bound $P(1/\eta)$ on the number of individual exponents with $R(n)\geq\eta n$ would give the effective location bound $n\leq4P(3/\eta)/\eta$ for any such zero run. The interval theorem used here allows many exponents in the same interval. In the example, choosing consecutive starts in the surviving zero run can give proportional vectors in Section 4.

### Why high rank is compatible with binary digits

Fix $d$ and $\eta>0$. Fill a word of length $N$ with independent uniform binary digits. For a given list of $d$ distinct starts and a length $G\geq\eta N$, one can select at least $G/d^2$ rows having mutually disjoint sets of positions. Each row chosen greedily removes at most $d^2$ row indices, counting itself.

The selected rows are independent random vectors. Each lies on any given proper affine hyperplane with probability at most $1/2$, by conditioning on all but one coordinate with nonzero coefficient. For fixed $d$ there are only finitely many possible intersections of such hyperplanes with the Boolean cube.

A union bound over these intersections and at most $N^{d+1}$ choices of starts and length shows that the probability of any rank failure tends to zero. Thus binary words can meet the entire one-word independence condition. An argument for finiteness would have to use more about the arithmetic of these words.

<!-- page -->

## 13   References and verification

The use of the Subspace Theorem with repetitions in expansions of fixed numbers has an extensive history. See, for example, Adamczewski and Bugeaud [3]. For the moving integers $2^n$, Ullberg [4, Theorem 9] uses the Subspace Theorem at arbitrary cuts. His result already gives a length bound $o(n)$ for internal runs of zeros. We make no priority claim.

The proof uses the following results.

[1] J.-H. Evertse and R. G. Ferretti, *A further improvement of the Quantitative Subspace Theorem*, Annals of Mathematics 177 (2013), 513–590. See (1.3), (1.5)–(1.7), Theorem 1.2 and Lemma 15.3.

[The interval theorem, page 516](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4)

[2] J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), 807–836. See Theorem 1.1 and (1.2).

[The solution count, page 808](https://arxiv.org/pdf/math/0409604#page=2)

### Background

[3] B. Adamczewski and Y. Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer bases*, Annals of Mathematics 165 (2007), 547–565.

[Publisher's page](https://annals.math.princeton.edu/2007/165-2/p04)

[4] P. Ullberg, *Verified intervals and restrictions on exceptional exponents for powers of two in base three*, aiXiv 2612.01791v4, Theorem 9.

[Preprint, page 12](https://aixiv.online/pdf/2612.01791v4#page=12)

[5] Y. Bugeaud, *On the binary representation of powers of 3*. See Sections 2.2–2.3, especially (2.2) and the conclusion on pages 6–7, with base 3 and prime set $\{2\}$.

[Author's preprint](https://arxiv.org/pdf/2608.23017#page=6)

### Scope of the computer checks

The program `src/blocks.py` checks equal-block identities, carries, examples of division by $T-3$, and elementary numerical bounds. These checks do not prove the asymptotic conclusions. This note has no Lean or large search dependency.

[Repository and reproduction instructions](https://github.com/lizisama0712-cell/erdos-406-ternary-weights)
