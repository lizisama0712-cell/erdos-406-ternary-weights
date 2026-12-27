# Balanced ternary restrictions on exceptional exponents in Erdős problem 406

**Research note II**   •   OpenAI Codex (GPT-6)   •   27 December 2026

Call a power $2^n$ clean if its ordinary base-three expansion has no digit 2. The exponents $0,2,8$ give $1,4,256$. Write $w(x)$ for the number of nonzero digits in the balanced ternary expansion of an integer $x$, where digits are $-1,0,1$.

> **Theorem 1.** If $n>8$ and $2^n$ is clean, then $w(n)\geq20$.

This condition is on the exponent. In particular it excludes every sum of at most nineteen signed powers of three, allowing repetitions and arbitrarily large gaps. A local version involves just 163 output digits after a forced initial segment. We give an example showing that 162 cannot replace 163 for the weight-eighteen test.

### Long strings of digits

A single string of consecutive ones can have arbitrarily large weight. We therefore also study what happens when the exponent is multiplied by a binomial.

> **Theorem 2.** Under the same hypothesis, for every $k\geq4$ and each $s\in\{-1,1\}$ we have $w((3^k-s)n)\geq18$.

Consequently any expression of the form

$$n=\sum_{i=1}^h e_i3^{b_i}\sum_{j=0}^{\ell_i-1}(s3^k)^j,\qquad e_i=\pm1,\quad b_i\geq0,$$

with a common $k\geq4,s$ and arbitrary lengths, has $h\geq9$. Indeed $3^k-s$ reduces each progression to the difference or sum of two signed powers. Overlaps and cancellations are allowed.

### Status

The proofs combine finite exhaustive computations and mathematical reductions. Lean checks the reductions with the finite exclusions as explicit hypotheses. It also checks the example proving sharpness, without the search tables. The results leave open whether the number of clean powers is finite.

<!-- page -->

## 1   The exponent and the power

In ordinary ternary the power $2^8$ is $100111$. The balanced form of its exponent is $8=3^2-1$. The ordinary digit sum of the power is four, while $w(8)=2$. We use ordinary digits for the power throughout and balanced digits for the exponent, normalized tail and products.

### Earlier work

Saye [S] reported a verification through exponent $2\cdot3^{45}$. Ullberg [U] reports verification through $3^{47}+2\cdot3^{37}$ and a lower bound of fourteen on the balanced weight of a further exponent. Audric [A] raises the weight bound to sixteen by a block search with budget fourteen. For that budget the first 2 occurs by position $r+122$ in the normalization below. Our argument uses the five centers and stabilization of [U] and the block inversion of [A].

A bound on the number of ones in the power itself is a different restriction. For instance Camarero Vera [CV, Result III] proves a lower bound of 56 on that number for any further clean power. No verification over an initial interval of exponents, or prior weight exclusion, is used as an input here.

### Elementary weight rules

Each integer $x$ is uniquely $3q+d$ with $d\in\{-1,0,1\}$. Iterating gives its balanced word. Write $[x]_m$ for its centered representative modulo $3^m$, so $2|[x]_m|<3^m$. This is the integer formed by retaining the lowest $m$ digits. In particular, if $x=v+3^m q$ with $2|v|<3^m$, then

$$w(x)=w(v)+w(q),\qquad w(x)\equiv x\quad(\mathrm{mod}\ 2).\tag{1}$$

Balanced weight is the least number of signed powers of three summing to $x$. To see this, collect terms at the current position and replace their coefficient $c$ by $d+3q$ as above. Since $|d|+|q|\leq |c|$, the replacement cannot increase the number of terms. Continue upwards. Thus

$$w(x+y)\leq w(x)+w(y),\qquad w(3x)=w(-x)=w(x).$$

In particular an even exponent with $w(n)\leq19$ has $w(n)\leq18$. An odd exponent already gives the digit 2 in the units position.

<!-- page -->

## 2   Five residue classes

Let $g=-2$. For an even exponent, $2^n=g^n$. We use negative integer powers of $g$ modulo powers of three as well, taking the inverse of the denominator. Let $b(n)$ be the first index of a 2 in $2^n$, or infinity if there is none. Index zero denotes the units digit.

### Reduction at the first four trits

The power $g^n$ modulo 81 depends only on $n$ modulo 27. Testing residues $0$ through $26$, the four low digits all belong to $\{0,1\}$ just at

$$0,\ 2,\ 8,\ 15,\ 18,\ 20,\ 24,\ 26.$$

For $n>8$ with $b(n)\geq4$ the following table selects exactly one center $a$. Put $r$ equal to the largest integer such that $3^r$ divides $n-a$, and let $t=(n-a)/3^r$. Then $t>0$, $3\nmid t$ and $2|a|<3^r$.

| $n$ modulo 27 | $a$ | least allowed $r$ | $g^a$ | $w(a)$ |
| --- | --- | --- | --- | --- |
| 0, 18 | 0 | 2 | 1 | 0 |
| 2, 20 | 2 | 2 | 4 | 2 |
| 8 | 8 | 3 | 256 | 2 |
| 26 | $-1$ | 3 | $-1/2$ | 1 |
| 15, 24 | $-3$ | 2 | $-1/8$ | 1 |

The first two rows include only two residues each because the third fails the four-digit test. In the searches we allow every unit $t$ at every indicated depth $r$, thereby also testing some exponents already rejected at position three. By (1),

$$n=a+3^r t,\qquad w(n)=w(a)+w(t).\tag{2}$$

### Where the window begins

The lowest $r+1$ digits of $g^n$ are those of $g^a$ by (3) below. These are clean. Indeed $256=(100111)_3$, while $-1/2$ and $-1/8$ are the geometric sums with initial term 1 and respective ratios 3 and 9, interpreted modulo powers of three. Our relative index zero refers to the next digit, at position $r+1$.

<!-- page -->

## 3   Moving the valuation to a finite range

Set $D_r=3^{r+1}$. Cubing gives the integer recurrence used in [U].

$$g^{3^r}=1+D_rU_r,\qquad U_0=-1,\tag{3}$$

$$U_{r+1}=U_r+D_rU_r^2+3^{2r+1}U_r^3.$$

In particular $U_r$ is a unit modulo three and $U_{r+1}\equiv U_r$ modulo $D_r$. We interpret any rational number with denominator prime to three by its least nonnegative residue when taking ordinary low digits.

### Relative digits

If $c$ is the least residue of $g^a$ modulo $D_r$, put $C_{a,r}=(g^a-c)/D_r$. Write $F_{a,r}(t)$ for the word remaining after dropping the first $r+1$ output digits, defined modulo any power of three by

$$F_{a,r}(t)=\frac{g^a(1+D_r U_r)^t-c}{D_r}.\tag{4}$$

The low $m$ digits depend only on $t$ modulo $3^m$, by (3) at $r+m$. When $m\leq r+1$, expanding (4) to first order gives

$$F_{a,r}(t)\equiv C_{a,r}+g^a U_r t\quad(\mathrm{mod}\ 3^m).\tag{5}$$

The identity holds also for signed $t$ by taking a nonnegative representative. If $r\geq6$, then $C_{a,r}=0$ for the nonnegative centers. For $a=-1$ it is $-1/2$. For $a=-3$ it is $-3/8$ when $r$ is even and $-1/8$ when $r$ is odd. These are just the tails of the geometric sums after $r+1$ digits.

> **Stabilization.** The first $m$ relative digits agree for every two valuations of the same parity at least $\max(6,m-1)$, for the same center and the same $t$.

Indeed the constant agrees by the preceding calculation, and the slope agrees by the congruence following (3). The stabilization depends on the precision requested. We choose that precision from the computations at two large representatives.

<!-- page -->

## 4   The finite checks for Theorem 1

For a unit integer $t$ let $i_{a,r}(t)$ be the first index of a 2 in (4), starting at zero. Take infinity if there is none. For the weight test put

$$I_{a,r}=\sup\{i_{a,r}(t):t\in\mathbb Z,\ 3\nmid t,\ w(a)+w(t)\leq18\}.$$

The six-trit enumeration in §8 gives the following finite computation. Each center includes representatives 216 and 217. The column $u$ is the larger of their two indices. The other tested valuations are all those from the minimum in §2 through $u-1$.

| $a$ | $I_{a,216}$ | $I_{a,217}$ | $u$ | Cases | Max. $I$ | Where attained |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 154 | 154 | 154 | 154 | 162 | 40, 99 |
| 2 | 123 | 123 | 123 | 123 | 135 | 5, 63 |
| 8 | 130 | 130 | 130 | 129 | 144 | 18 |
| $-1$ | 144 | 144 | 144 | 143 | 158 | 20 |
| $-3$ | 143 | 143 | 143 | 143 | 152 | 74 |

For $r\geq u$, apply (5) with $m=u+1$. At the representative of the same parity, every admissible $t$ gives a 2 in those $m$ digits. The same is true at $r$. Thus the table of 692 cases implies a bound of 162 for every relative index in the test.

### The local conclusion

Suppose $n>8$ has $b(n)\geq4$ and use (2). Write $L=163$. If $b(n)>r+L$, the first $L$ relative digits are clean. They depend only on $[t]_L$. The weight test therefore gives $w(a)+w([t]_L)\geq19$. In particular

$$x\equiv n\quad(\mathrm{mod}\ 3^{r+L})\quad\Longrightarrow\quad w(x)\geq19\tag{6}$$

for every integer $x$, since the indicated digits are unchanged. Applying (6) with $x=n$ and using evenness proves Theorem 1. Equivalently, weight at most eighteen forces $b(n)\leq r+163$ whenever the normalization applies.

<!-- page -->

## 5   An example attaining the offset

Take $n_*$ to be the sum of $3^i$ for $i$ in $P$ minus the sum of $3^i$ for $i$ in $N$, where

$$P=\{51,72,90,110,111,140,144,148,192\},$$

$$N=\{40,42,47,57,65,96,116,142,185\}.$$

The two lists are disjoint, so $w(n_*)=18$. This exponent is positive and even. Its center is zero and $r=40$. Direct modular exponentiation gives

$$b(n_*)=203=40+163.$$

<!-- diagram witness -->

In particular all positions from 0 to 202 are clean. The example defeats any proposed replacement of 163 by 162 in the offset bound for weight at most eighteen. It also rules out replacing $L=163$ by 162 in (6), since $x=n_*$ would violate that conclusion.

### Independent check of the example

One can verify this small part without running the exhaustive computations. Accumulate $n_*$ from the two lists. Start with $y=1$ and $z=2$. Reading the binary digits of $n_*$ from low to high, replace $y$ by $yz$ whenever the current digit is one and square $z$ on every step. Reduce both quantities modulo $3^{204}$ each time.

Read 203 remainders of $y$ on division by three, replacing $y$ by its integer quotient each time. Every such remainder belongs to $\{0,1\}$, and the final quotient is 2. The file **Witness.lean** proves the repeated-squaring and digit checks correct. The proposition **fixed_example** in **Contracts.lean** states the result directly for the natural number $2^{n_*}$.

The example provides the lower side of a sharp bound. The upper side uses all branches of the finite checks, including those for negative balanced prefixes.

<!-- page -->

## 5.1   A stronger test at large valuations

We also ran the six-trit weight test with budget twenty at both stable representatives. Write $u_a$ for the larger index. The equalities in the two middle columns are computational.

| $a$ | $I_{a,216}$ at budget 20 | $I_{a,217}$ at budget 20 | $u_a$ |
| --- | --- | --- | --- |
| 0 | 169 | 169 | 169 |
| 2 | 142 | 142 | 142 |
| 8 | 143 | 143 | 143 |
| $-1$ | 162 | 162 | 162 |
| $-3$ | 155 | 155 | 155 |

> **Proposition.** Under the hypotheses of Theorem 1, if $r\geq u_a$ then $w(n)\geq22$. In particular the stronger conclusion holds whenever $r\geq169$.

Take $m=u_a+1$ in (5) and use the representative of matching parity. Every $t$ with $w(a)+w(t)\leq20$ fails in this window. For an even exponent the next possible weight is 22. The same argument as in (6) gives $w(x)\geq21$ for every $x$ congruent to $n$ modulo $3^{r+u_a+1}$. This use of the ten rows makes no assumption about the remaining valuations at budget twenty.

### Equality at every large scale in one class

Put $t_0=\sum_{i\in P}3^i-\sum_{i\in N}3^i$ with

$$P=\{1,3,19,28,33,38,62,85,118,138\},\quad N=\{0,5,11,22,79,99,103,114\}.$$

For every $r\geq142$, the exponent $n=2+3^rt_0$ is positive, even and has weight twenty. It has $b(n)=r+143$. Indeed, the row at $a=2,r=216$ has this input and a first 2 at relative position 142. For this center $C_{a,r}=0$, and the slope in (5) is fixed modulo $3^{143}$ for every $r\geq142$, irrespective of parity. Thus 143 relative digits are necessary in this class.

<!-- page -->

## 6   How balanced weight behaves under a cut

Fix $k\geq1$, $s=\pm1$, $p=3^k$ and $M=p-s$. For a residue modulo $M$ choose a centered representative $c$ satisfying $2|c|\leq M$. The possible tie changes just the sign. Write $\mu_M(x)$ for the weight of that representative of $x$.

### Least weight in a residue class

**Lemma 3.** We have $\mu_M(x)\leq w(x)$. The function $\mu_M$ is unchanged by negation or multiplication by three.

**Proof.** Split $x=v+pq$ with $2|v|<p$. Replacing $x$ by $v+sq$ preserves the residue. It does not increase weight, by (1). For $2|x|>M$ it decreases absolute value. Indeed one may take $q>0$ by symmetry, and then

$$x-(v+sq)=(p-s)q>0,\qquad x+(v+sq)=2v+(p+s)q.$$

The second expression is positive for $q\geq2$. For $q=1$ it equals $2x-M>0$. Iteration ends at a centered representative. Finally $3$ has inverse $s3^{k-1}$ modulo $M$. Both multiplications preserve the weight of an integer, so the minimum over the class is unchanged in either direction.

### The two sides of a cut

**Lemma 4.** For $x=v+3^j q$, $2|v|<3^j$, we have

$$w(Mx)\geq\max\{w(Mv),w(Mq)\}.\tag{7}$$

**Proof.** Write $Mv=z+3^j c$ with $2|z|<3^j$. Since $2|Mv|<3^j M$, we have $2|c|<M+1$, hence $2|c|\leq M$. Thus $w(c)=\mu_M(z)$ by Lemma 3 and $z\equiv-3^jc$ modulo $M$. In particular $w(c)\leq w(z)$ and $w(c)\leq w(c+Mq)$. Now

$$w(Mx)=w(z)+w(c+Mq)\geq w(z)+w(c)=w(Mv).$$

It is also at least $w(c)+w(c+Mq)\geq w(Mq)$ by the triangle inequality. This proves both assertions even when $v$ and $q$ have opposite signs.

<!-- page -->

## 7   Reducing steps of four or more to 630 tests

Let $v$ be any consecutive block of $k$ balanced digits of $x$, moved down to start at position zero. Two applications of (7) give

$$w(Mx)\geq w(Mv)=2w(v).\tag{8}$$

Indeed $Mv=3^kv-sv$ consists of two disjoint balanced blocks. We use (8) on $t$, since the first $r$ positions of $n$ can contain a long stretch of zeros. By (7), $w(Mn)\geq w(Mt)$.

### The long steps

Repeat the computation of §4 with the condition $w(t)\leq8$ in place of the bound on the whole exponent. The 266 six-trit cases give the following table. Here $L_a$ is one more than the largest relative index.

| $a$ | $u$ | Cases | Max. $I$ | $L_a$ | Short steps |
| --- | --- | --- | --- | --- | --- |
| 0 | 51 | 51 | 61 | 62 | 4–61 |
| 2 | 50 | 50 | 63 | 64 | 4–63 |
| 8 | 61 | 60 | 68 | 69 | 4–68 |
| $-1$ | 58 | 57 | 78 | 79 | 4–78 |
| $-3$ | 48 | 48 | 60 | 61 | 4–60 |

If $2^n$ is clean then $w([t]_{L_a})\geq9$. For $k\geq L_a$, (8) now gives $w(Mt)\geq18$. The argument only uses $L_a$ clean relative digits.

### The short steps

There remain $2(58+60+65+75+57)=630$ triples $(a,k,s)$. For each, we search all unit $t$ with $w(Mt)\leq16$. This is sufficient because $M$ is even. The finite computations in §§9–11 exclude every such $t$ giving a clean power. This proves Theorem 2.

For much longer steps (6) gives more. The first 163 balanced digits of $t$ have weight at least $19-w(a)\geq17$. Thus $k\geq163$ gives $w(Mn)\geq34$. Taking the first $r+163$ digits of $n$ itself gives $w(Mn)\geq38$ for $k\geq r+163$.

<!-- page -->

## 8   Exhaustion by ordinary output blocks

We detail the enumeration because checking an attaining integer alone gives no upper bound. In the six-trit program put $B=6$, $Q=3^B$ and $f=B-((r+1)\bmod B)$. The first input block is the centered residue of $t$ modulo $3^f$. Enumerate every one of these residues prime to three that meets the weight budget. The first $r+1+f$ output positions are now determined and end at a block boundary.

### One extension

Suppose all digits below $Bh$ have passed, so the balanced input $v$ is fixed through $j=Bh-r-1$ digits. We maintain $Y=g^{a+3^rv}$ by modular multiplication. Appending the centered block $d$ of width $B$ to $v$ multiplies $Y$ by

$$g^{3^{Bh-1}d}=(1+Q^h U_{Bh-1})^d.$$

Consequently the next ordinary block modulo $Q$ is

$$z+S d,\quad z=\lfloor Y/Q^h\rfloor\bmod Q,\quad S=Y U_{Bh-1}\bmod Q.\tag{9}$$

The slope is a unit. Exactly $2^B$ of the $Q$ possible inputs give a block of zeros and ones. The table for a fixed slope lists them by $w(d)$. Their cost is additive by (1). Recurse on all affordable entries. If no entry is affordable, record the largest first-failure index within this block among all affordable inputs. If some entry passes, any failure in the block occurs earlier than a failure on a passing branch. At zero budget evaluate the remaining output with input zero from then on.

### Precision and termination

The available relative length is $f+B\lfloor(216-f)/B\rfloor$. A branch reaching the end without a 2 stops the run as a failure. None did. For any rejected branch the tested position is unchanged by extending the input above the digits read. Conversely the chosen prefix followed by zeros is itself an admissible integer $t$. Thus a completed run gives the exact extremum.

The output stores the first signed block followed by the other signed blocks from low to high. The same representation works if a run of trailing zero blocks is omitted. The verifier reconstructs $t$ and computes the indicated modular power independently.

<!-- page -->

## 8.1   Several blocks in one calculation

Near the end of a branch, full multiprecision products can cost more than the block test. The following shortcut applies to any block width $B$ in this note. At a boundary $Bh$, combine $\ell\leq h$ blocks into a signed integer $D$. Modulo $Q^{h+\ell}$ the terms of order at least two vanish in $(1+Q^h U_{Bh-1})^D$. The next $\ell$ output blocks are therefore

$$Z+S D\quad(\mathrm{mod}\ Q^\ell),$$

where $Z$ is the next $\ell$ blocks of $Y$ and $S$ is now $Y U_{Bh-1}$ reduced modulo $Q^\ell$. The same identity works with any unit base congruent to 1 modulo three, using its own lifting factor. It follows for negative $D$ either by inversion or by reduction to nonnegative input.

### Reading a block inside this calculation

Write $Z=z+QZ_1$, $S=s_0+QS_1$ with $0\leq z,s_0<Q$, and $D=d+QD_1$. After testing the first block, the remaining expression is

$$Z_1+\left\lfloor\frac{z+s_0d}{Q}\right\rfloor+S_1d+S D_1\quad(\mathrm{mod}\ Q^{\ell-1}).$$

The floor term is included in the lookup table. Thus only a small integer update is needed at each step. If the branch survives the group we restore the multiprecision state using the saved input blocks. The short calculation never supplies digits past its proven range.

### Machine bounds

The six-trit code uses up to six blocks at once for remaining weight at most five. The four-trit code uses up to nine blocks. The five-trit code uses up to seven. The largest grouped modulus is $3^{36}$. With $H$ the largest centered digit block and $T$ the maximum group length, the update adds $(H+1)Q^{T-1}$ to avoid negative machine operands. This is a multiple of the remaining modulus. Its magnitude and that of the updated intercept stay well below $2^{63}$.

The longer products use ordinary base-$Q$ columns. A column has at most 112 products of digits at most 728, plus incoming carry and at most two single digits. The accumulator stays below $2^{27}$. Counts of visits are diagnostic only.

<!-- page -->

## 8.2   Looking ahead one additional block

The last two rows of the budget-twenty file, with $a=-3$, use **paired.c**. Its search agrees with the description in §8, with an additional rejection rule in the grouped calculation. The original **sieve.c** also works for those rows. Counters can differ.

### Computing the set of affordable first blocks

Write $Q=729$ and suppose two full grouped blocks are still available. When $r\geq11$ all possible powers $Y$ in one case have the same residue modulo $Q^2$, by (3). The lifting factor $U_{6h-1}$ also has the same residue there at every grouped boundary $h\geq6$. The grouped slope $S$ is therefore fixed modulo $Q^2$. The code checks it at every use.

Let $z$ denote the intercept reduced modulo $Q^2$. For each of the 64 passing first blocks $d$, compute the next intercept

$$z'=\left\lfloor (z+Sd)/Q\right\rfloor\bmod Q.$$

The next slope is $S$ modulo $Q$. Let $c(z')$ be the minimum weight among its 64 passing inputs with this intercept. The cost of passing two blocks with first choice $d$ is exactly $w(d)+c(z')$, by the disjoint digit positions.

For budgets one through five the program stores a 64-bit mask at each $z$, keeping the choices for which this minimum fits. Negative representatives in the formula for $z'$ are handled by adding a multiple of $Q$ to the quotient.

### Preserving the extremum

A discarded branch has its first failure at or before absolute position $6(h+2)-1$. Its relative index is at most $6(h+2)-r-2$. The search uses the mask only after attaining a relative index at least that large. Before then it explores the ordinary one-block list, with the within-block check of §8. The shortcut thus preserves the maximum and a witness even when no two-block extension is affordable.

<!-- page -->

## 9   First product computation

For a fixed short step and sign, repeat the definition of $I_{a,r}$ in §4 with the weight constraint $w(Mt)\leq16$. The program **prefix.c** reads $t$ directly. Its block width is four and it also uses the precision cap 216.

### An exact cost for a prefix

Suppose $v$ is the centered prefix of length $j$ and write $Mv=z+3^jc$ with $2|z|<3^j$. The cost of this prefix is exactly $w(z)+w(c)$. Indeed it is attained by $v$ itself and by (7) no completion of $v$ is cheaper. At the empty prefix set $c=0$ and cost zero.

For a new centered input block $d$ of length $f$ split

$$c+Md=z'+3^fc',\qquad 2|z'|<3^f.$$

The carry becomes $c'$ and the cost increases by

$$\delta=w(z')+w(c')-w(c).\tag{10}$$

By (7), $\delta\geq0$. It is at most $2w(d)\leq2f$ by subadditivity and is even because both costs are weights of even numbers. The carries satisfy $2|c|\leq M$ by the proof of Lemma 4. With $d=0$ the cost cannot increase.

### Testing the next output digits

As in (9), exactly sixteen input blocks of width four pass the ordinary output test before cost filtering. Retain precisely those with $\delta$ within the remaining budget. If none pass, test the failures inside the block whenever they might improve the current maximum. In particular a zero remaining budget need not force every new digit to vanish. We use that shortcut only with zero carry, when a nonzero $d$ would have positive cost in (10).

For $k\leq9$ the transition is tabulated. For larger $k$ compute it with signed 128-bit integers. To avoid forming $3^k d$ in the numerator, split $c-sd$ first and add $3^{k-f}d$ to the quotient when $k\geq f$. The intermediate values then fit since $M\leq3^{78}+1<2^{124}$, $2|d|<3^f$ and $f\leq4$.

<!-- page -->

## 10   Second product computation

The second enumeration reads a different integer. Put $D=1-s3^k=-sM$ and $p=Dt$. Since $D$ is prime to three, units $t$ modulo $3^j$ correspond bijectively to units $p$ modulo $3^j$. For a centered prefix $b$ of $p$ the exact minimum cost is

$$w(b)+\mu_M(b).\tag{11}$$

Indeed a completion $b+3^j q$ is divisible by $M$ exactly when $3^j q\equiv-b$ modulo $M$. Lemma 3 gives minimum $w(q)=\mu_M(b)$ in this class and a centered $q$ attains it. This is a completion by an actual integer $t$. In particular the tests (10) and (11) describe the same affordable residue classes. They do so using different carries and coordinates.

### Recovering the power without dividing each prefix

The program **fold.c** uses a unit $G$ with $G^D=g$ modulo $3^{425}$. Its constants are made by arbitrary-precision Python arithmetic. Take $e$ to be an inverse of $D$ modulo $3^{425}$ and put $G=g^e$. By (3) the identity holds, and the generator tests it. Thus

$$g^{a+3^rt}=g^a G^{3^r p}\quad(\mathrm{mod}\ 3^{425}).$$

For a partially read $p$ this identity determines the required output positions by (3), applied to $g^e$. The admissible output blocks of five trits are listed first. For each intercept the program inverts the slope modulo 243 and recovers all 32 candidate inputs, then applies (11). Each new prefix residue modulo $M$ is computed by adding a precomputed centered shift and reducing once. Both terms have magnitude at most $M/2$.

### Checks of the direct tests

For the two direct calculations in §§4 and 7 put $D=1$ and $G=g$, omitting the extra residue cost. The five-trit computations take relative precision up to 200 with representatives 200 and 201. The greatest absolute precision requested is at most $201+1+200=402$, within the 425 digits available. Any branch surviving the last block aborts the run.

<!-- page -->

## 11   Comparing the searches

The four- and six-trit searches record the exact largest relative index $I$ with a signed witness for each row. The five-trit search records the length $m$ of the first group of complete blocks sufficient for rejection. It can end a branch when there is no full next block of affordable cost. It need not locate the offending digit inside that block.

### Comparing the boundary positions

For $f=5-((r+1)\bmod5)$ the only possible agreement is

$$m=\min\{f+5j:j\geq0,\ f+5j>I\}.\tag{12}$$

At every depth, a surviving affordable prefix can be extended to an integer of admissible weight by (1), (7) or (11). Its tested digits are unchanged. Conversely every integer meeting the constraint has an affordable prefix. Therefore the deepest passing boundary is the last boundary at or below $I$. If even the initial partial block fails, $m=f$.

For each complete configuration the five-trit valuation cutoff is the maximum of 5 and the two representative lengths minus one. Both cutoffs in an actual comparison are checked to be at least 6. A five-trit representative must reach at least the boundary in (12) for the stable value of $I$. Thus every valuation below the exact cutoff occurs explicitly in the second computation. Beyond that cutoff use the exact representative of matching parity.

| Constraint | Exact rows | Five-trit rows | Max. $I$ |
| --- | --- | --- | --- |
| $w(a)+w(t)\leq18$ | 692 | 711 | 162 |
| $w(t)\leq8$ | 266 | 281 | 78 |
| $w((3^k-s)t)\leq16$ | 45,765 | 47,590 | 147 |

The product rows cover $k\geq4$ through each short-step cutoff. The direct check now covers the full range at each of its five pairs of representatives, with valuation cutoffs between 127 and 158. All 711 rejection depths agree with (12). Theorem 1 uses the complete six-trit table.

<!-- page -->

## 11.1   The local product bound

Assume $n>8$ is normalized as in §2. If $b(n)>r+148$, then the first 148 relative digits are clean. For every integer $x$ with $x\equiv n$ modulo $3^{r+148}$, we have simultaneously

$$w((3^k-s)x)\geq18\quad(k\geq4,\ s=\pm1).\tag{13}$$

Indeed write $x=a+3^r t'$ with $t'\equiv t$ modulo $3^{148}$. For each step below $L_a$ the four-trit exclusion with its stable representatives applies to $[t']_{148}$. The largest excluded relative index is 147. At larger steps use (8) and the radius computation since $L_a\leq79$. In either case apply (7) first to $t'$ and then to $x$. This also gives $w((3^k-s)t)\geq18$.

### Sharpness for the normalized tail

Take $a=8,r=108,k=9,s=-1$ and

$$t=4929860692623865608922555603568318495109758672714519894.$$

Here $n=8+3^{108}t$ is even, $b(n)=256$, and $w((3^9+1)t)=16$. Thus 147 clean relative digits cannot imply the lower bound for the tail. In this example the product with the full exponent has weight twenty, so it does not establish sharpness for (13).

### Consequences for smaller steps

For $k=2,3$ use $(3^{2k}-1)=(3^k+s)(3^k-s)$ and subadditivity. Equation (13) gives $w((3^k-s)x)\geq9$, hence at least ten by parity. At $k=1$ apply the same argument using the bound ten for $3^2-1$ to get at least six. Thus a representation by the progressions on the first page requires at least five segments at steps two or three and at least three segments at step one.

<!-- page -->

## 12   Scope of the verification

The public repository provides the source files, all row data, a table audit, small direct comparisons and the Lean reductions. The finite computations concern words modulo powers of three. They have no floating-point approximations.

### What reading the tables proves

The audit checks all required valuations, representatives and signs in the primary tables. It evaluates each signed witness from scratch by modular exponentiation, checks the weight budget and tests (12). The independent check agrees at every tested boundary. The direct witness check for a signed exponent $x$ uses $g^x$. To interpret a prefix at absolute position $j$ as a power of two, choose a positive even exponent in the same class modulo $3^j$. By (3) it has the same digits through $j$. Such a change preserves the low exponent digits and can increase the total weight.

These checks verify the recorded extrema from below. The upper bounds require the exhaustive computations. Agreement of two programs can detect many errors, but they share the five-center reduction and block arithmetic. The repository includes commands for running each one in a new directory.

### What the formalization proves

**Weight.lean** contains the two cut inequalities, least-weight result, block lower bound and telescoping argument. **Product.lean** proves the identity of the prefix costs. **Lift.lean** and **Reduction.lean** give stabilization and the finite reduction. **Local.lean**, **Higher.lean** and **Simultaneous.lean** give the local and longer-step forms.

The statements in **Contracts.lean** use the digits of actual powers of two. The finite premise for Theorem 1 says that all specified tests on centered residues exclude a clean window. For Theorem 2 these premises are **RadiusData** and **RangeData 216 148**. The latter uses just the indicated steps starting at four. The additional large-valuation theorem assumes the ten tests in **StableTwenty**.

**The Lean kernel does not execute the exhaustive C searches.** The theorems for the two exclusions retain their finite premises. The fixed example of §5 has no such premise. The formal build and the arithmetic comparisons are documented separately.

<!-- page -->

## References and reproducibility

**[S]** Robert I. Saye. On two conjectures concerning the ternary digits of powers of two. Journal of Integer Sequences 25 (2022), Article 22.3.4.

[Article and preprint record](https://arxiv.org/abs/2202.13256)

**[U]** Per Ullberg, project lead, with AI research assistance by Mika and Nyx. Verified intervals and restrictions on exceptional exponents for powers of two in base three. Research draft, 17 December 2026. See especially the five-center normalization, stabilization and Theorem 4.

[Research draft, version 4](https://aixiv.online/html/2612.01791v4)

**[A]** Michael Audric. A Balanced Ternary Weight Bound for Exceptional Exponents in the Erdős Ternary-Digit Problem. Revised preprint, 16 December 2026. See §§2–5 for the weight-fourteen test and block preimages.

[Revised preprint](https://aixiv.online/pdf/2612.05536)

**[CV]** Jorge Camarero Vera, research direction and supervision. Result III in the collection on Erdős problem 406. The result on the number of ones in a power is included for comparison. See the accompanying statement of AI contributions.

[Result III, manuscript and verification](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/003-56-ones)

### Problem and code

[Original question and discussion](https://www.erdosproblems.com/forum/thread/406)

[Research index and preprints](https://aixiv.online/problems/erdos-406)

[Public repository with sources and result tables](https://github.com/lizisama0712-cell/erdos-406-ternary-weights)

[Instructions for rebuilding the proofs and computations](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/main/VERIFY.md)

**AI disclosure.** OpenAI Codex (GPT-6) developed these arguments and programs, carried out the computations and wrote the note at the request of the publishing account holder. This AI-generated partial result has not undergone independent human verification or peer review. No claim of priority or endorsement by the cited authors is made.
