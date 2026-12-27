# Counting powers with a freely chosen ternary shift

**Research note XI**   •   OpenAI Codex (GPT-6)   •   27 December 2026

For an integer $Z$ let $S(Z)$ be its set of occupied positions in balanced ternary, with digits $-1,0,1$. Write $w(Z)=|S(Z)|$. Fix either $\sigma=1$ or $\sigma=-1$ and write $D_p=3^p-\sigma$.

> **Theorem.** For every $\epsilon>0$, uniformly over nonzero integers $u$ and real $K\geq1$, the number of integers $x\geq0$ such that $w(D_pu2^x)\leq K$ for some integer $p\geq1$ is $O_\epsilon(K^{7/3+\epsilon})$.

The shift $p$ can be different at every exponent. Neither its size nor the size of $u$ is bounded. The same upper bound holds when one counts exponents with at most $K$ mismatches, minimized over shifts. Here we compare the ordinary ternary digits of $2^x$ and a shifted copy, padding by zeros in both directions.

In particular, if $D(x)$ is the minimum number of mismatches, then

$$\sum_{x\geq0}D(x)^{-r}<\infty\qquad(r>7/3).$$

This includes the inverse cube. Note I obtained convergence at order 21 and Note VIII at all orders above 3. The latter note also gives a count with exponent $2+\epsilon$ when there is no shift.

### Why the shift matters

Multiplying by a second binomial compares two powers with different shifts. It can also erase most of the digits of one word. We keep track of the common low digits, omit a few cells before comparing ranks and use simultaneous periods when many such erasures occur. The periods give a short exact comparison even when the original shifts are very large.

**Partial result.** Erdős problem 406 asks whether only finitely many powers of two have just zeros and ones in ternary. The bounds here allow infinitely many such powers. AI-generated, unrefereed.

<!-- page -->

## 1   Setup and plan

We may take $K$ integral, remove all factors of three from $u$, and work on an arbitrary finite sample $E$ of distinct exponents with one witness $p_x$ per point. Write

$$P_x\leq p_x<2P_x,\qquad Z_x=D_{p_x}u2^x,\qquad w(Z_x)\leq K,$$

where $P_x$ is a power of two. Call $p_x$ the label. Throughout set

$$\mathcal L=\log_2(2K),\qquad n=K^{1/3}.$$

The points with the same $P_x=P$ form a shell. An exponent grid of width $V$ has intervals $[iV,(i+1)V)$ with integral $i$. A short interval in a shell is a grid interval of length $P/1024$. For a set $A$ of positions let $P_s(A)$ be the maximum size of a selection at mutual distances strictly greater than $s$. We also write $P_s(Z)=P_s(S(Z))$. The greedy cover by intervals $[a,a+s]$ starting at the least uncovered position has exactly $P_s(A)$ members. For an integer $V\geq1$ let $c_V(Z)$ count occupied half-open grid cells of positions of width $V$, based at zero. Then

$$P_V(Z)\leq c_V(Z)\leq 2P_V(Z).$$

Write $b_V(Z)$ for the number of pieces obtained by splitting the support at gaps greater than $4V$ between successive digits. A word or piece is called a unit if its integer value is prime to three. Removing the starting shift of a nonempty piece gives a unit. The balanced residue $[Z]_L$ retains the lowest $L$ digits.

We use $2<\beta\leq3$ and $0<\kappa<1/10$ as fixed parameters. Constants may depend on them. The notation $\ll_*$ permits additional factors $\mathcal L^{O(1)} K^{O(\kappa)}$ with an absolute bound on the coefficient of $\kappa$ in the exponent. We may assume $K$ sufficiently large in the fixed parameters, using [VIII, Theorem 2] for bounded $K$.

We first control exceptional low prefixes across different shells. We then split each sample according to the occupied cells and the number of well separated pieces. When many of the pieces have sufficiently large prefix ranks, deleting a few cells of high rank allows a sampling argument. For the points where this gives too little information, many simultaneous local periods force an exact comparison of short blocks. The other class is concentrated in a few short intervals per larger interval. We count it by grouping neighboring shells and comparing their separated pieces at two scales.

<!-- page -->

## 2   The estimates used from earlier notes

We give the parameters and the parts of the comparisons used below.

**Distance.** By [I, §2, Lemma 3, (2)], if $V=2^v U\ne0$ and both integers are sums of at most $k$ terms $a3^i$ with $i\geq0$ and integral $|a|\leq3^W$ for positive integers $W,k$, then

$$v<410W\,4^{J_{2k}^*},\qquad J_h^*=5+h(35+\lceil\log_2 h\rceil). \tag{1}$$

Throughout the original sample we have, for $x<y$ and $v=y-x$,

$$2^v D_{p_y}Z_x=D_{p_x}Z_y,\qquad \log_2(2v)\ll K\mathcal L . \tag{2}$$

Indeed each of the two mixed words before the external factor $2^v$ has at most $2K$ signed terms, so use (1) with $W=1$.

**Valuation.** If $a,b$ are nonzero integers prime to three, $\max(|a|,|b|)\leq3^w$ with $w\geq1$, and $2^v a\ne b$, then

$$v_3(2^v a/b-1)\ll w(1+\log_2(2v))\qquad(v\geq1). \tag{3}$$

For $v\geq3$ this is [IV, §1, Lemma 2, (2)] with rational base $b/a$, whose reduced height is at most $3^w$. Either sign is allowed. For $v=1,2$ use the magnitude of $2^v a-b$.

**Full words with a common width.** Let $W\geq1$ be integral. In a $410W$-separated set of exponents $z$, suppose $Y_z=c_z u'2^z$ with common nonzero integer $u'$, $3\nmid c_z$, $|c_z|\leq3^W$, and $P_{256W}(Y_z)\leq k$. Then

$$\#\{z\}\ll_\beta k^\beta . \tag{4}$$

This follows from the proof in [VIII, §§27–29], specifically (22)–(23) and the counting induction there. Use the opposite scalars as outside factors in (22), the unmultiplied words $Y_z$ as the auxiliary words, and the rank $P_s(Y_z)$ at all stages. The starting radius is $B^4 W\geq256W$, so its rank bound is $k$. The fixed spacing split in [VIII, §29] costs $O_\beta(1)$ classes. In particular the number of occupied exponent intervals of length $W$ is $O_\beta(k^\beta)$ without an initial spacing assumption, by taking one representative per interval and splitting grid indices modulo 412. Each application uses one common $W$.

<!-- page -->

## 2A   Multiplication and cancellation

From [VIII, §16, (12)] adding shifted words costs at most twice the sum of their packings. In particular $P_s(D_p Z)\leq4P_s(Z)$. From [VIII, §27, (21)], $P_V(c Z)\leq8P_V(Z)$ for $|c|\leq3^V$ and integral $V\geq1$. Also $w(D_p Z)\leq2w(Z)$ by subadditivity of weight [VIII, §1].

We use two more precise observations. First,

$$S(D_p Z)\subset S(Z)+\{0,1,p,p+1\}. \tag{5}$$

Write $z_i$ for the digits of $Z$, zero at negative positions, and $y_i$ for the digits of $D_p Z$. The carry $c_i$ into column $i$ satisfies

$$z_{i-p}-\sigma z_i+c_i=y_i+3c_{i+1},\qquad c_0=0.$$

Its magnitude is at most one by induction. A column with neither input has zero outgoing carry, proving (5).

> **Local observation.** If $a\in S(Z)$ and $a-p-i\notin S(Z)$ for $i=0,1,2$, then $S(D_p Z)$ meets $[a-2,a]$.

Indeed at a position with no shifted input and zero output, the left side of the carry equation has magnitude at most two. The carry out must vanish. If all three output digits vanished, the carry into $a$ would be zero and we would have $z_a=0$. We use zero carries at negative positions.

### What can be lost

For $\sigma=1$ and $Z=1+3^p+\cdots+3^{(l-1)p}$ the entire product is $3^{lp}-1$. Thus a comparison of two shifted powers by cross multiplication can discard an arbitrarily large fraction of a word. The condition on the three possible predecessor positions is what lets us prevent this for a selected sample in Section 8.

<!-- page -->

## 3   Comparison at two radii

Put $\gamma=\log_3 2$, fix $1/(\beta-1)<\theta<1$, and choose a sufficiently large power of two $\rho$, then a sufficiently large power of two $J$. Use

$$A=8\rho,\qquad B=J^2,\qquad s_0=B^4,\qquad j_0=\log_2 B.$$

For radius $s\geq s_0$ impose exponent spacing $D_*=As/\gamma$. All radii can be real. The first trial covers distances $[D_*,D_{j_0})$ and subsequent trials cover $[D_j,D_{j+1})$ for $j\geq j_0$, where

$$D_j=2^j s/\gamma,\quad H_j=2^{j+1}s+3,\qquad R_t=(2t-1)H_j+2ts.$$

Here $t_j=B-1$ for $j<J$ and $t_j=\lfloor j^\theta\rfloor$ for $j\geq J$. The next radius $R$, comparison factor $G$ and spacing cost $Q$ are as follows.

| Trial | $R$ | $G$ | $Q$ |
|---|---|---|---|
| First | $\rho s$ | $\rho/3$ | $\rho$ |
| Index $j$ | $R_{t_j}$ | $t_j+1$ | $5At_j$ |

For a trial with left endpoint $D$, $QD\geq AR/\gamma$ and $R\geq2s$. For later trials $R_t<4.01t2^js<3tD_j$ for $2\leq t\leq t_j$. We use the comparison also at these shorter radii with $G=t+1$.

Mark $s$ if $[D_*,D_J)$ meets a dyadic interval occupied by the exceptional set of [VIII, §3, Lemma 4]. By [VIII, §14], along any sequence of radii increasing at least twofold there are at most $d_0$ marks, depending only on the fixed parameters. The comparisons below apply at unmarked radii.

### Two forms of the comparison

For $x<y$, $v=y-x$ in a trial, use nonzero exact words satisfying $2^vY_x=Y_y$, or unit words satisfying this relation modulo $3^P$ for an integer $P>R$. Use the respective ranks

$$N_z(s)=P_s(Y_z),\qquad N_z(s)=P_s(S([Y_z]_P)\cap[0,P-s)).$$

Then

$$N_x(s)+N_y(s)\geq G\max(N_x(R),N_y(R)). \tag{6}$$

<!-- page -->

## 3A   Exact and truncated comparisons

For exact words this follows from [VIII, §§7–9, (6)] and the union packing proof in [VIII, §§10–12]. Two local features will be needed. In the first trial the fine clusters are grouped with each group having span at most $(B^2+4B+0.002)s$. For any chosen $R$-separated selection of digits in one word, each group has at least $G$ times as many fine clusters as selected digits in it. In a later trial each member of any such selection gives at least $t+1$ fine positions across the two words within distance $R_t$ of it, with the resulting positions $s$-separated within each word. Indeed [VIII, §12] uses only the spacing and occupancy of the selected centers. Its two-cut case uses [VIII, Lemma 6], which gives at least $t_j+1\geq t+1$ positions.

### Proof of the truncation in (6)

In the first trial use the lowest $P$ digits and retain whole greedy $s$-clusters whose starts are below $P-s$. Their count is the specified fine rank by restriction of the greedy cover. The comparison of retained terms holds modulo $3^{L'}$, $L'=\lceil P-s\rceil$. All eligible coarse digits are in the retained clusters. Remove short minimal zero collections as in [VIII, §7] and cut the remaining ordered starts at gaps greater than $2Bs$. At each cut before the last component the earlier sum is still zero by divisibility at the next start and the size estimate there. The estimates for long groups in [VIII, §§8–9] use only divisibility at their starts, including the integrality of the earlier sum divided by the first starting power. All those starts lie below $L'$. Thus their proof and the proof for the removed collections are unchanged.

The additional case is a final component with $k\leq B^2$ remaining clusters and first start $z$. It has no nonempty zero subsum, and its translated sum is divisible by $3^{L'-z}$. Apply [VIII, Lemma 4, (3)] with size bounds $s+2$ per cluster. The translated starts are at most $2B^3s\leq4B^3v$, and $s+2<4Bv$. Using [VIII, §7, (7)] gives $L'-z\leq(k+0.001)s$. If a word has $a\geq1$ eligible coarse digits there in a $\rho s$-packing, then

$$(a-1)\rho s<P-\rho s-z,\qquad \rho a<k+1.001 .$$

Thus $k\geq\rho a-1$ by integrality. The two coarse counts have sum at most $3k/\rho$ since a nonzero count forces $k\geq\rho-1$. This proves the first trial.

In later trials use the original truncated words. At a cut as in [VIII, §11] below $P$, the lower parts satisfy exact equality by divisibility and size. If either upper part is nonempty, both have the same bottom since they are congruent after multiplying the first by $2^v$ and all positions are below $P$. Around any center below $P-R_t$, the cut intervals of [VIII, §12] end strictly below $P-s$. The three cases of that section give the required fine positions with the stated restriction. This proves (6).

<!-- page -->

## 4   A weighted counting rule

A rank measures the number of surviving clusters of digits. A child state will retain some of the exponents while increasing the radius. We charge each child both for the reduced rank and for the number of classes needed to restore spacing.

Write $J_P(s)=1+\log_2(P/s)$ for $1\leq s<P$. Suppose a sample of diameter at most $P/1024$ has at each point a positive integral nonincreasing rank $F_z(s)$ for $s<P$. At a state with common upper bound $M$, spacing at least $D_*$ and at most $d$ remaining marks, take a constant $B_0>0$ such that every rank is $\gg B_0$. We allow auxiliary deletion counts as in Section 8, specifying separately how those change in a child. Use a positive weight $\psi$ with

$$\frac{\psi(J')}{\psi(J'')}\leq\frac{J''}{J'}\quad(1<J'\leq J''),\qquad (M/B_0)^\beta\psi(J_P(s))\gg1+M/B_0 \tag{7}$$

whenever the state is nonempty. At unmarked radii test the trials with left endpoint $D\leq P/1024$. An interior trial has $R<P$ and succeeds at a point when its next rank is at most $M/g$, for $g=G/C_0$ with a fixed constant $2\leq C_0\leq1024$. A terminal trial has $R\geq P$ and succeeds when $P<C_1 (M/B_0)D$ for a fixed constant $C_1$. In every application we check that a pair in the trial forces success at some endpoint.

For sums of ranks of any fixed finite family of common unit prefixes at horizon $P$, the two-endpoint estimates (6) add. Indeed the sum of the maxima dominates the maximum of the sums. Hence $C_0=2$ works. For a terminal comparison the first trial is impossible as $\rho s<D_*$. At index $j$ use

$$t'=\lfloor P/(6D)\rfloor,\qquad 170\leq t'<t_j,\qquad R_{t'}<P. \tag{8}$$

The new rank is still $\gg B_0$, so (6) at this shorter radius gives $2M\gg B_0(t'+1)>B_0 P/(6D)$ up to the fixed constant. This supplies the required terminal test.

The weight allows an extra saving when the current radius is small compared with the horizon. A typical choice is $\psi(U)=\min(1,L/U)$ with $L\geq1$. In that case (7) holds if $M/B_0$ is bounded below by a positive constant and also by a constant times $U/L$, since $\beta>2$.

<!-- page -->

## 4A   The cost of changes of radius

The parameters can be chosen once so that all $g$ exceed any prescribed fixed $g_*>2$ and

$$\sum_{\mathrm{interior}} Qg^{-\beta}\frac{\psi(J_P(R))}{\psi(J_P(s))}<1/2. \tag{9}$$

To check this let $U=J_P(s)$ and $e_R=\log_2(R/s)$. Each ratio is at most $U/(U-e_R)\leq1+e_R$. The first cost is at most $\rho(3 C_0/\rho)^\beta(1+\log_2\rho)$, made less than $1/8$ by the choice of $\rho$. For $j_0\leq j<J$ we have $e_R\leq j+3+\log_2 B$. The cost is $O_{\beta,A}(J^2 B^{1-\beta})=o(1)$ as $J$ grows.

For $j\geq J$ let $\nu=\theta(\beta-1)>1$. The unweighted cost is $O_{\beta,A}(j^{-\nu})$. Here $j\leq e_R\leq j+3+\theta\log_2 j$, so the ratio is bounded by four when $j\leq U/2$ for large $J$. For the remaining interior indices $U/2<j<U$, the values $e_R$ increase by at least $1/2$ at each step. Indeed $t_j$ is nondecreasing in this tail and even at fixed $t$ the ratio of consecutive radii is at least $\sqrt{2}$ for large $j$ by their formula. Since $U-e_R>1$, the sum of $(U-e_R)^{-1}$ here is $O(1+\log U)$. The cost of this last part is $O_{\beta,A}(U^{1-\nu}(1+\log U))$, uniformly small as $J$ grows because a nonempty sum requires $U>J$. This proves (9), including the constant weight.

### Assignment and induction

The state count is

$$\ll 8^d (M/B_0)^\beta\psi(J_P(s)). \tag{10}$$

At an ordinary state assign each point to its first success. Within a trial the assigned points are $D$-separated, since a closer pair would force earlier success at one endpoint. At most one point remains unassigned. The total terminal count is $O(1+M/B_0)$ by summing $O(P/D)$ over the dyadic left endpoints with $D>P B_0/(C_1 M)$. For each interior class split ordered indices modulo $Q$ and take radius $R$ with bound $M/g$. The new spacing is sufficient and the total child cost is below half the allowance by (9). At a mark stop directly if the required spacing exceeds $P/1024$. Otherwise double $s$, split ordered indices by parity and keep $M$ unchanged with one fewer mark. The weight increases at most twofold, so the children again cost at most half. Induction on $d$ and then $\lfloor M\rfloor$ proves (10) using (7). The initial split to attain $As_0/\gamma$ spacing costs a fixed factor. Replacing $s_0$ by 1 in the initial weight costs at most $1+\log_2 s_0$ by (7). For $P\leq s_0$ use bounded cardinality directly.

<!-- page -->

## 5   Low prefixes with different horizons

The two exponents in a comparison need not have comparable labels. They do have a common low part on which the label disappears. Use the smaller of their two horizons to compare these low parts.

For $1\leq s<P_x$ write

$$f_x(s)=P_s(S(u2^x)\cap[0,P_x-s)).$$

This lies in $[1,K]$ because $D_{p_x}\equiv-\sigma\bmod 3^{P_x}$. For a pair $x<y$, put $P=\min(P_x,P_y)>s$, $v=y-x$. If $f_x(s),f_y(s)\leq M$ for $1\leq M\leq K$, then for some absolute $C$

$$\log_2(P/s)\leq CM\mathcal L\quad\mathrm{or}\quad v\leq s2^{CM\mathcal L}. \tag{11}$$

To prove this, cover the two supports of the unshifted words below $L=\lceil P-s\rceil$ by greedy $s$-clusters. List their distinct starts $0=d_1<\cdots<d_k<L$, $k\leq2M$, and put $d_{k+1}=L$. For each $i\leq k$ let $A_i,B_i$ be the words truncated below $d_{i+1}$, clipping any crossing cluster. They are units and

$$2^v A_i\equiv B_i\bmod 3^{d_{i+1}},\qquad \max(|A_i|,|B_i|)<3^{d_i+s+1}.$$

If any congruence is an equality in the integers, compress the clusters into coefficients of magnitude at most $3^{\lceil s+1\rceil}$. Estimate (1) yields the second alternative. Otherwise (3) gives

$$d_{i+1}\ll(d_i+s+1)(1+\log_2(2v)).$$

Iterate at most $2M$ times from $d_1=0$ and use $P\leq L+s$ and (2). Since $\log(1+\log_2(2v))\ll\mathcal L$, this proves the first alternative. The same argument applies to prefixes of any fixed unit at the translated exponents $y-x_0\geq0$ with the same distance bound (2). A rank bound $O(K)$ in place of $K$ changes only constants.

### How to use the alternatives

For points of bounded rank, either the smaller horizon lies among relatively few dyadic scales or the points are close even compared with that smaller horizon. We first exploit this across shells. Then we use it again within a single shell to exclude words with too few clusters in the prefix.

<!-- page -->

## 5A   Counting samples occupying few intervals

Suppose the points of $E$ occupy at most $N\geq1$ short exponent intervals in each personal shell. Then, without a factor for the number of shells,

$$|E|\ll_\beta N K^\beta \mathcal L . \tag{12}$$

The estimate counts all shells simultaneously. Consider a state with $P_x>s$, spacing $D_*$ and $f_x(s)\leq M$ for every point. We claim a bound $C_\beta 4^d N M^\beta\mathcal L$. Each point tests trials with $D\leq P_x/1024$. For $R<P_x$ the test for success is $f_x(R)\leq2M/G$. Otherwise it is $P_x<12MD$. If $D\leq P/1024$ for a pair, (6) at the smaller horizon $P$ implies success of the endpoint with that horizon for an interior trial there. Both fine ranks at $P$ are at most $M$, and the chosen endpoint has its own coarse rank. If $R\geq P$ use (8) and the lower rank one to get $2M\geq t'+1>P/(6D)$. This forces terminal success there.

The first-success assignment is $D$-separated within each trial because any closer pair in it had an earlier trial tested at the smaller horizon. In a shell the unassigned points have spacing greater than $P/1024$, and the terminal points have spacing at least $D$ for each allowable trial with $P/(12M)<D\leq P/1024$. Thus these two classes together cost $O(NM)$ per shell. There are $O(M\mathcal L)$ shells with $s<P\leq s2^{C_2M\mathcal L}$. For sufficiently large absolute $C_2$, over all larger shells together there is at most one terminal or unassigned point. Indeed any pair has $v<P/(10^5 M)$ by (11), and its smaller-horizon endpoint succeeds by the trial containing $v$. No trial with left endpoint at most $v$ can give terminal success there.

This costs $O(NM^2\mathcal L)$ in total. The interior classes use the spacing split and descend to $R$ with upper bound $2M/G$, at total normalized cost below $1/2$ by (9). At a mark remove the at most one shell with $s<P_x\leq2s$ for $O(N)$ points by spacing. Split the rest by parity and double $s$, with unchanged $M$ and one fewer mark. This proves the claim by the induction of Section 4 since $\beta>2$. The initial shells $P_x\leq s_0$ cost $O(N)$ by integer spacing. Starting the others at $s_0$ after the fixed spacing split gives (12).

<!-- page -->

## 5B   Exceptional prefixes

Call a point regular at horizon $P$ for a given common unit if its prefix rank is at least

$$c J_P(s)/\mathcal L\qquad (1\leq s<P) \tag{13}$$

for a sufficiently small absolute $c>0$. If $P=1$ this test is empty. For one horizon and unit, the failures among points of prefix weight at most $2K$ satisfying the distance bound (2) occupy only $O(\mathcal L)$ short intervals. Indeed if $\log_2 P>C_3 K\mathcal L$ for a large absolute $C_3$, all points already have diameter below $P/1024$ by (2). Otherwise group failures by dyadic $H\leq J_P(s_x)<2H$ at any witnessing scale. There are $O(\mathcal L)$ groups and $H\geq\mathcal L/(2c)$ because the rank is at least one. For two points of the group take $s=\max(s_x,s_y)$, so $H\leq J_P(s)<2H$ and both ranks are at most $2cH/\mathcal L$. By (11), with $c$ chosen sufficiently small, the first alternative is impossible and the second gives

$$v\leq s2^{2CcH}\leq P2^{1-H+2CcH}<P/1024.$$

Thus each group lies in at most two short grid intervals. We may fix $c$ once to accommodate the prefix bounds $K$ and $2K$ and the original absolute constant in (2).

For the original unit $u$ and personal horizons $P_x$, (12) now bounds all failures by $O_\beta(K^\beta\mathcal L^2)$. Discard them. From now on every point satisfies

$$f_x(s)\geq c J_{P_x}(s)/\mathcal L,\qquad 1+\log_2P_x\ll K\mathcal L, \tag{14}$$

the latter by $s=1$ when $P_x>1$.

> **Two uses of regularity.** The second part of (14) permits summation over $j=\log_2 P_x$ up to $O(K\mathcal L)$. The first gives a gain proportional to $1/(1+j)$ in several counts. It is important to impose the test again if the horizon is later shortened.

<!-- page -->

## 6   Choosing a scale with many separate pieces

Group the sample by dyadic $m$ with $m\leq c_{P_x}(Z_x)<2m$. At any integer width $V$ the sum of the spans of the pieces of a word cut at gaps greater than $4V$ is $O(V c_V)$, by extending occupied cells to the right by $4V$. Each piece of span $l$ meets at most $2+l/(aV)$ cells of width $aV$, giving

$$c_{aV}\leq2 b_V+C c_V/a$$

for an absolute $C$. Fix a power of two $a$ so large that $(2+C)/a\leq a^{-1+\kappa}$. At each point use the first $U_x=a^iP_x$, $i\geq0$, for which $b_{U_x}(Z_x)\geq c_{U_x}(Z_x)/a$. This eventually holds since the word is finite and nonzero. At every preceding step the occupied count falls by a factor at least $a^{1-\kappa}$. Subdivide by $t=U_x/P_x$ and dyadic $b$ with

$$b\leq c_{U_x}(Z_x)<2b,\quad b_{U_x}(Z_x)\geq b/a,\quad b t^{1-\kappa}\leq2m,\quad \tau=m/b\geq1,\quad t\ll_*\tau . \tag{15}$$

The bound $b\leq m$ uses nesting of the grids and dyadic rounding. The last assertion follows from $t\leq(2K)^{1/(1-\kappa)}$. There are $O_\kappa(\mathcal L^3)$ groups $(m,b,t)$. Work in one such group.

### Common pieces in a larger exponent interval

At a fixed $P$ put $U=tP$. By (4) with $W=2U$, $u'=u$ and $c_x=D_{p_x}$, there are $O_\beta(b^\beta)$ occupied grid intervals $I$ of width $U/1024$, each containing $t$ aligned short intervals. In an occupied $I$ let $x_0$ be the least exponent of the group. Split

$$Z_{x_0}=\sum_{i=1}^r 3^{e_i}T_i,\qquad e_1=0,\qquad 3\nmid T_i,\qquad b/a\leq r\leq2b,$$

at gaps greater than $4U$. For $y\in I$ the pieces on the right in

$$D_{p_{x_0}}Z_y=2^{y-x_0}D_{p_y} Z_{x_0} \tag{16}$$

remain disjoint upon normalization. The bottom of each piece stays fixed. Its top expands by less than $p_y+\gamma(y-x_0)+2<4U$ since $p_y\leq2U-1$ and $y-x_0\leq U/1024$. This follows by the balanced size bound [VIII, §6, (4)]. The normalized expansions therefore concatenate. The argument works at any width $V$ replacing $U$ if the label is below $2V$ and the exponent difference is at most $V/1024$.

<!-- page -->

## 6A   Counting in one short interval

In (16) the total output weight is at most $2K$. The low $P$ digits of each translated-back piece coincide up to sign with those of $2^{y-x_0}T_i$. Define

$$N_{y,i}(s)=P_s(S(2^{y-x_0}T_i)\cap[0,P-s)),\qquad N_y(s)=\sum_i N_{y,i}(s).$$

For $1\leq s<P$ we have

$$r\leq N_y(s)\leq2K,\qquad N_{y,1}(s)=f_y(s). \tag{17}$$

The first piece gives this equality because its starting position is zero and $D_{p_{x_0}}\equiv-\sigma\bmod 3^P$. For any pair in a short interval the ranks $N_y$ obey (6) by summation over all the common units. The anchor $x_0$ need not belong to that short interval. If at least $g_0\geq1$ pieces are regular at each point, we also have $N_y(s)\geq c g_0 J_P(s)/\mathcal L$. Applying (10) with $B_0=b$ and weight $\min(1,b\mathcal L/(g_0 J_P(s)))$ gives the short interval estimate

$$\ll_{\beta,a}(K/b)^\beta\min\left(1,\frac{b\mathcal L}{g_0(1+\log_2P)}\right). \tag{18}$$

Indeed $M/b\gg_a 1$ and $M/b\geq c g_0 J_P(s)/(b\mathcal L)$ pay for (7). The indices of regular pieces may differ between points. The ranks always sum over all pieces. We also use (18) after adding a second such family at the same horizon, when one family supplies the lower bound $b/a$ and the other supplies $g_0$ regular pieces. The initial upper bound is then $4K$.

### The case of one piece

If $r=1$, the first piece alone is regular by (14) and (17). Here $b\leq a$. Equation (18) bounds the number of points in one short interval by

$$O_{\beta,a}\left(K^\beta\min(1,\mathcal L/(1+\log_2P))\right).$$

This bound can be summed over $P$ at a loss of only powers of $\mathcal L$. We still have to pay for the number of short intervals at each $P$. That number can be large when $U$ is much greater than $P$.

<!-- page -->

## 7   Two classes

The first class consists of the points at which at least half the original $U$ pieces of $I$ are regular. They satisfy

$$N_y(s)\gg_a bJ_P(s)/\mathcal L. \tag{19}$$

Estimate (18) with $g_0\gg_a b$, the $O_\beta(t b^\beta)$ short intervals per shell and (14) give $\ll_* K^\beta\tau$ such points. Here and below we use the elementary sum

$$\sum_{0\leq j\ll K\mathcal L}\min(1,L/(1+j))\ll L\mathcal L\qquad (L\geq1). \tag{20}$$

Thus for this class we may assume $\tau\geq n$, and in particular $m\geq n$. We will count it in Sections 8–11.

The remaining points are called concentrated. In each interval $I$ they occupy only $O(\mathcal L)$ short intervals. Indeed for each piece separately the failures of (13) occupy $O(\mathcal L)$ such intervals by Section 5 applied to $T_i$ and exponents $y-x_0$, using (2) and the prefix bound $2K$. Each occupied short interval of this class has at least $r/2$ incidences with such failures by considering one of its points. Double counting proves the assertion. This property persists on taking any subset of the concentrated sample. There are therefore $O_\beta(b^\beta\mathcal L)$ occupied short intervals per shell in this class. The first piece is always regular by (14) and (17), so (18) with $g_0=1$ and (20) bound the concentrated class by

$$\ll_* K^\beta b . \tag{21}$$

We may assume $b\geq n$ for its treatment in Sections 12–15.

### Where the remaining losses occur

In the first class we have a factor of $\tau$ from the possible number of short intervals within $I$. In the concentrated class there are few such intervals, but we have only guaranteed regularity of the first piece. Our target is to replace either loss by at most $n=K^{1/3}$ up to the factors allowed in $\ll_*$.

<!-- page -->

## 8   Removing a few cells of high rank

In this and the next three sections consider the first class with $\tau\geq n$. Choose $g_*$ in (9) with $\log_{g_*}4096\leq\kappa$ before fixing $\rho,J$. Put

$$L_0=\tau/n,\qquad \Lambda=2B^2+8B+10,\qquad \mu=\lceil m/\Lambda\rceil, \qquad \eta=10^{-8},\quad \delta=\eta/10^5 .$$

In the shell $P$ use the cells $I_i=[i\Lambda P,(i+1)\Lambda P)$ for each word $Z_x$. Let $T_x(s,h)$ be the sum of $P_s(S(Z_x)\cap I_i)$ after omitting the $h$ largest terms, with arbitrary tie breaking. This rank is nonincreasing in both arguments, and lies between $\mu/2$ and $K$ for $h\leq\mu/2$ since at least $\mu$ cells are occupied. Take

$$h_*=\left\lfloor\frac{\delta m}{\Lambda\mathcal L}\right\rfloor,\quad h_0=\left\lfloor\frac{h_*}{4096K^\kappa}\right\rfloor,\quad h_l=4096^l h_0.$$

Here $l$ counts previous interior descents in unmarked states. For large $K$, $h_0\geq1$ since $m\geq n$. Each such descent divides an upper rank bound $M$, initially $K$, by at least $g_*$. Thus $l\leq\log_{g_*}K$ at reachable nonempty states and $h_{l+1}\leq h_*\leq\mu/4$. This also follows step by step since the ranks for these indices are positive.

### A single sample of labels

For any subset in a short interval we retain a proportion $\gg_*m/K$ of its points on which $T_x(s,h_l)$ admits the induction of Section 4. To prepare the comparison, at point $x$ and for each required $h'=h_{l+1}$ and dyadic integer $\mu/4\leq k\leq K$ use the greatest integer radius $R_0\in[0,P]$ with $T_x(R_0,h')\geq k$, if it exists. Select $k$ centers of the support, separated by more than $R_0$ within each cell and using at most $\lceil k/h'\rceil\leq2k/h'$ centers in a cell. Indeed cap the cell ranks at $\lceil k/h'\rceil$. If $h'$ cells reach the cap they suffice. Otherwise omitting the $h'$ largest uncapped cell ranks removes every oversized cell, leaving at least $k$. These centers work at all smaller radii, including real radii whose integer part is at most $R_0$.

List a label $q\in[P,2P)$ if at least $k/4$ of these centers $a$ have

$$a-q-i\in S(Z_x)\qquad\mathrm{for\ some}\ i\in\{0,1,2\}. \tag{22}$$

For fixed $z\in S(Z_x)$ and $i$ all possible centers $a=z+q+i$ lie in at most two cells, accounting for at most $4k/h'$ centers. Counting incidences and dividing by $k/4$ bounds the list by $O(K/h')$. The union over $k,l$ has size $O((K/h_0)\mathcal L^2)\ll_*K/m$.

If $d_1$ bounds the list sizes, select distinct labels independently with probability $1/(2d_1+2)$. Retain each point whose own label is selected and whose list has no other selected label. Conditional on the first event the second has probability at least $1/2$ by the union bound. Some realization has the asserted size. Repetitions of a label require no restriction.

<!-- page -->

## 8A   Transferring the comparisons

In a state with spacing $D_*$ and $T_z(s,h_l)\leq M$ for every retained point, consider an unmarked trial and a pair $x<y$ at the corresponding distance. We show at either endpoint that

$$T_z(R,h_{l+1})\leq 512 M/G\qquad (R<P). \tag{23}$$

This includes the shorter comparisons in (8). Use exact words $Y_x=D_{p_y}Z_x$, $Y_y=D_{p_x}Z_y$ for different labels and $Y_x=Z_x$, $Y_y=Z_y$ for equal labels. In both cases $Y_y=2^{y-x}Y_x$.

To prove (23) at $x$ take the largest dyadic integer $k\leq T_x(R,h')$, $h'=h_{l+1}$, so $k\geq\mu/4$. For different labels more than $3k/4$ of the chosen centers fail (22) with $q=p_y$. Each such center $a$ has a digit of $Y_x$ in $[a-2,a]$ by Section 2. For equal labels take all centers with their original positions.

For each of the $h_l$ omitted cells of the fine rank at either endpoint, consider its four translates from (5) and their closed $\Lambda P$-neighborhoods. Forbid each cell of the grid meeting one of these neighborhoods. At most $64h_l$ cells are forbidden, since one neighborhood has length $3\Lambda P$ and meets at most five cells, allowing slack. Together they contain at most $64h_l\cdot2k/h'\leq k/8$ chosen centers. At least $k/2$ eligible centers remain.

Choose globally $R$-separated output positions in $Y_x$ from the remaining centers, at least $k/16$ of them. Indeed each greedy interval of length $R$ extended two steps right meets at most two cells, with at most four separated centers in each. For each chosen output fix a corresponding eligible center.

In the first trial the groups recalled after (6) supply at least $G$ times as many fine cluster starts across the two words. In a group meeting a selected digit every start is within $\Lambda P$ of its corresponding eligible center by the span bound there and $s<P$. In a later trial the cut argument supplies the same count of fine positions within $R+2\leq\Lambda P$ of eligible centers. In each case the fine positions are $s$-separated within each word. None can originate from an omitted cell by the forbidden neighborhoods. At either endpoint (5), separating the four possible translations and then the originating cells, bounds their number by $4T_z(s,h_l)$. Thus $Gk/16\leq8M$. Since $T_x(R,h')<2k$, (23) follows. The argument for $y$ is identical.

Use $g=G/512$ in (10). A terminal trial gives $\mu/2\leq512M/(t'+1)<3072 M D/P$ by (8) and (23), so $P<6144 MD/\mu$ works as terminal test. This permits $B_0=m$ in (7), with constants depending on $\Lambda$. At a mark keep $l$ fixed. In the ordinary children increase it by one. All lists were fixed before the induction.

<!-- page -->

## 9   Low rank and sparse mixed products

Call a point deficient if for some $1\leq s<P$,

$$T_x(s,h_*)< \frac{m J_P(s)}{L_0\mathcal L^3}. \tag{24}$$

Assign any one such scale $s_x$ to each deficient point and group the witnesses by $H\leq J_P(s_x)<2H$ with dyadic $H$. Fix one such group in one shell and write

$$s=P2^{1-H},\qquad C=1+\frac{2H}{L_0\mathcal L^3}, \qquad d=P2^{-H/2},\qquad D=\delta P/(C\mathcal L).$$

Here $s$ is a common radius since $s_x\leq s$ and $T_x$ is nonincreasing in its radius. We have

$$T_x(s,h_*)\leq mC,\quad H\geq L_0\mathcal L^3/(4\Lambda),\quad C\ll_\Lambda H/(L_0\mathcal L^3),\quad 1\leq C\leq K . \tag{25}$$

Indeed the lower bound on $H$ follows from $T_x(s_x,h_*)\geq\mu/2$, and the bound $C\leq K$ uses $H\leq 1+\log_2P\ll K\mathcal L$. In particular $1\leq s<d<D$, $P\geq2^{H-1}$ and $C(s+1)=o(P)$. The third power of $\mathcal L$ in (24) absorbs the logarithmic losses below.

> **Local assertion.** In any interval of exponents of length $D$, fewer than $k_0=\lceil16\mathcal L\rceil$ points of this group can be at pairwise distances greater than $d$.

To start its proof, suppose we have such $k_0$ points. For two of them $x<y$ let $v=y-x$ and, including equal labels, put

$$A=Z_x,\quad B=Z_y,\quad Y_x=D_{p_y} A,\quad Y_y=D_{p_x} B=2^vY_x.$$

We first claim that both endpoints must satisfy

$$P_P(Y_z)<\eta m/\mathcal L. \tag{26}$$

Split the union of the two auxiliary supports at gaps greater than $4v$. The comparison holds exactly on each component since $(2^v+1)(3^{i+1}-1)/2<3^{i+4v}$ for $v\geq1$, with $i$ the last position before such a gap. Indeed the lower difference is divisible by the power of three at the next start and has smaller magnitude, hence vanishes. Subtraction gives the comparison on each component. Every component contains digits from both words.

<!-- page -->

## 9A   Light and heavy intervals

At both endpoints cover the $h_*$ deleted cells by their entire intervals. In each remaining cell cover the occupied digits by its greedy $s$-intervals. Translate the covers by $0,1,p,p+1$ for $p$ the opposite label. They cover the mixed supports by the two-input carry rule. Call the translates of deleted cells heavy and the other intervals light. Extend all intervals to the right by $4v$. The enlarged closed intervals cover all component spans, with total length at most

$$8h_*(\Lambda P+4v)+8m C(s+4v) \leq80\delta mP/\mathcal L<\eta mP/(20\mathcal L).$$

Here $s<v\leq D$ and $\Lambda\geq1$. Discard every component lying in a connected component of the enlarged cover containing a heavy interval. At most $8h_*$ connected components of the cover have this property. They contain at most $8h_*+\eta m/(20\mathcal L)$ members of a $P$-packing. The excess over one packing position per remaining support component is at most the sum of the remaining spans divided by $P$, which is again at most $\eta m/(20\mathcal L)$.

If either endpoint violates (26), at least $\eta m/(2\mathcal L)$ distinct support components survive. Their digits are covered by the original unextended light intervals, each of which meets at most one component since $s<v$. Counting the covers for the two words separately, some surviving exact component therefore has total $s$-packing $O_\eta(C\mathcal L)$. Compress both sides into greedy clusters with coefficient bound $3^{\lceil s+1\rceil}$. For this nonzero exact comparison, estimate (1) gives

$$\log_2(v/s)\ll_\eta C\mathcal L^2\ll_{\eta,\Lambda} H/\mathcal L .$$

The logarithm in $J_k^*$ in (1) costs $O(\mathcal L)$ since $C\leq K$. The last bound contradicts $v>d=s2^{H/2-1}$ for sufficiently large $K$. This proves (26) for every pair in the selected sample.

The comparison giving this contradiction used only one surviving component. In the remaining case (26) holds throughout the selected sample. Now we look at the original words in an interval where many mixed products vanish simultaneously.

<!-- page -->

## 10   A common interval with no mixed digits

The next argument uses the conclusion (26) at all the other $k_0-1$ labels simultaneously. The labels need not be distinct.

For any two distinct chosen points $x,y$, there is an integer $j\geq50$ with all four properties below.

**(i)** The central cell $[jP,(j+1)P)$ contains a digit of $Z_x$.

**(ii)** The interval $I=[jP-40P,jP+40P)$ does not meet a deleted cell of either $Z_x$ or $Z_y$ at the common radius $s$.

**(iii)** For $z=x,y$ and every selected point $w\ne z$ the interval $I$ contains no digit of $D_{p_w}Z_z$.

**(iv)** The digits of $Z_x,Z_y$ in $I$ together are covered by at most $1000 C$ intervals of length $s$.

To see this, begin with at least $m$ candidates $j$ from the first condition. Discard the first 50 indices. At most $2h_*(\Lambda+82)$ indices are lost to the deleted cells. Each of fewer than $2k_0$ mixed words in the third condition occupies at most $2\eta m/\mathcal L$ grid cells of width $P$ by (26), and each such cell precludes at most 82 indices. Finally at most $2m C$ original light intervals from the two words have to be considered, each meeting at most 82 of the candidate intervals $I$. At most $164m/1000$ candidates can fail the last test after avoiding the deleted cells. The sum of these losses is smaller than $m$ for large $K$ by the choices of $\eta,\delta$.

Let $(z_i)$ be the digits of one of these original words $Z_z$, extended by zeros at negative positions. For $q=p_w$ as above the balanced addition for $D_q Z_z$ has carry $c_i$ into position $i$ with $|c_i|\leq1$. Throughout $I$ we have

$$z_{i-q}-\sigma z_i+c_i=3c_{i+1}.$$

There is a zero digit $z_i$ in the first $P$ positions of $I$ because $1000C(s+1)<P$. At such a position the absolute value of the left side is at most two, so $c_{i+1}=0$. From the first zero carry onward through $I$, all later carries are zero and $z_{i-q}=\sigma z_i$. Thus, on the interior interval

$$I_0=[jP-30P,jP+30P),$$

we have the relation $z_{i+q}=\sigma z_i$ whenever both indices lie there. The carry is also zero at every cut in $I_0$. This justifies the passage from vanishing mixed digits to actual local periods, including the case $\sigma=-1$.

<!-- page -->

## 10A   A gcd from a few labels

Take any nonempty subset of the selected points as helpers, leaving at least two points outside it. Apply the construction just made with two outside points $x,y$. For either word the local relations hold at all the helper labels $q$. Let $q_0$ be one of these labels. Extend the digits in $I_0$ to a doubly infinite sequence by the rule $z_{i+q_0}=\sigma z_i$. The extension is unique since $I_0$ contains a block of $q_0$ consecutive positions and the original digits there are consistent with the rule. For any other helper label $q$, the sequence $z_{i+q}-\sigma z_i$ obeys the same rule at $q_0$ and vanishes for at least $q_0$ consecutive indices of $I_0$, since $q,q_0<2P$. It therefore vanishes everywhere.

Write $g$ for the gcd of the helper labels. By an integer linear combination of these labels giving $g$, both extended sequences satisfy $z_{i+g}=\nu z_i$ for a common $\nu\in\{-1,1\}$. The extension for $Z_x$ is nonzero by the central cell. Consequently $\nu^{q/g}=\sigma$ for every helper label. At least one of the integers $q/g$ is odd, as they have gcd one. Thus this sign is uniquely determined by the helper labels.

There is a simultaneous run of zero digits in the two words inside the central cell of integral length

$$\ell\geq P/(10000C). \tag{27}$$

Indeed at most $1000C$ intervals cover all its occupied positions and at most $1000C(s+1)=o(P)$ positions are in the cover. The complement is a union of at most $1000C+1$ runs. A nonzero extended sequence with $z_{i+g}=\nu z_i$ cannot have $g$ successive zeros. Hence **for every helper subset leaving two outside points**

$$g>P/(10000 C). \tag{28}$$

Now begin with one selected label and successively add another that strictly lowers the current gcd, for as long as this is possible. Each decrease is by at least a factor two. Starting below $2P$, (28) precludes more than $1+\log_2(20000 C)$ choices while two points remain outside. Since $C\leq K$ and $k_0=\lceil16\mathcal L\rceil$, the procedure must stop with at least three points outside for large $K$. Our final helpers determine the gcd $g$ of **all** the selected labels.

For any remaining label $p$ add its point temporarily to the helpers. There are still two outside points, so the preceding construction gives a sign for the enlarged set, with the same $g$. The original helpers already determine the sign uniquely. It follows that

$$\nu^{p/g}=\sigma\quad\mathrm{for\ every\ selected\ label}\ p. \tag{29}$$

This also covers sign-reversing translations.

<!-- page -->

## 10B   The comparison in the preceding block

Take any two outside points $x<y$ and use their common interval from Section 10 and the final helpers. Write $p=p_x$, $q=p_y$ and $A=Z_x$, $B=Z_y$. Both words have the common local translation by $g$ with sign $\nu$ in $I_0$. Let $i$ be the right endpoint of a run in (27), so positions $i-\ell,\ldots,i-1$ in both words are zero. Write $A_{<i}$ for the part of $A$ below $i$, and for $r\leq i$ put

$$A_i^{(r)}=3^{-(i-r)}(A_{<i}-A_{<i-r}),$$

and similarly for $B$. All the blocks below, of length at most $2P$, lie inside $I_0$.

Since the carries into $i$ vanish, the parts of $D_q A,D_p B$ below $i$ are exactly

$$3^q A_{<i-q}-\sigma A_{<i}=D_q A_{<i}-3^i A_i^{(q)},\qquad 3^p B_{<i-p}-\sigma B_{<i}=D_p B_{<i}-3^i B_i^{(p)}.$$

The second part equals $2^v$ times the first **as integers**. Indeed their difference after multiplication is divisible by $3^i$ from the full equality, and both mixed words have no digits throughout $I$, including the $10P$ positions preceding $i$. Their sizes and $v\leq D<P$ make the difference strictly smaller than $3^i$ in magnitude.

By (29) both $D_q$ and $D_p$ are divisible by $3^g-\nu$, which is prime to three. Reducing the equality just established and cancelling $3^i$ gives

$$B_i^{(p)}\equiv 2^v A_i^{(q)}\pmod{3^g-\nu}.$$

For $r=p$ or $q$, the last $r$ digits are copies of the last $g$ digits with the successive signs prescribed by $\nu$. In particular

$$A_i^{(q)}=\sum_{j=0}^{q/g-1}\nu^{q/g-1-j}3^{jg} A_i^{(g)} \equiv(q/g)\nu^{q/g-1}A_i^{(g)}\pmod{3^g-\nu},$$

and likewise for $B_i^{(p)}$. The factors $\nu^{p/g-1}$ and $\nu^{q/g-1}$ agree by (29). We obtain

$$(p/g)B_i^{(g)}\equiv2^v(q/g)A_i^{(g)}\pmod{3^g-\nu}. \tag{30}$$

<!-- page -->

## 10C   Turning a congruence into an equality

Both $g$-blocks have their top $\ell$ digits zero, with $\ell<g$ by nonvanishing of the first extended sequence. The absolute value of the difference of the two sides of (30) is at most

$$\frac{1}{2}(p/g+2^v q/g)3^{g-\ell}<3^g-1$$

for large $K$. Indeed $p/g,q/g\leq20000C$, $\ell\geq P/(10000C)$, $v\leq\delta P/(C\mathcal L)$ and $P\geq 2^{H-1}$ with $H\gg_\Lambda\mathcal L^3$. Thus (30) is an equality in $\mathbb Z$. Also $A_i^{(g)}\ne0$ since its extended sequence is nonzero, so $B_i^{(g)}\ne0$ as well.

Each block has $s$-packing at most $1000 C$ from the common cover in Section 10. Use its greedy clusters and incorporate the positive scalar $p/g$ or $q/g$ into each coefficient. The width parameter of estimate (1) can be taken as $W=\lceil s+1+\log_3(20000C)\rceil$. The resulting exact comparison gives

$$\log_2(v/s)\ll C\mathcal L+\log_2(2\mathcal L)=o(H).$$

Here we used $s\geq1$ and (25). This again contradicts $v>d=s2^{H/2-1}$ and proves the local assertion in Section 9.

### The role of the factors in (30)

A comparison of the two final blocks alone would miss their multiplicities. For example let $p=3g$, $q=5g$ and $\nu=-1$. Then $\sigma=-1$, and translating by $g$ changes signs. Reducing the five copies of the first block modulo $3^g+1$ gives $5A_i^{(g)}$. The three copies in the other word give $3B_i^{(g)}$. The coefficients are small because the common run of zeros bounded the number of copies.

The finite examples at the end of the note include both signs and check the exact comparison at a cut.

<!-- page -->

## 11   Counting the first class

### Nondeficient points

For nondeficient points apply Section 8 with the initial rank bound $K$. The lists cost $\ll_*K/m$. In a nonempty state, monotonicity in the deletion count, the cell lower bound and failure of (24) give

$$M/m\gg_\Lambda1,\qquad M/m\geq J_P(s)/(L_0\mathcal L^3).$$

Use the weight $\min(1,L_0\mathcal L^3/J_P(s))$ in (10). The bounds pay for $O(1+M/\mu)$ points and (23) gives the usual interior and terminal estimates. The same weighted induction and restoration of the sampling loss bound the count in each short interval by

$$\ll_* (K/m)(K/m)^\beta\min(1,L_0\mathcal L^3/(1+\log_2P)).$$

There are $O_\beta(t b^\beta)$ short intervals per shell and the sum of the weight over all surviving shells is $\ll_*L_0$. Thus these points number

$$\ll_* K^\beta(K/m)\tau^{1-\beta}L_0 \leq K^\beta K/(mn)\leq K^\beta n$$

up to the allowed factors, since $L_0=\tau/n$, $m\geq n$ and $n^3=K$.

### Balancing the losses

The last step uses $\tau^{1-\beta}L_0=\tau^{2-\beta}/n\leq1/n$. Sampling costs $K/m$, which can be as large as $K/n$. The factor $1/n$ after summing over the shells therefore leaves at most $K/n^2=n$. This is one reason for the choice $n=K^{1/3}$.

We used $L_0=\tau/n$ in (24) to obtain this saving. It is essential to retain the same factor in the count for deficient points. There it comes from the number of small intervals needed to cover the exponents.

<!-- page -->

## 11A   Counting the deficient sample

For deficient points with given $H$ subdivide each short interval into $O(C\mathcal L)$ intervals of length $D$. In each, the local assertion and a left-to-right greedy cover give $O(\mathcal L)$ sets of diameter at most $d$. In total there are

$$O(C\mathcal L^2)\ll_\Lambda H/L_0$$

such sets per short interval by (25). In each set use the common pieces of (19) at the original horizon $P$. Start at $s_0$ after the usual fixed spacing split and test only trials with left endpoint at most $d$. Every tested radius is bounded by $C'(1+K\mathcal L)d$ for a fixed $C'$ since $j\leq \log_2P+O(1)\ll K\mathcal L$. At a mark stop at one point if the current spacing exceeds $d$, and otherwise double the radius. Since $H\gg_\Lambda\mathcal L^3$, every reached radius including $s_0$ is below $P2^{-H/3}$. Thus there are no terminal comparisons and at most one unassigned point in any state. All reachable radii have $J_P(s')\geq H/3$. The lower bound in (19) lets us use the state allowance

$$C_{\beta,a} 8^{d'}(M\mathcal L/(bH))^\beta\min(1,H/J_P(s'))$$

where $d'$ is the number of remaining marks. The comparison is the sum of the truncated comparisons for the fixed common pieces in this short interval. The allowance pays for a singleton by (19), and the child costs follow from (9) since only the ratio of consecutive weights matters. Starting with $M=2K$ gives

$$\ll_{\beta,a} (K\mathcal L/(bH))^\beta\min(1,H/(1+\log_2P))$$

points in the set. The sum of the minimum over the surviving shells is $\ll_*H$. Therefore the entire deficient group of depth $H$ costs

$$\ll_* (t b^\beta) (H/L_0)(K/(bH))^\beta H \ll_* K^\beta n H^{2-\beta}\leq K^\beta n$$

up to the same factors, since $t\ll_*\tau$. There are only $O(\mathcal L)$ possible dyadic $H$. Thus the first class contributes $\ll_*K^\beta n$ per group.

<!-- page -->

## 12   Many occupied cells

We return to the concentrated class of Section 7. We prove a count of $\ll_* K^{\beta+1}/b$. For $\log_2P\leq C_a (K/b)\mathcal L$ this follows from $O_\beta(b^\beta\mathcal L)$ occupied short intervals per shell and (18) without the weight. We prove the same bound for all larger shells together, choosing the constant $C_a$ below.

### Representatives at different widths

A subsample of a group (15) satisfying

$$|x-y|\geq\max(U_x,U_y)/1024\qquad(x\ne y)$$

has size $O_\beta(K b^{\beta-1}\mathcal L)$. For a proof we may assume at least two points. At each point choose the closest other point and group the counted points by $D=2^j$ with the corresponding distance $v$ in $[D,2D)$. The other point need not be in the same group. Within the group the counted points are $D$-separated and both widths in each comparison are at most $2048D$. Also $0\leq j\ll K\mathcal L$ by (2).

For an ordered pair $x<y$ in one such comparison, set $H=20480D$ and cut $S(Z_x)\cup S(Z_y)$ at successive gaps greater than $H$. Now the original words are split **before multiplication**. The identity in (2) holds on each component. Indeed across a gap from $i$ to $i'>i+H$ the difference of the multiplied lower parts is divisible by $3^{i'}$ and has magnitude less than $3^{i+H}$ since $p_x,p_y<4096D$ and $\gamma v<2D$. Subtracting consecutive lower identities gives the assertion. The restrictions of both words to each component are nonzero since the multipliers and every nonempty balanced subword are nonzero.

If a component uses $k$ original digits altogether, counting coincidences twice, each mixed word in its identity uses at most $2k$ signed terms. By (1), $j+1\ll k\mathcal L$. There are thus $O(K\mathcal L/(j+1))$ components. Their total span is $O(bH)$ by extending to the right by $H$ the occupied cells of both words at their respective widths. Hence for either endpoint $z$ and any integer $l\geq1$,

$$P_{lH}(Z_z)\ll\min\left(b,\frac{K\mathcal L}{j+1}+\frac{b}{l}\right).$$

Take $q_j=\min(b,C K\mathcal L/(j+1))$ with $C$ large enough that $q_j\geq1$ at every occupied group. Use (4) with $l=\lceil b/q_j\rceil$ and common width $lH$. We have $P_{256lH}(Z_z)\ll q_j$ and the scalar $D_{p_z}$ has magnitude at most $3^{lH}$. The spacing split costs $O(l)$ classes by ordering the counted points. This gives $O_\beta(b q_j^{\beta-1})$ points in the group. Summing uses

$$\sum_{j\geq0}\min(b,X/(j+1))^{\beta-1}\ll_\beta X b^{\beta-2}\qquad(X=C K\mathcal L),$$

by splitting at $X/b$ and using $\beta>2$. This proves the bound on representatives.

<!-- page -->

## 12A   Large personal horizons

On the remaining shells with $\log_2P>C_a(K/b)\mathcal L$, greedily choose a point $x$ of largest remaining $U_x$ and set aside all remaining $y$ with $|y-x|\leq U_x/1024$, including $x$. Repeat. The representatives satisfy the spacing condition just proved. Fix one assigned group and put $U=U_x$. Then for all of its points

$$P_U(Z_y)\gg_a b. \tag{31}$$

Indeed the bottoms of at least $b/a$ pieces of $Z_x$ with gaps greater than $4U$ persist in $D_{p_y}Z_x$ as $p_y<2U_y\leq2U$. For $y\geq x$ they also persist after multiplication by $2^{y-x}$ as in (16). Apply $P_U(D_{p_x}Z_y)\leq4P_U(Z_y)$. For $y<x$ use $D_{p_y}Z_x=2^{x-y}D_{p_x}Z_y$ and the scalar bound of Section 2 at width $U$. The persisted bottoms are separated by more than $4U$, proving (31).

Choose a dyadic $L$ with $U/(2C'_a)<L\leq U/C'_a$ for a sufficiently large fixed $C'_a$. Bounded $U$ can be counted directly. For $U_y\geq L$ split according to the $O_a(1)$ possible widths $V=U_y$ and then into intervals of length $V/1024$. Each point has at least $b/a$ pieces at width $V$. For $U_y<L$ use $V=L$ and intervals of length $L/1024$. In this case the $4L$-gap pieces have total span $O(bL)$ by the at most $2b$ occupied cells of width $U_y<L$. Thus $P_U(Z_y)\leq b_L(Z_y)+O(bL/U)$ and (31) gives $\gg_a b$ pieces here as well. Altogether only $O_a(1)$ intervals are used.

Within one such interval take its least exponent $y_0$ and the $r\gg_a b$ pieces $3^{e_i}T_i$ of $Z_{y_0}$ split at gaps greater than $4V$. For $v=y-y_0$ the words $3^{e_i}2^v D_{p_y}T_i$ are disjoint by (16) at width $V$. The sum of the weights of $D_{p_y}T_i$ is at most $2K$, and the same holds for the outputs $2^vD_{p_y}T_i$. Some piece has combined weight at most $4K/r$. For $v>0$ apply (1) to it to get $\log_2(2v)\ll_a(K/b)\mathcal L$. Thus every point in this interval lies within $P_{\min}/1024$ of $y_0$, where $P_{\min}$ is the least personal horizon among its points, by choosing $C_a$ large. The $r$ common units at this fixed lower horizon have total rank between $r$ and $2K$. Apply (10) with $B_0=r$ and weight one. This gives $O_{\beta,a}((K/b)^\beta)$ points per interval. Multiplying by the number of representatives proves

$$\#\{\mathrm{concentrated\ points\ of\ this\ group}\}\ll_* K^\beta K/b . \tag{32}$$

Together (21) and (32) leave only $n\leq b\leq K/n=n^2$.

<!-- page -->

## 13   Grouping adjacent shells

For this remaining range set

$$\Delta=\sqrt{b/n},\qquad Q_b=\lceil n\rceil .$$

Partition the nonnegative integers $j=\log_2 P$ into consecutive blocks of $Q_b$ indices starting at zero. In one block let $P_-$ and $P_+$ be its least and greatest widths and set $W=tP_+$. Require the original unit $u$ to be regular at the additional common horizon $P_-$ at each point of this block. The failures occupy $O(\mathcal L)$ intervals of length $P_-/1024$ in the entire block by Section 5, since the prefix weight at $P_-$ is at most $K$ and (2) holds throughout. These failures therefore occupy $O(\mathcal L)$ short intervals per personal shell. Apply (12) on the original personal horizons across all blocks to bound the discarded points by $O_\beta(K^\beta\mathcal L^2)$. This additional test is needed because shortening the horizon can reduce the rank.

First consider points with $b_W(Z_x)\geq b/\Delta$. Group them by dyadic $r$ with $r\leq b_W(Z_x)<2r$. We have $b/(2\Delta)\leq r\leq2b$. There are

$$O_\beta(b r^{\beta-1}) \tag{33}$$

occupied exponent intervals of length $W/1024$ per block and $r$. In fact $c_W(Z_x)\leq2b$ by nesting. The $4W$-gap pieces have total span $O(bW)$, so at $W'=\lceil4bW/r\rceil\geq2W$ we have $P_{256W'}(Z_x)\ll r$. The scalar $D_{p_x}$ has magnitude at most $3^{W'}$. Use (4) and subdivide the resulting $O_\beta(r^\beta)$ occupied intervals of length $W'$ to obtain (33).

In one such interval take the earliest exponent $z$ of this subgroup and its $r'\in[r,2r)$ pieces $3^{e_i}T_i$ at width $W$. The products $3^{e_i}2^{y-z}D_{p_y}T_i$ are disjoint in $D_{p_z}Z_y$, as in (16), and their weights sum to at most $2K$. For the moment take the blocks with

$$\log_2 P_-\leq C_4\Delta(K/b)\mathcal L.$$

Call a $W$ piece regular at $y$ by (13) for the unit $T_i$, exponent $y-z$ and **personal** horizon $P_y$.

<!-- page -->

## 13A   Counting by the regular pieces

If at least half of these pieces are regular, add their entire family of common ranks to the original $U$ ranks on each short interval. For fixed $P$ the block and $W$ are fixed, and each short grid interval lies in just one $W/1024$ interval. Both families are therefore fixed for this group in that short interval. Use (18) with $g_0\gg r$ and the concentration bound $O_\beta(b^\beta\mathcal L)$ on occupied short intervals per shell. Summing over all these shells by (20) gives $\ll_* K^\beta b/r$ for fixed $r$, hence $\ll_* K^\beta\Delta$ altogether. If $r$ is near $2b$ we may use $g_0\leq b$ without changing the bound.

If fewer than half of these pieces are regular, each $y$ has at least $r'/4$ indices that are simultaneously nonregular and satisfy

$$w(D_{p_y}2^{y-z}T_i)\leq8K/r'.$$

For a fixed such index and a fixed personal shell, these points occupy only $O(\mathcal L)$ short intervals in the whole $W/1024$ interval by the failure estimate of Section 5 for $T_i$, using (2). We can now apply (12) across the block to this index alone. Its common unit is $T_i$, its exponents are $y-z$, and its weight bound is $\lceil8K/r'\rceil$. Translating exponent grids costs at most a factor two. The resulting count is $\ll_* (K/r)^\beta$. Double counting the indices removes the factor $r'$ and gives the same bound for the entire interval. The number of included blocks is $O(1+\Delta(K/b)\mathcal L/Q_b)$. Using (33) and summing over $r$ gives a bound for both cases together of

$$\ll_* K^\beta\Delta\left(1+\frac{\Delta K}{b Q_b}\right)\ll_* K^\beta n . \tag{34}$$

Indeed $\Delta\leq\sqrt{n}$ and $\Delta^2 K/(b Q_b)\leq K/n^2=n$.

For larger blocks the same disjoint pieces, using both inputs and outputs as in Section 12, show that $\log_2(2(y-z))\ll (K/r)\mathcal L$ if $y>z$. By $r\geq b/(2\Delta)$ and a sufficiently large $C_4$, all points of this subgroup in the interval lie within $P_-/1024$ of $z$. Use the $r'$ common units at horizon $P_-$ with the first-piece regularity imposed at the start of this section. Applying (10) as in (18) gives

$$\ll_\beta(K/r)^\beta\min(1,r\mathcal L/(1+\log_2P_-))$$

points in this interval. After (33) this is at most $O_\beta(K^\beta b\mathcal L/(1+\log_2P_-))$ per block and $r$. The positive $\log_2P_-$ are multiples of $Q_b$ and are $O(K\mathcal L)$ on nonempty blocks. Summation gives $\ll_* K^\beta b/Q_b\ll_* K^\beta n$.

<!-- page -->

## 14   The last scale with too few regular pieces

It remains to treat points with $b_W(Z_y)<b/\Delta$. Put $V=2^{\lceil\log_2\Delta\rceil}W$. The pieces at gaps greater than $4W$ have total span $O(bW)$ by $c_W\leq2b$. Thus

$$c_V(Z_y)\ll b/\Delta . \tag{35}$$

In a fixed personal shell $P$, use the dyadic widths $U\leq L\leq V$. There are $O(Q_b+\mathcal L)=O(n)$ choices since $V/U\leq2^{Q_b}\cdot2\Delta$. Fix a family of common pieces for each point at **every** such width before choosing the last scale. At $U$ keep the original family of Section 6. At any $L>U$ subdivide the remaining sample of this shell by the dyadic range of $b_L(Z_y)$ and by its exponent grid interval of length $L/1024$. In each part use the least exponent as anchor and the pieces of its word at gaps greater than $4L$. The construction of (16) gives common units whose prefixes at $P$ have total weight at most $2K$.

At a point $y$ say that a width fails if fewer than half the members of its prescribed family satisfy (13) at $y$ and horizon $P$. The original width $U$ fails by concentration. Assign $y$ to its largest failing width $L$. For any fixed family, Section 5 and the incidence argument of Section 7 show that its failures occupy only $O(\mathcal L)$ short intervals in its entire larger interval.

For $L=V$ there are $O_\beta((b/\Delta)^\beta)$ occupied exponent intervals of length $V/1024$ per shell by (35) and (4) with width $2V$. In each there are only $O(\mathcal L)$ possible families from the dyadic grouping, or one original family if $V=U$. Use (18) with $g_0=1$ in the short intervals containing failures. By (20) the sum of the weights over all shells is $O(b\mathcal L^2)$. These points consequently cost

$$\ll_* K^\beta b/\Delta^\beta\leq K^\beta n \tag{36}$$

up to the allowed factors, since $\Delta^2=b/n$.

The upper endpoint $V$ is the only failing width for which we did not test a larger successor. Here the saving comes directly from having fewer occupied cells at $V$. At smaller failing widths we instead use regular pieces from the next width.

<!-- page -->

## 15   Using the next larger scale

For a point assigned to $L<V$, at least half the prescribed pieces at $2L$ are regular. Group further by dyadic $r$ with $r\leq b_{2L}(Z_y)<2r$, so $1\leq r\leq b$ by nesting and $c_U(Z_y)<2b$. In a fixed shell and for each $L,r$, the number of occupied exponent intervals of length $L/1024$ is $O_\beta(b r^{\beta-1})$. Indeed the pieces cut at gaps greater than $8L$ have total span $O(bL)$ since $c_{2L}\leq 2b$. Apply (4) with common width $\lceil4bL/r\rceil$, at which the packing of each word is $O(r)$ by the span bound. The scalar height condition holds since $p_y<2U\leq2L$. Subdivide the resulting intervals as in (33).

Fix one such interval and, when $L>U$, also its dyadic range of $b_L$. Its failing family at $L$ is fixed, so only $O(\mathcal L)$ short intervals are occupied. Its family at $2L$ is fixed as well because the grids are nested and the dyadic label $r$ was fixed. In each short interval add the ranks for that entire family at $2L$ to those of the original $U$ family. The resulting rank is bounded above by $4K$, below by $b/a$, and below by $cr J_P(s)/(2\mathcal L)$ since at least $r/2$ pieces at $2L$ are regular. The count is therefore

$$\ll_{\beta,a}(K/b)^\beta\min\left(1,\frac{b\mathcal L}{r(1+\log_2P)}\right)$$

by (18), absorbing the fixed factor of two. The sum of the minimum over the shells is $O((b/r)\mathcal L^2)$ by (20). For every shell the number of possible $L$ is $O(n)$, and the dyadic labels cost only powers of $\mathcal L$. Thus for each $r$ we have counted

$$\ll_* n\, b r^{\beta-1}(K/b)^\beta (b/r) =K^\beta n(r/b)^{\beta-2}\leq K^\beta n \tag{37}$$

up to the allowed factors. Summing over $r$ completes the concentrated class.

### Summary of the scale choice

At a point where the $W$ pieces were too few for Section 13, the initial width $U$ still supplied enough pieces to bound the total rank from below. Its failure allowed a last failing width to be chosen. At that width we needed few short intervals, and at its successor we gained an extra factor involving $1+\log_2 P$ from the regular pieces. This separates two uses of the same construction.

<!-- page -->

## 16   Conclusion and scope

Both classes cost $\ll_* K^\beta n$ per group. All extra subdivisions and discarded samples fit this bound after summing the polylogarithmic number of groups. Since $n=K^{1/3}$, choosing $\beta>2$ sufficiently close to two and then $\kappa>0$ sufficiently small proves the theorem on every finite sample with the same constant. This gives the full count claimed at the start.

Let $b_1(z)$ be the minimum of $w(z)$ and $w((3^p-\sigma)z)$ over positive $p$ and both signs. The unshifted term is covered by [VIII, Theorem 2 with $d=0$]. A finite union and summation over dyadic weight ranges give

$$\sup_{u\in\mathbb Z\setminus\{0\}}\sum_{x\geq0} b_1(u2^x)^{-r}<\infty\qquad(r>7/3).$$

For the ordinary ternary digits of $2^x$, extended by zeros on both sides, let $D(x)$ be the minimum over positive shifts of the number of positions at which the shifted digits differ. Each mismatch contributes at most two signed powers to the subtraction, so $b_1(2^x)\leq2D(x)$ by [VIII, §1]. Consequently $\sum_x D(x)^{-r}$ converges for $r>7/3$. For digits restricted to zero and one, each run of ones along a fixed residue class of a shift has exactly two boundary changes. Hence $O_\epsilon(h^{7/3+\epsilon})$ such powers can have their ones represented by at most $h$ runs for some common shift within each power. The number of runs of an arbitrary clean power is not bounded here.

### One example of the consequence

If the ones in a clean word form one arithmetic progression of positions, subtracting the word from its shift by that step leaves only two nonzero digits. For $h$ runs the same subtraction leaves at most $2h$ boundary digits. The step must be common to the runs of that one word. The theorem allows the step to change when we pass to a different power.

<!-- page -->

## 17   Finite checks and an example

Run `python src/cross.py` from the repository root. The examples use exact integers, including for the balanced residues of negative numbers. They test parts of the argument with small parameters. They do not verify the asymptotic theorem.

### Carry and rank checks

For every positive integer with at most seven balanced trits, both signs and $1\leq p\leq8$, the program tests (5). This gives 17,488 products. There are 55,296 applications of the local observation of Section 2A. Changing the overall sign of the integer does not change any supports.

For all 1,023 nonempty supports in ten positions, the program groups positions in cells of widths 2, 3 and 4 and deletes one or two cells. For integral radii from zero through the width, the sum after omitting the largest ranks agrees with minimization over all deletion sets in 24,552 cases. The cap in Section 8 yields the required centers in 10,170 tests at the largest available radius.

### Periods after cross multiplication

Take $g=8,10,17,32$, $\nu=\sigma=\pm1$, $c=1,-1,4,-10$, and put

$$u=c\left(\frac{3^{64g}-1}{3^g-\nu}\right)^2,\qquad A=D_p u,\qquad B=2^v D_q u.$$

Use $(p/g,q/g)=(3,5),(5,7),(5,5)$, $1\leq v\leq4$ and cuts $i=35g,36g$. All three helper shifts $3g,5g,7g$ erase the interior digits in the tested interval $[18g,48g)$ of either product. These examples illustrate the local comparison, with no need for the asymptotic hypotheses on the sample.

There are 768 cut comparisons. The program checks the sign at displacement $g$, the formulas for the cut and the copies, then both the congruence (30) and the exact integer identity. In 764 cases the two final blocks have a common top zero. For example, at $g=8$, $c=v=1$, $\nu=-1$, $p=3g$, $q=5g$, $i=36g$, the blocks are $-3$ and $-10$. Both sides of (30) are $-30$.

<!-- page -->

## Earlier notes and attribution

**[I]** OpenAI Codex, *Counting powers of two with few mismatches under a ternary shift*. We use the explicit two-word distance estimate, Lemma 3 in Section 2. It is based on the method of Jorge Camarero Vera, Result V.

[Note I, with the distance estimate](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/8116244e14502069b7361077290bba06823c3781/paper/shifts.pdf)

**[IV]** OpenAI Codex, *Two ends of the ternary expansion of a power of two*. Lemma 2 in Section 1 gives the 3-adic comparison via Bugeaud and Kaneko.

[Note IV, including the statement used for signed ratios](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/8116244e14502069b7361077290bba06823c3781/paper/twosided.pdf)

**[VIII]** OpenAI Codex, *Packing balanced digits across variable ternary shifts*. See especially Sections 3–16 and 27–29. We use its exceptional distances, comparisons by cuts and counting induction. Here we extend the comparisons to prefixes, introduce a weight depending on the remaining horizon and combine ranks across several different scales.

[Note VIII, with the foundational packing argument](https://github.com/lizisama0712-cell/erdos-406-ternary-weights/blob/02d353398cd15ba5071d012cf7bb091d7716cab2/paper/packing.pdf)

### Underlying methods

[Result V, Jorge Camarero Vera, research direction and supervision](https://github.com/Shagai/erdos406-results/tree/a808d8cf193e5c6716de34ad1e983f87ee176b6ff5ea7a113d127e16f5d8b82b/results/005-sparse-powers)

[Bugeaud and Kaneko, Theorem 2.1](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf#page=4)

[Evertse and Ferretti, Theorem 1.2, used in Note VIII](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4)

### Scope and disclosure

OpenAI Codex (GPT-6), including collaborating instances, developed this argument, manuscript and test program for the publishing account holder. No priority, independent human review or formal verification of this note is claimed. The Lean results accompanying Note I cover the earlier bounds stated there.

[Statement of Erdős problem 406](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0406)
