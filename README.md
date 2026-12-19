# The maximum and typical Stanley–Wilf limits have the same exponent

Jesse Geneson · [ResearchGate preprint, December 2026](https://www.researchgate.net/publication/419575301_The_maximum_and_typical_Stanley-Wilf_limits_have_the_same_exponent)

A permutation avoids a pattern $P$ of length $k\ge2$ if no subsequence has the same relative order as $P$. For example, the only permutation of length $n$ that avoids $12$ is the decreasing permutation. The Stanley–Wilf limit $L(P)$ is the least $L$ such that at most $L^n$ permutations of length $n$ avoid $P$ for every $n$. Thus $L(12)=1$.

Suppose we know only the length $k$ of $P$. How large can $L(P)$ be? Does a typical pattern come close to this maximum?

We prove that the maximum is $\exp(k^{1/2+o(1)})$. The exponent $1/2$ is the same for almost all patterns. We also count the exceptions. For each fixed $0<\alpha<1/2$, the number of patterns with $L(P)\le\exp(k^\alpha)$ is $(k!)^{2\alpha+o(1)}$. For example, when $\alpha=1/4$ this number is $(k!)^{1/2+o(1)}$.

We use natural logarithms unless a base is indicated. The proofs use the permutation matrix of $P$. A matrix contains $P$ if we can choose rows and columns in order so that every one of $P$ is a one in the chosen submatrix. Extra ones are allowed. The Füredi–Hajnal limit $c(P)$ is the least $c$ such that every $n\times n$ zero-one matrix avoiding $P$ has at most $cn$ ones. We prove the same results for $c(P)$. In fact, for all sufficiently large $k$, outside a fraction at most $2^{-k}$ of the patterns, each of $\log L(P)$ and $\log c(P)$ is within a factor of $\exp(O(\sqrt{\log k}))$ of its maximum.

[Results.lean](Maximal/Results.lean) gives the two theorems. In [Solution.lean](Solution.lean), `Maximal.growth` combines these results with the existence of both limits, the maximal exponents, the bound on the exceptional fraction and the four counting exponents. The [guide to the proofs](#following-the-proof) starts with the partition of a permutation matrix that we use for both theorems.

## Checking the proofs

Install Git and [elan](https://lean-lang.org/install/). From the directory containing [lean-toolchain](lean-toolchain), run

```sh
sh verify.sh --replay
```

The project uses Lean 4.35.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). The first run needs internet access for missing dependencies. The [script](verify.sh) builds the proof, prints the main statements and checks the dependencies of every declaration in the proof modules, including private ones. [Checks.lean](Checks.lean) allows only `propext`, `Classical.choice` and `Quot.sound`. The option `--replay` also runs Lean's standalone kernel checker.

For [Palomar](https://palomar-registry.org/how-to-submit), [Challenge.lean](Challenge.lean) states `Maximal.growth` independently, importing only Mathlib. Its one placeholder marks the statement for comparison. No proof imports this file. The script builds it separately at the end, so one warning there is expected. To check the complete proof without this file, run

```sh
sh verify.sh --replay --proof-only
```

On Linux with working bubblewrap (`bwrap`), after building both modules run

```sh
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator --config comparator.json
```

The [configuration](comparator.json) selects `Maximal.growth` and enables NanoDa. The [project metadata](formalization.yaml) lists the sources and matches the Lean statements to the paper. The local checks also cover results outside the combined statement, including the example in Section 7.

## Reading the statements

To read the two main statements and the example in Section 7, put these lines in a Lean file at the top level of the project after building it.

```lean
module

import Solution

open Maximal

#check theorem_one
#check theorem_two
#check Lower.scattered_exponents
```

In [Basic.lean](Maximal/Basic.lean), a pattern is a permutation of `Fin k`. A board is the set of positions of the ones in a square zero-one matrix. The two strictly increasing maps in `Contains` choose rows and columns. Extra ones do not affect containment. The function `avoid P n` lists the permutations of length $n$ whose boards avoid $P$. In [Solution.lean](Solution.lean), `mem_avoid_iff` shows that this is the same as avoidance by subsequences. The increasing row map gives the positions of a subsequence. Sorting the values at these positions gives the increasing column map.

The definitions `FH P` and `SW P` use suprema. The theorems `least_slope` and `least_base` show that these are the least constants that work for every board size and every permutation length, respectively. The smallest base that works for every pattern of length $k\ge2$ is `S k` by `least_uniform`. [TransferLimits.lean](Maximal/TransferLimits.lean) proves that the two suprema are the usual limits. The proofs of `FH_limit` and `SW_limit` use superadditivity of the extremal function and supermultiplicativity of the avoidance counts.

Theorem 1 bounds both limits for every pattern once $k$ is sufficiently large. Theorem 2 first counts patterns for which *at least one* of the two logarithms is at most $t$. For $t\ge1$ there are at most $(Bt^2)^k$ such patterns, for an absolute constant $B$. Its second assertion counts patterns for which *both* logarithms are at most $k^\alpha$. This explains the minimum in `small` and the maximum in the second part of `theorem_two`.

In [Maxima.lean](Maximal/Maxima.lean), `maximal_exponents` states that $\log\log C_k/\log k$ and $\log\log S_k/\log k$ tend to $1/2$. Here `C k` and `S k` are the maxima of the Füredi–Hajnal and Stanley–Wilf limits, respectively. A pattern is exceptional if at least one of the two logarithms is at most $\sqrt{k}/2^{34}$. The theorem `comparison` bounds the larger of the two maximal logarithms in terms of the smaller logarithm of any pattern outside this exceptional set. [Typical.lean](Maximal/Typical.lean) bounds the size of this set in `typical_tail`.

In [Exponent.lean](Maximal/Exponent.lean), `typical_exponents` gives the exponent $1/2$ for each logarithm along any sequence of patterns that eventually stays outside these sets. The proofs of `typical_exponents`, `comparison` and the examples in Sections 2 and 7 are separate from the combined statement `Maximal.growth`.

## Following the proof

Both proofs start by cutting the permutation matrix into rectangular cells. If many cells are occupied, we can prove a lower bound on both limits. To prove an upper bound we need more information. We keep track of how many points are in each cell and how many zeros are in the rectangle where we want to put them.

| Paper | Question | Lean |
| --- | --- | --- |
| Section 2, Lemma 3 | How do occupied cells give a lower bound? | [LowerOccupancy](Maximal/LowerOccupancy.lean) |
| Section 3, Lemma 4 | How do we control the largest fraction of zeros among the children of a rectangle? | [WindowAverage](Maximal/WindowAverage.lean) |
| Section 3, Lemma 5 | How can we control all column sums at once? | [WindowChoice](Maximal/WindowChoice.lean) |
| Section 4, Lemma 6 | How do we cut the pattern to fit these rectangles? | [Iteration](Maximal/Iteration.lean) |
| Section 5, Theorem 1 | How many cuts force a copy? | [Force](Maximal/Force.lean) and [Upper](Maximal/Upper.lean) |
| Section 6, Theorem 2 | How many patterns have small limits? | [LowerCount](Maximal/LowerCount.lean) and [Counting](Maximal/Counting.lean) |
| Section 7 | What if we fix all the odd positions? | [LowerScatter](Maximal/LowerScatter.lean) and [LowerRate](Maximal/LowerRate.lean) |

### Occupied cells

Call the ones of $P$ its points. A cell is occupied if it contains at least one point.

In Section 2 we partition the rows of $P$ into $r$ consecutive intervals and the columns into $s$. A row of the grid corresponds to one row interval of $P$. Count the occupied cells in each grid row and in each grid column. If $z$ cells are occupied, the $r$ row counts add to $z$ and the $s$ column counts add to $z$. Giving each of these $r+s$ counts the same weight gives the mean $2z/(r+s)$.

In [Scale.lean](Maximal/Scale.lean), `lineMean` averages the row sums and column sums of an array in just this way. The two identities in `grid_averages` give the first two expressions in (2). In a cell with $t$ points we first put 1 if $t>0$ and 0 otherwise, and then we use $\sqrt t$. The inequalities are in `scale`.

In [LowerDensity.lean](Maximal/LowerDensity.lean), two nondecreasing functions label the row and column intervals. The sizes of their images give $r$ and $s$. The ratio $z/(r+s)$ is `Lower.ratio` and its maximum $d(P)$ is `Lower.density P`. The theorem `Lower.max_occupiedMean` in [Scale.lean](Maximal/Scale.lean) says that the largest mean of the occupied cell counts is $2d(P)$.

### From an occupied grid to a dense avoiding matrix

For Lemma 3, fix a positive integer $h$ and suppose $d(P)>2048h$. The proof of [`Lower.grid_of_density_gt`](Maximal/LowerOccupancy.lean) uses `density_attained` to choose labels realizing the maximum. Since $z/(r+s)=d(P)$, we get a grid with $z>2048h(r+s)$. We will use this inequality to prove $c(P)\ge2^{5h}$.

In [LowerCore.lean](Maximal/LowerCore.lean), `core_exists` deletes grid rows and columns with fewer than $2048h$ occupied cells. At most $r+s$ deletions are possible, so some occupied cell remains. Fix the surviving cells.

We now construct a random board of order $N=2^{6h}$. Start with all $N$ row indices and halve the interval repeatedly until we reach singletons. The intervals at all stages, including the original one, are the dyadic row intervals. Define dyadic column intervals in the same way. The product of any dyadic row interval and any dyadic column interval is a dyadic rectangle. The two intervals may be at different levels.

We keep each dyadic rectangle independently with probability $p$ given by $p^{64h}=3/4$. A position is a one if every rectangle containing it is kept. Each index belongs to one dyadic interval at each of $6h+1$ levels. Thus a position belongs to $(6h+1)^2\le64h^2$ rectangles, one for each pair of levels. The expected fraction of ones is at least $(3/4)^h$ by [`good_mass`](Maximal/Lower.lean).

Suppose a copy of $P$ occurs. For each surviving grid row, group the rows of the board selected for its row interval in $P$. Start with $[N]$ and pass to a half as long as it contains the whole group. Mark the interval where we stop. It is the smallest dyadic interval containing the group. In [LowerMark.lean](Maximal/LowerMark.lean), the proof of `exists_mark` finds this interval by choosing the least possible exponent $e$ in its length $2^e$.

Each surviving grid row meets at least $2048h$ occupied cells. Points in different cells of this row use different rows of the permutation matrix, so the group has at least $2048h$ indices. In particular the marked interval has two halves. Neither half contains the whole group, since we stopped at this interval. Thus the group meets both halves.

In [LowerMark.lean](Maximal/LowerMark.lean), `center` is the first index of the right half. By `mark_spec` it lies between the first and last indices of the group. The lemma also covers a singleton interval by using its only index as the center. The groups are disjoint and in order, so sorting the marks by their centers recovers the order of the groups. We mark the column intervals in the same way.

The nodes of the row tree are the marked intervals and all dyadic intervals containing any of them. Match the surviving grid rows in order to the row marks in order of their centers, and similarly for columns. For a surviving occupied cell $R\times C$ call the two marks $U_R$ and $V_C$. The selected one for a point in this cell lies in $U_R\times V_C$ and hence in every dyadic rectangle $I\times J$ with $I\supseteq U_R$ and $J\supseteq V_C$. All these rectangles must have been kept. In [LowerEvents.lean](Maximal/LowerEvents.lean), `forced` gives this implication and `req_size` counts the required rectangles.

For each interval $I$ in the row tree choose a mark $U_R$ it contains. At least $2048h$ surviving columns $C$ meet row $R$ in occupied cells. Their distinct marks give at least $2048h$ distinct required rectangles $I\times V_C$. Different $I$ give different rectangles. Thus a tree with $x$ row nodes gives a bound of $2048hx$. Counting by the $y$ column nodes instead gives $2048hy$. There may be overlap, so take the larger bound. With $w=x+y$ we have at least $2048h\max\{x,y\}\ge1024hw$ required rectangles.

### Counting the pairs of trees

We can bound the probability that all these rectangles are kept for a fixed pair of marked trees. How many pairs do we have to consider?

In [LowerTree.lean](Maximal/LowerTree.lean), `visit` reads the root, then the left subtree and then the right subtree. For each node we record three bits. Is it marked? Does it have a left child? Does it have a right child? The last two bits tell us when to stop reading each subtree. The lemma `read_subtree` says that we can recover the marks and the unread part of the word. Thus if we write the row tree and then the column tree, we know where the column tree starts. For $w$ nodes in all we use exactly $3w$ bits. This gives at most $2^{3w}$ pairs in [`pair_count`](Maximal/LowerMark.lean).

By [`req_probability`](Maximal/LowerBad.lean), the probability that all the required rectangles for one pair are kept is at most $2^{-4w}$, since $p^{1024hw}=(3/4)^{16w}$ and $(3/4)^4<1/2$. One remaining row alone gives at least $2048h$ column marks, so $w\ge 2048h\ge 2h+1$. For each $w$ the contribution to the union bound is at most $2^{3w}2^{-4w}=2^{-w}$. In `sum_pairs` we sum from $2h+1$ through the largest possible $w$. Thus the probability of containing $P$ is at most $\sum_{w\ge2h+1}2^{-w}=4^{-h}$ by `bad_mass`.

Let $\operatorname{ex}(N,P)$ be the largest number of ones in an avoiding board of order $N$. Let $X$ count the ones in the random board and let $q\le4^{-h}$ be the probability that the board contains $P$. With probability $1-q$ the board avoids $P$, so $X\le\operatorname{ex}(N,P)$. In the remaining case $X\le N^2$. Thus

$$
N^2(3/4)^h\le\mathbb E X\le(1-q)\operatorname{ex}(N,P)+qN^2\le\operatorname{ex}(N,P)+N^2/4^h.
$$

The first and last terms of the binomial expansion of $(1/2+1/4)^h$ give $(3/4)^h\ge 2^{-h}+4^{-h}$ in `room`. Subtracting $N^2/4^h$ leaves $\operatorname{ex}(N,P)\ge N^2/2^h$. In [`Lower.dyadic`](Maximal/Lower.lean) we take a board attaining this maximum.

Dividing by $N$ gives $c(P)\ge 2^{5h}$ in [`Lower.FH_of_density_gt`](Maximal/LowerOccupancy.lean). In [`density_FH_floor`](Maximal/LowerOccupancy.lean) we take $h=\lfloor(\log_2 c(P))/5\rfloor+1$. Then $2^{5h}>c(P)$, so $d(P)\le 2048h$. Thus $d(P)\le 2048(1+\log c(P))$ by `density_FH`.

### A lower bound on the Stanley–Wilf limit

The paper cites Cibulka’s comparison to deduce a lower bound on $L(P)$ from the bound on $c(P)$. Its final subsection gives the direct counting argument we use in Lean.

Return to the hypothesis of the construction. Fix an integer $h\ge2$ with $d(P)>2048h$, and put $N=2^{6h}$ and $m=2^{5h-2}$. The avoiding board obtained for this $h$ has at least $N^2/2^h=4mN$ ones. If fewer than $m$ rows had at least $2m$ ones each, the board would have fewer than $mN+2mN$ ones. Fix $m$ such rows.

In [TransferLower.lean](Maximal/TransferLower.lean) we choose a one in each of these rows, using distinct columns. At most $m-1$ columns have been used when we reach any row, so at least $m$ choices remain. The relative order of the chosen columns gives an avoiding permutation since a copy of $P$ among the selected ones would also be a copy on the board. Given this permutation and the set of chosen columns, we recover the choice in each row. If the permutation takes $i$ to $j$, the $i$th selected row uses the $j$th smallest of those columns. Thus we have at least $m^m/\binom Nm$ avoiding permutations of length $m$. The number of avoiders of length $m$ is at most $L(P)^m$. Thus using $\binom Nm\le (3N/m)^m$ and taking $m$th roots gives

$$
L(P)\ge \frac{m^2}{3N}=\frac{2^{4h-4}}3\ge 2^h.
$$

In [LowerCount.lean](Maximal/LowerCount.lean), `log_lower_of_cells` combines the bounds. For $h\ge2$ it suffices to use $2^h$ for both limits. The same conclusion holds for every pattern containing $P$, since every board avoiding $P$ also avoids any such pattern. We use this observation again in Section 7.

To recover a bound on $d(P)$, let $t=\max\{1,\min\{\log c(P),\log L(P)\}\}$ and $h=\lceil2t\rceil$. Then $h\log2>t$, so the two lower bounds cannot both hold. Thus $d(P)\le2048h\le6144t$ since $h\le3t$. This is [`density_le_log`](Maximal/LowerDensity.lean). Both logarithms are nonnegative for $k\ge2$, so [`Lower.occupied_limits`](Maximal/LowerOccupancy.lean) gives $d(P)\le6144(1+\min\{\log c(P),\log L(P)\})$.

### The uniform upper bound

The transfer estimate in [Transfer.lean](Maximal/Transfer.lean) turns a density bound at one size into a linear bound at every size. Thus to bound both limits it suffices to find $P$ in every $u\times u$ zero-one matrix with at most $\eta u^2$ zeros for a suitable order $u$ and $0<\eta<1$. This is `Forces P u η` in [Basic.lean](Maximal/Basic.lean). We call the matrix the host.

In Section 3 we assign each row interval $R$ and column interval $C$ of $P$ an interval $I_R$ of host rows and an interval $J_C$ of host columns, respectively. Let $t_{RC}$ count the points of $P$ in $R\times C$. In [Mass.lean](Maximal/Mass.lean), `wt` gives $\sqrt{t_{RC}}$. In [WindowDefs.lean](Maximal/WindowDefs.lean), `density` gives $p(Q)$, the fraction of zeros in a host rectangle $Q$ plus $\eta$. The product $W_{RC}=\sqrt{t_{RC}}\,p(I_R\times J_C)$ is the weight in the paper. We must control every row and column sum as we cut the pattern into smaller intervals.

In Lemma 4 we divide each interval into $b\ge2$ equal consecutive subintervals, its children. The $b^2$ products of a row child and a column child are the children of the rectangle. Put $T=\lceil 2b^2\log(2/\eta)\rceil$. We require the host interval lengths to be divisible by $b^T$ at each step. In [WindowWalk.lean](Maximal/WindowWalk.lean), `Window.law` chooses a child uniformly at each step down to a given depth. The distribution `Window.pick` averages these laws over depths $0,\ldots,T-1$. We make independent choices $X_R$ in $I_R$ and $Y_C$ in $J_C$. For each $X_R$ of positive probability, [`Window.pick_lengths`](Maximal/WindowLengths.lean) gives an integer $1\le j\le T$ such that the children of $X_R$ are consecutive subintervals of $I_R$ of length $|I_R|/b^j$. The proof takes $j=i+1$ for a depth $i$ at which $X_R$ has positive probability. The same holds on the column axis.

For fixed $R,C$ put $Q=X_R\times Y_C$ and $f=p(Q)$. Write $g_1,\ldots,g_{b^2}$ for the values of $p$ on the children of $Q$, and let $h_{RC}$ be the largest. As in Lemma 4 let $\phi(x)=x\log x$ and let $\Delta$ be the average of the $\phi(g_i)$ minus $\phi(f)$. The tangent line to $\phi$ at $a>0$ is $\ell_a(x)=(1+\log a)x-a$. In [WindowEntropy.lean](Maximal/WindowEntropy.lean), `tangent` proves $\phi(x)\ge\ell_a(x)$ using the convexity of $\phi$ and its derivative $1+\log a$ at $a$.

The $g_i$ have mean $f$ since the children have equal area. Thus the tangent values $\ell_f(g_i)$ have mean $\phi(f)$. In `Window.max_child` we write $b^2\Delta$ as the sum of the nonnegative differences $\phi(g_i)-\ell_f(g_i)$. The term for $h_{RC}$ alone suffices. In `tilt` we use the tangent at $ef$ to obtain

$$
\phi(h_{RC})-\ell_f(h_{RC})\ge\ell_{ef}(h_{RC})-\ell_f(h_{RC})
=h_{RC}-(e-1)f\ge h_{RC}-2f.
$$

It follows that $h_{RC}\le 2f+b^2\Delta$. To average this bound put $p_0=p(I_R\times J_C)$ and let $F(i,j)$ be the average of $\phi(p)$ over the rectangles at depths $i,j$ in $I_R\times J_C$. At each depth pair these rectangles have equal area and cover the whole rectangle without overlap. Thus the mean of $p$ is $p_0$, giving $\mathbb E f=p_0$. By convexity the average of $\phi(p)$ is at least $\phi$ of the average of $p$. This gives $F(i,j)\ge\phi(p_0)$ in [`pair_bounds`](Maximal/WindowLevel.lean). Since $\eta\le p\le1+\eta<2$, averaging $p\log p\le p\log 2$ gives $F(i,j)\le p_0\log 2$.

Every rectangle at depths $i+1,j+1$ occurs exactly once among the children of the rectangles at depths $i,j$. Thus the mean of $\Delta$ at fixed depths $i,j<T$ is $F(i+1,j+1)-F(i,j)$. Summing over depth pairs gives $T^2\mathbb E\Delta$.

In [`Window.telescope`](Maximal/WindowEntropy.lean) the terms we add have both indices in $1,\ldots,T$ and the terms we subtract have both indices in $0,\ldots,T-1$. The $(T-1)^2$ terms with both indices in $1,\ldots,T-1$ cancel. This leaves $T^2-(T-1)^2=2T-1$ terms in each sum. By the bounds on $F$,

$$
T^2\mathbb E\Delta\le(2T-1)\bigl(p_0\log 2-\phi(p_0)\bigr)\le 2T p_0\log(2/\eta).
$$

The last inequality uses $p_0\ge\eta$. Since $T\ge2b^2\log(2/\eta)$, we get $b^2\mathbb E\Delta\le p_0$. Thus [`Window.average_bound`](Maximal/WindowAverage.lean) gives $\mathbb E h_{RC}\le 2p_0+p_0=3p_0$.

### Choosing the rows and columns

In Lemma 5 we want to choose one row vector from each of several lists. All entries are nonnegative. If we sample each list according to its given probabilities, every row sum and every column sum has expectation at most $B$ for some $B>0$. A choice that works for one column may be bad for another. We need one choice that works for all of them.

In [`select_rows`](Maximal/WindowChoice.lean) we first discard vectors of zero probability and vectors with row sum greater than $2B$. At least half the probability remains in each list by Markov’s inequality. Dividing by the retained probability at most doubles the expectation of each entry, since the entries are nonnegative. Thus the new expected column sums are at most $2B$.

The multicolour discrepancy bound used in the paper lets us keep each column sum close to its expectation. If the sum of the absolute values of the entries of each vector is at most $U$, we can choose one vector per list so that the error in every column sum is at most $2U$ in absolute value.

The paper cites the rational case of this bound. In [WindowRounding.lean](Maximal/WindowRounding.lean), `rational_discrepancy` proves it by varying the probabilities while keeping the expected sums fixed in the columns where the error could still exceed $2U$.

To pass to real data, fix a choice of one vector per list. The largest absolute column error is a continuous function of the entries and probabilities. Taking the minimum over all choices preserves continuity since there are finitely many choices. The maximum of the sums of absolute values is continuous for the same reason. In `real_discrepancy_bound` we approximate the entries by rationals and the probabilities by positive rationals. In each list we divide the approximating probabilities by their sum. This sum tends to one, so the normalized probabilities still converge to the original ones. We can now take limits in the rational inequality.

To apply this bound the lists must have the same length. In `select_rows` we take the larger of two and the longest retained length. In each shorter list `pad_list` repeats one vector and divides its probability equally among all its copies, including the original. This preserves the mean, and choosing any copy gives an original choice of positive probability.

Each retained vector has nonnegative entries and row sum at most $2B$, so we can take $U=2B$. Thus the error in each column sum is at most $4B$. Adding this to the expected sum gives the bound $2B+4B=6B$. The row sums were already at most $2B$.

### Cutting the pattern and forcing a copy

For Lemma 6 of Section 4 let $A>0$ bound all row and column sums of $W$, and put $H_{RC}=\sqrt{t_{RC}}\,h_{RC}$. By Lemma 4 we have $\mathbb E H_{RC}\le3W_{RC}$. Thus $3A$ bounds all row and column sums of $\mathbb E H$.

In [`host_windows`](Maximal/Window.lean) each possible choice of $X_R$ gives one row vector. Its entry in column $C$ is the average of $H_{RC}$ over $Y_C$. Averaging the row vector over $X_R$ gives row $R$ of $\mathbb E H$. With $B=3A$, `select_rows` chooses one $X_R$ per row so that the array of averages over the $Y_C$ has row and column sums at most $6\cdot3A=18A$. With these $X_R$ fixed, each $Y_C$ gives a whole column of $H$. We apply `select_rows` to the transpose with $B=18A$ to choose all $Y_C$. Now $M=108A$ bounds the row and column sums of $H$.

When we cut a pattern interval into parts, we assign the parts in order to distinct children of the chosen host subinterval. The host rectangle for each new cell is therefore one of the $b^2$ children used to define $h_{RC}$. How should we choose the cuts to keep the new row and column sums small?

In [Mass.lean](Maximal/Mass.lean), `mass` divides $H_{RC}$ equally among the points of the cell $R\times C$. Write $\mu(x)$ for the share of a point $x$. Then $H_{RC}\mu(x)=h_{RC}^2$ by `mass_point`. For a new cell $r\times c$ inside $R\times C$, the assigned host rectangle has $p\le h_{RC}$. Summing $H_{RC}\mu(x)=h_{RC}^2$ over its $t_{rc}$ points gives the equality in

$$
(W'_{rc})^2\le t_{rc}h_{RC}^2=H_{RC}\mu(r\times c),
$$

where $\mu(r\times c)$ is the total mass of its points. This summation is `child_identity` in Lean. For a fixed $r$, [`refined_row`](Maximal/Row.lean) takes square roots and sums over the new column intervals. By Cauchy–Schwarz the square of the new row sum is at most $bM\mu(r)$. Each $H_{RC}$ occurs once per child of $C$, giving the factor $b$, and the new cells partition the points of $r$. Thus $\mu(r)\le4M/b$ gives a row sum of at most $2M=216A$. A singleton has at most one nonzero entry, bounded by $H_{RC}\le M$ for the cell containing its point. We use the same argument for columns.

For each interval $S$ of the pattern we give its points consecutive segments of lengths $1/|S|+\mu(x)/M$. Their total length is $1+\mu(S)/M\le2$ by `mass_sum`. Divide $[0,2)$ into $b$ equal intervals. In [`midpoint_cut`](Maximal/Cuts.lean) a midpoint at $y$ gives the child label $\lfloor by/2\rfloor$, starting at zero.

For example, in Figure 1 of the paper we have $|R|=8$ and the two masses are $5M/32$ and $M/32$. Adding $1/8$ to each mass divided by $M$ gives $9/32$ and $5/32$. The first four segments have lengths $9/32,5/32,5/32,9/32$. To find a midpoint we add half the length of its own segment to the total length of all preceding segments. Thus the third midpoint is $9/32+5/32+5/64=33/64$ and the fourth is $9/32+5/32+5/32+9/64=47/64$. Both lie in $[1/2,3/4)$, so with $b=8$ they give label 2, the third child of $X_R$.

If a part $s$ has at least two points, the first and last midpoints span at least half the total length of all segments in $s$ by `span_center`. The midpoints lie in the same interval of length $2/b$, so $|s|/|S|+\mu(s)/M\le4/b$. This gives both bounds required in [Split.lean](Maximal/Split.lean). We apply `cut_axis` twice to the points indexed by their rows. The identity orders them by row, and $P$ orders them by column. Unused children keep their labels and have no points.

The statement [`cut_step`](Maximal/Iteration.lean) puts the conclusions of Lemma 6 together. The same cut gives the size bound on the new parts, the order and exact lengths of their host intervals, and the bound $216A$ on every new row and column sum.

### Iterating the cut

In Section 5, [`force_of_budgets`](Maximal/Force.lean) starts with one interval on each axis and a host of order $u=b^{DT}$. To apply [`iterate_cuts`](Maximal/Iteration.lean) it suffices that

$$
k\cdot4^D\le b^D\qquad\text{and}\qquad 216^D\cdot 2\eta\sqrt{k}<1.
$$

With $d$ cuts left, `SizeBudget` in [Embedding.lean](Maximal/Embedding.lean) requires each nonsingleton part of size $m$ to satisfy $m4^d\le b^d$. This holds initially by the first inequality. Each new nonsingleton has size at most $4m/b$, so the condition holds with $d-1$ cuts left. Meanwhile each host interval length remains divisible by $b^{(d-1)T}$ since each cut divides the length by at most $T$ factors of $b$.

When $d=0$, the size bound gives $m\le1$, so each used part is a singleton. The initial weight is at most $2\eta\sqrt{k}$ and each cut multiplies the bound on the sums by $216$. Thus the second inequality keeps the final sums below one. Each weight is nonnegative, so each occupied cell has $p$ at most its row sum and thus less than one. Hence its host rectangle contains a one. In [`finish`](Maximal/Embedding.lean) we select one such entry per point. The order of the assigned intervals gives the two strictly increasing maps witnessing containment.

For $x\ge1$ with $x^2\ge\log k$, [`parameters`](Maximal/Parameters.lean) takes $D=\lceil x\rceil$, $b=4\lceil e^x\rceil$ and $\eta=1/(4\sqrt{k}\cdot216^D)$. Thus $(b/4)^D\ge e^{x^2}\ge k$ and the final bound on the sums is $1/2$.

To estimate the host size, `parameters` first gives $\log(2/\eta)\le440x^2$. Since $b\le8e^x$, we have $T\le56321e^{2x}x^2$. Using $D\le2x$ and $\log b\le9x$ now gives $\log u=DT\log b\le1013778e^{2x}x^4$.

The paper cites Cibulka and Kynčl to pass from one host size to a linear bound at every size. For $u\ge2$ and $0<\eta\le1/4$, [`transfer`](Maximal/Transfer.lean) proves that `Forces P u η` gives a linear bound with coefficient $\exp(100(\log u)^2/\eta)$. The choices in `parameters` bound this coefficient by $\exp(\sqrt{k}\exp(2000x))$, giving `matrix_upper` in [Upper.lean](Maximal/Upper.lean). In [TransferUpper.lean](Maximal/TransferUpper.lean), `SW_upper` turns a linear bound with coefficient $C\ge1$ into $L(P)\le2^{64}C^2$ by counting the possible sets of occupied blocks. Taking $x=\sqrt{\log k}$ for sufficiently large $k$ gives Theorem 1 with $K=2100$ in `uniform_upper`.

### Counting the exceptions

In Section 6 we count the forbidden patterns themselves. Suppose at least one of $\log c(P)$ and $\log L(P)$ is at most $t$, where $t\ge1$. Put $h=\lceil2t\rceil$. If a $j\times j$ grid has more than $2048h(2j)$ occupied cells, then both logarithms are at least $h\log 2>t$. Thus at most $Dj$ cells are occupied, where $D=4096h$. For the count we need only grids with the same cuts on both axes, since we will group the intervals in exactly the same way on each axis. This is the bound in [`Lower.sparse_log`](Maximal/LowerCount.lean).

If $D>k$, the total number of patterns is $k!\le k^k\le D^k$. Otherwise [`Transfer.divide`](Maximal/Transfer.lean) divides each axis into $m=\lceil k/D\rceil$ intervals of length $D$ except possibly the last. Since $Dm\le k+D\le2k$, at most $2k$ cells are occupied. Each has at most $D^2$ positions.

First we count the possible sets of occupied cells. In [TransferUpper.lean](Maximal/TransferUpper.lean), `board_count` gives at most $2^{16Dj}$ such sets for a $j\times j$ grid. For $j<4$ it suffices to count all $2^{j^2}$ subsets. For $j\ge4$, group consecutive grid rows in fours, allowing a shorter last group, and do the same for columns. The smaller grid has $\ell=\lceil j/4\rceil\le j/2$ intervals on each axis. By induction there are at most $2^{16D\ell}$ sets for this grid. Each of its at most $D\ell$ occupied cells has at most 16 children. One bit per child specifies which children are occupied. Thus each set gives at most $2^{16D\ell}$ sets for the original grid. Multiplying the bounds gives at most $2^{16Dj}$.

Taking $j=m$ gives at most $2^{32k}$ sets. For each set, `perm_count` counts all choices of $k$ positions among at most $2kD^2$ positions. The binomial estimate in `choose_le` gives at most $(6D^2)^k$ choices per set. Since $D\le12288t$, [`small_bound`](Maximal/LowerCount.lean) gives at most $(2^{64}t^2)^k$ patterns.

### What happens for a typical pattern?

For $k\ge2^{68}$ take $t=\sqrt k/2^{34}$, so $t\ge1$ and $2^{64}t^2=k/16$. Since $k!\ge(k/e)^k\ge(k/3)^k$, the fraction of patterns with at least one logarithm at most $t$ is at most

$$
\frac{(k/16)^k}{k!}\le(3/16)^k\le2^{-k}.
$$

In particular, there is a pattern for which both logarithms exceed $t$. This is [`large_witness`](Maximal/Typical.lean). It gives the lower bound for both maxima. For each pattern outside the exceptional set, dividing the upper bound in Theorem 1 on either logarithm by $t$ gives the factor $\exp(O(\sqrt{\log k}))$ in the introduction.

### Many patterns with both limits small

For the lower bound, fix $0<\alpha<1/2$ and require *both* logarithms to be at most $k^\alpha$. For any fixed $0<\beta<2\alpha$ put $m=\lfloor k^\beta\rfloor$ and write $k-1=qm+s$ with $0\le s<m$. In [Corner.lean](Maximal/Corner.lean) we start with the identity of order $s+1$ and prepend $q$ blocks of order $m+1$, sharing a corner at each step. If $s=0$, the identity is just the last corner. In each full block we assign the $r=m-1$ interior columns to the $r$ interior rows in any order. We can recover these choices from the interiors, so we get exactly $(r!)^q$ patterns.

By [`Corner.corner`](Maximal/Corner.lean) we can add the linear bounds for two blocks joined at a corner. In [CornerUpper.lean](Maximal/CornerUpper.lean) the bound from `matrix_upper` for each full block has coefficient

$$
C=\exp\bigl(\sqrt{m+1}\exp(2000\sqrt{\log k})\bigr).
$$

This also works for the identity of order $s+1$ since a board avoiding it avoids the identity of order $m+1$. Adding the bounds gives $c(P)\le(q+1)C\le kC$.

Since $m=\lfloor k^\beta\rfloor$ and $\exp(2000\sqrt{\log k})=k^{o(1)}$, we have $\log C=k^{\beta/2+o(1)}$. Thus $\log k+\log C=o(k^\alpha)$ since $\beta/2<\alpha$. Using $L(P)\le2^{64}c(P)^2$, we get both logarithms at most $k^\alpha$ for all sufficiently large $k$. This is [`block_family`](Maximal/Blocks.lean).

The interiors of the full blocks account for $qr=k-1-s-q$ rows. Since $s<m$ and $q\le k/m$, their fraction $qr/k$ tends to one by [`interior_fraction`](Maximal/CornerLower.lean). Also $\log r=\beta\log k+o(1)$. Applying [Stirling’s estimate](Maximal/GridRate.lean) to $r!$ and $k!$ in `block_rate` gives

$$
\frac{q\log(r!)}{\log(k!)}\longrightarrow\beta.
$$

In [Counting.lean](Maximal/Counting.lean), `upper_count_rate` gives the limit $2\alpha$ for the corresponding ratio with $(2^{64}k^{2\alpha})^k$ in place of $(r!)^q$. We can take $\beta$ arbitrarily close to $2\alpha$. The count for either limit alone lies between the counts for both limits and for at least one. Thus `factorial_exponents` gives the same exponent $2\alpha$ for all four counts.

### When every cell is occupied

For $k=m^2$, [LowerEquality.lean](Maximal/LowerEquality.lean) shows that $d(P)=m/2$ exactly when every cell in the equal $m\times m$ grid has one point. [Grid.lean](Maximal/Grid.lean) counts these patterns. Their proportion is $\exp(-k+o(k))$ by [`full_grid_rate`](Maximal/Results.lean). We do not know which patterns maximize the limits themselves.

For $m\ge2$, the proof of [`grid_upper`](Maximal/GridBound.lean) gives the bound $O(m(\log m)^2)$ on both logarithms for these patterns. Start with a host of order $4m^2$ with at most $m^3/8$ zeros. On each axis at least $m$ of its $2m$ consecutive strips of width $2m$ have at most $m^2/8$ zeros. Indeed, more than $m$ strips with more than $m^2/8$ zeros each would exceed the total allowed. Choose $m$ such strips with at most $m^2/8$ zeros on each axis.

In each chosen strip allow the corresponding pattern interval to start at any of the first $m$ positions. A zero excludes at most one pair of translations since the pattern has just one point in the cell. Choose each row translation uniformly. A zero can rule out a column translation only for one row translation, so it does so with probability at most $1/m$. Each chosen strip on either axis contains at most $m^2/8$ zeros. Thus the expected number of exclusions in the strip, counted with multiplicity, is at most $m/8$. In [GridBoundChoice.lean](Maximal/GridBoundChoice.lean), `Bands.translation` uses `select_rows` to choose the row translations so that at most $6m/8<m$ translations are excluded in each column strip. Each column strip can now use an allowed translation. The resulting copy gives the density bound `Bands.forcing`.

### Fixing the odd positions

Suppose $P$ has length $2n$ and fixes every odd position. The even positions must contain the even values, so $P(2i)=2Q(i)$ defines a permutation $Q$ of length $n$. The construction is in [GridInterleave.lean](Maximal/GridInterleave.lean). Lean numbers positions from zero, so index 0 in each pair corresponds to an odd position in the paper. All we use about $P$ is that it contains $Q$. Thus [`Lower.onEven`](Maximal/LowerScatter.lean) allows any permutation of the odd values in the odd positions.

For each ordered pair of distinct points of $Q$, form the difference vector $(i-j,Q(i)-Q(j))$ of their coordinates. Let $D\ge1$ bound the number of times any one vector occurs. We want to find a grid with many occupied cells.

Divide each axis into intervals of length $s$ except possibly the last. In each occupied cell, pair each point except the first in row order with that first point. If $z$ cells are occupied, `otherPairs_card` gives $n-z$ pairs. The first coordinate of each ordered pair is the point other than the representative. These points are distinct, so the pairs are distinct. Since each pair lies in a single cell, all the differences lie in $[-s,s]^2$, which contains at most $9s^2$ integer vectors. Thus $n-z\le9Ds^2$.

For $D=n^{o(1)}$, the quantity $n/D$ tends to infinity. For all sufficiently large $n$ take $s=\lfloor\sqrt{n/(18D)}\rfloor\ge1$. Then $9Ds^2\le n/2$, so $z\ge n/2$. There are at most $2n/s$ intervals on each axis. Hence `scattered_density` gives $d(Q)\ge(n/2)/(4n/s)=s/8$.

Let $v$ be the smaller of $\log c(Q)$ and $\log L(Q)$. By [`density_le_log`](Maximal/LowerDensity.lean) we have $s/8\le d(Q)\le6144\max\{1,v\}$. Once $s>8\cdot6144=49152$, this forces $v\ge s/49152$. Every matrix or permutation avoiding $Q$ also avoids $P$, so `scattered_lower` gives the same bound for $P$.

Since $s=(2n)^{1/2+o(1)}$, combining the lower bound with the upper bound for patterns of length $2n$ gives exponent $1/2$ for both logarithms in [`scattered_exponents`](Maximal/LowerRate.lean).

In particular this covers the scattered permutations of Cibulka and Kynčl, for which $D<4\log_2 n/\log_2\log_2 n$. The denominator is eventually at least one, and $\log n=o(n^\varepsilon)$ for every $\varepsilon>0$. Thus the stated threshold gives the required subpolynomial bound in [`scattered_threshold`](Maximal/LowerRate.lean).

## About this formalization

Jesse Geneson, [*The maximum and typical Stanley–Wilf limits have the same exponent*](https://www.researchgate.net/publication/419575301_The_maximum_and_typical_Stanley-Wilf_limits_have_the_same_exponent), ResearchGate preprint, December 2026.

We developed this formalization along with the paper. It uses Mathlib and does not depend on an earlier formalization of these results. The bounds used in place of citations are proved in the project. The constants in those bounds need only suffice for the two theorems. In particular, we use $2^{64}$ in place of the published constant $2.88$ in the upper bound on $L(P)/c(P)^2$.

The Lean project is available under the [Apache License 2.0](LICENSE).

## Use of AI-assisted tools

I used Codex to assist with exploring and developing proofs, searching the literature, writing and checking Lean code, and preparing the manuscript.
