# Saturation by degree-monotone paths

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 31 December 2026 UTC**

[Problem 15 of Žarko Ranđelović](https://arxiv.org/pdf/2612.26514#page=12) asks whether $\lim_{n\to\infty} h(n,k)/n$ exists and what it equals. Here $h(n,k)$ is the minimum edge count of an $n$-vertex graph in which inserting any missing edge creates a path of order $k$ with nondecreasing degrees. The original graph contains no such path. Paths are simple, their order counts vertices, and both endpoint degrees change on insertion.

The [limit exists](PROOF.md) for every fixed $k\ge2$. For $k\ge7$ it equals the infimum of the densities of connected ready saturated graphs. The [general estimates](bounds/PROOF.md) provide the component criterion and the starting bounds. The values for $k=2,3,4,5,6$ are $0,1/2,1,7/6,5/4$ respectively. The next four are $32/23,1025/718,455/316,9710/6707$. For all $k\ge11$ the value is $(60X-25)/(41X-12)$, where $X=3\cdot2^{a-1}$ for $k-4=2a$ and $X=2^{a+1}$ for $k-4=2a+1$.

[DegreeMonotoneLimit.lean](../../lean/DegreeMonotoneLimit.lean) proves the limit argument for $k\ge7$ under [three graph-theoretic hypotheses](FORMAL.md). The [order-eight formalization](eight/finite/FORMAL.md) proves the arithmetic of the eventual formula under separate graph-theoretic hypotheses.

## Order seven

The [small orders](seven/small/PROOF.md) and the formula below determine **every order for paths of seven vertices**. Below seven vertices only the complete graph qualifies. From 7 through 22 the minimum sizes are $12,15,15,17,18,18,20,21,22,24,25,27,27,30,30,32$. The [graphs](seven/small/examples.txt) have [explicit witnesses](seven/small/paths.txt) for all 1,383 insertions.

For $n\ge23$, start with $\lceil32n/23\rceil$. Add one edge if $n\bmod23$ is in $\{2,4,5,9,10,15,17,20\}$ or if $n$ is 29 or 39. This gives the exact value. The periodic formula without exceptions starts at 40.

The [density proof](seven/PROOF.md) supplies the structural lemmas for the [finite reduction](residues/REDUCTION.md) and the [excess bounds](residues/EXCESS.md). The [residue argument](residues/PROOF.md) combines them with the constructions. The [gap argument](seven/GAP.md) is an alternative route for sufficiently large orders.

## Order eight

For $n\ge20$ the answer lies between $\lceil1025n/718\rceil$ and that number plus one. In particular the limit is $1025/718$ and equality holds for all positive multiples of 718. The [block argument](eight/PROOF.md) and [equality analysis](eight/EQUALITY.md) describe the extremal construction. The [finite reduction](eight/finite/PROOF.md) removes the readiness assumption for large orders. The [sharper cutoff](eight/finite/CUTOFF.md) treats the remaining cases down to 34. The [padding constructions](eight/PADDING.md) provide further exact values. For $n\ge364$ the [additional constructions](eight/finite/STARS.md) give the lower value in 592 of the 718 residue classes. The [rigidity argument](eight/finite/NEAR.md) gives the upper value in another 67 classes from $n=34$ onward. The [count through excess 135](eight/finite/COUNT.md) gives 30 more classes with the upper value. The [full count](eight/finite/ALL.md) settles the last 29. Set $C=\lceil1025n/718\rceil$ and $a=718C-1025n$. For $n\ge157$, $h(n,8)=C$ if $a\ge c_{a\bmod5}$, where $(c_0,c_1,c_2,c_3,c_4)=(0,136,252,168,84)$. Otherwise $h(n,8)=C+1$.

The [sharp starting order](eight/finite/SHARP.md) is **157**. The same formula works for every $n\ge157$, and $h(156,8)=224$ where the formula would give 223. The [five progressions](eight/finite/PROGRESSIONS.md) use seven more ready blocks. The implication $a<c_{a\bmod5}\Rightarrow h(n,8)=C+1$ holds for every $n\ge34$.

The [smaller orders](eight/finite/SMALL.md) and [local bounds](eight/finite/local/TABLE.md) give all values from $n=20$ onward. From 20 to 156 the answer is $C+1$ at 22, 145, 152 and on three progressions of step seven, $20$ through $118$, $23$ through $156$ and $25$ through $130$. This gives 54 orders at $C+1$ and 83 at $C$.

The [small-order enumeration](eight/finite/local/tiny/PROOF.md) completes **every order for paths of eight vertices**. Below eight vertices only the complete graph qualifies. In order from 8 through 19 the exact minimum sizes are $19,19,16,21,22,21,22,24,25,26,27,29$. There are [explicit graphs](eight/finite/local/tiny/examples.txt) and [path certificates](eight/finite/local/tiny/paths.txt) for all 813 missing edges.

## Order nine

The [order-nine lower bound](large/NINE.md) and [equal-depth trees](large/PROOF.md) give
\[
 \lim_{n\to\infty}\frac{h(n,9)}n=\frac{455}{316}.
\]
Every ready saturated graph satisfies $316e\ge455n$. The graph on $316$ vertices with $455$ edges attains equality. In fact the [finite lower bound](large/TEN-FINITE.md) gives $316e\ge455n$ whenever $n\ge42$, so $h(316m,9)=455m$ for every positive integer $m$.

## Order ten

Throughout the next five sections, equality means that $h(n,k)$ equals the limiting density times $n$ before rounding.

The [lower bound](large/TEN.md) and [construction](large/TEN-BLOCK.md) give
\[
              \lim_{n\to\infty}\frac{h(n,10)}n=\frac{9710}{6707}.
\]
The [finite bound](large/TEN-FINITE.md) gives $6707e\ge9710n$ for $n\ge48$. [Equality](large/TEN-EQUALITY.md) holds precisely when $26828\mid n$. The [graph on 26,828 vertices](large/TEN-WITNESS.md) has 38,840 edges. Its [checker](large/ten_graph.py) covers all 359,818,538 missing edges using single-vertex witnesses and 122,505 separate insertion witnesses. This gives a strictly smaller ratio than the equal-depth trees at this order.

## Order eleven

The [order-eleven bound](large/ELEVEN.md) gives the exact limit $935/644$. In fact $644e\ge935n$ for [every $k\ge11$ and $n\ge52$](large/ELEVEN-FINITE.md). In this range [equality](large/ELEVEN-STRICT.md) requires $k=11$ and holds exactly when $644\mid n$. Every equality graph has the same components induced by the fours as the diameter-seven tree construction.

## Order twelve

The [order-twelve bound](large/TWELVE.md) and diameter-eight trees give the exact limit $1415/972$. The [finite estimate](large/TWELVE-FINITE.md) gives $972e\ge1415n$ for all $k\ge12$ and $n\ge57$, with a stronger $79e\ge116n$ at maximum degree four with at least three vertices of degree four. [Equality in the first bound](large/TWELVE-STRICT.md) requires $k=12$ and occurs precisely at the positive multiples of $972$.

## Order thirteen

The [diameter-nine bound](large/THIRTEEN.md) and the tree construction give the exact limit $379/260$. The [finite inequality](large/THIRTEEN-FINITE.md) gives $260e\ge379n$ for $k\ge13$ and $n\ge60$. [Equality](large/THIRTEEN-STRICT.md) for positive $n$ requires $k=13$ and holds precisely for $n=260u$ with $u\ge2$. A single tree cannot attain this density.

## Orders fourteen and above

For $D=k-4$, let $X$ be the number of leaves in a full tree of maximum degree three and diameter $D$, branching at every vertex short of the outer level. Put $t=X-2$. Then
\[
 X=\begin{cases}3\cdot 2^{a-1}&D=2a,\\2^{a+1}&D=2a+1,\end{cases}
 \qquad
 \lim_{n\to\infty}\frac{h(n,k)}{n}
 =\rho_k=\frac{60X-25}{41X-12}.
\]
The [lower bound and equality theorem](large/UNIFORM-FINITE.md) give $h(n,k)\ge\lceil\rho_k n\rceil$ for $n\ge69$. For every positive $n$, equality with $\rho_k n$ itself holds exactly when $n=u(41X-12)/5$ for an integer $u\ge2$ with $5\mid u(X-2)$. These formulas for the limit and the exact equality sizes also agree with orders eleven through thirteen.

The proof assigns [weights and charges](large/UNIFORM.md) using the [structural lemmas](large/LOWER.md) and [prefix estimates](large/DEPTH.md). It treats [components with cycles](large/UNIFORM-BLOCKS.md) separately. In a [tree of degree-four vertices](large/UNIFORM-TREES.md), the longest paths entering from below determine a center. Completing the tree about this center measures the cost of any missing branches. The [construction](large/PROOF.md) and [rings](large/RINGS.md) realize the ratio. The [finite upper bound](large/LINEAR.md) gives $h(n,k)\le\rho_k n+40(k-1)$ for $n\ge15(k-2)$.

## Equality in restricted classes

For $k\ge9$ the tree ratio $\rho_k$ is optimal in two restricted classes. In the [first](large/FOREST.md), each degree-two vertex has two cubic neighbors, every cubic has two neighbors of degree two and one of degree four, and all vertices of degree at least five see only fours. The [cycle argument](large/CYCLES.md) removes the forest hypothesis in this class. For graphs of order at least three this needs saturation alone. In the [second](large/SUPPORT.md), the cubic vertices may form paths or cycles, with the additional readiness and tree hypotheses stated there. In both classes, equality occurs [exactly at orders](large/RINGS.md) $u(41t+70)/5$ with $u\ge2$ an integer and $5\mid ut$. For example, at $k=10$ this gives every multiple of 96 starting at 192. Necessity here concerns only the two restricted classes.

## Checks

Run all 68 finite checks from this directory in both interpreter modes. The small-order searches require C11 and C++17 compilers (Clang or GCC) available as `cc` and `c++`. Both build in temporary directories. The checks cover constructions, numerical bounds and tables used in the proofs.

~~~sh
python3.13 -IB verify.py
python3.13 -IBO verify.py
~~~

To run individual checks with Python 3.11 or later, use the following commands.

~~~sh
python3 -B check.py
(cd bounds && python3 -B check.py)
(cd large && python3 -B balances.py && python3 -B verify_blocks.py && python3 -B padding.py)
(cd large && python3 -B strong.py && python3 -B forest.py && python3 -B cycles.py && python3 -B support.py && python3 -B nine.py)
(cd large && python3 -B depth.py && python3 -B slots.py && python3 -B rings.py)
(cd large && python3 -B ten_costs.py && python3 -B ten_graph.py && python3 -B eleven_costs.py && python3 -B twelve_costs.py && python3 -B thirteen_costs.py && python3 -B uniform_costs.py)
(cd seven && python3 -B check.py)
(cd seven/small && python3 -B certify.py && python3 -B first.py && python3 -B lower.py && python3 -B twenty.py)
(cd residues && python3 -B check.py && python3 -B verify_table.py)
(cd eight && python3 -B check.py && python3 -B balances.py && python3 -B padding.py)
(cd eight/finite && python3 -B blocks.py && python3 -B charges.py && python3 -B cutoff.py && python3 -B crosscheck.py)
(cd eight/finite && python3 -B families.py && python3 -B witnesses.py && python3 -B residue.py)
(cd eight/finite && python3 -B lower135.py && python3 -B nonpeak135.py && python3 -B count135.py)
(cd eight/finite && python3 -B apex247.py && python3 -B cubic247.py && python3 -B clusters247.py && python3 -B residue247.py)
(cd eight/finite && python3 -B small_witnesses.py && python3 -B short_orders.py && python3 -B two.py)
(cd eight/finite && python3 -B small_table.py && python3 -B four_gap.py && python3 -B line_two.py && python3 -B line_two_blocks.py && python3 -B ten_cycle.py && python3 -B triangle_blocks.py)
(cd eight/finite && python3 -B two_peaks.py && python3 -B three_top.py && python3 -B three_groups.py && python3 -B line_three.py)
(cd eight/finite/local && python3 -B subcubic.py && python3 -B deficit_three.py && python3 -B deficit_two.py && python3 -B many.py)
(cd eight/finite/local && python3 -B one_triangle.py && python3 -B four_small.py && python3 -B cores.py && python3 -B construct.py)
(cd eight/finite/local && python3 -B construct_verify.py && python3 -B table.py)
(cd eight/finite/local/tiny && python3 -B certify.py && python3 -B search.py)
~~~
