# Saturation by degree-monotone paths

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 29 December 2026 UTC**

[Problem 15 of Žarko Ranđelović](https://arxiv.org/pdf/2612.26514#page=12) asks whether $\lim_{n\to\infty} h(n,k)/n$ exists and what it equals. Here $h(n,k)$ is the minimum edge count of an $n$-vertex graph in which inserting any missing edge creates a path of order $k$ with nondecreasing degrees. The original graph contains no such path. Paths are simple, their order counts vertices, and both endpoint degrees change on insertion.

The [limit exists](PROOF.md) for every fixed $k\ge2$. For $k\ge7$ it equals the infimum of the densities of connected ready saturated graphs. The [general estimates](bounds/PROOF.md) provide the component criterion and the starting bounds. The numerical value is not determined in general.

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
Every ready saturated graph satisfies $316e\ge455n$. The graph on $316$ vertices with $455$ edges attains equality. The [component theorem](PROOF.md) transfers the bound to the unrestricted limit. These statements leave the finite minimum for general $n$ open.

## Orders ten and above

For $k\ge10$ write $D=k-4$, and set $t=3\cdot2^{a-1}-2$ when $D=2a$ or $t=2^{a+1}-2$ when $D=2a+1$. The [structural argument](large/LOWER.md), [conservation argument](large/STRONG.md), [prefix estimates](large/DEPTH.md) and [tree construction](large/PROOF.md) give
\[
 \begin{cases}950/657&k=10,\\425/293&k\ge11\end{cases}\ \le \lim_{n\to\infty}\frac{h(n,k)}n
 \le \rho_k=\frac{60t+95}{41t+70}<\frac{60}{41}.
\]
For instance $\rho_{10}=139/96$. The [uniform bound](large/LINEAR.md) gives $h(n,k)\le\rho_k n+40(k-1)$ for $n\ge15(k-2)$. The lower estimate uses ready components and the limit theorem. It leaves the exact value for unrestricted graphs open. These are written proofs with finite checks.

## Equality in restricted classes

For $k\ge9$ the upper ratio $\rho_k$ is optimal in two restricted classes. In the [first](large/FOREST.md), each degree-two vertex has two cubic neighbors, every cubic has two neighbors of degree two and one of degree four, and all vertices of degree at least five see only fours. The [cycle argument](large/CYCLES.md) removes the forest hypothesis in this class. For graphs of order at least three this needs saturation alone. In the [second](large/SUPPORT.md), the cubic vertices may form paths or cycles, with the additional readiness and tree hypotheses stated there. In both classes, equality occurs [exactly at orders](large/RINGS.md) $u(41t+70)/5$ with $u\ge2$ an integer and $5\mid ut$. For example, at $k=10$ this gives every multiple of 96 starting at 192. Necessity here concerns only the two restricted classes.

## Checks

Run all 62 finite checks from this directory in both interpreter modes. The small-order searches require C11 and C++17 compilers (Clang or GCC) available as `cc` and `c++`. Both build in temporary directories. The checks cover constructions, numerical bounds and tables used in the proofs.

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
