# Exact refinement at six cells and a sharp family at every larger size

## Which grids detect a violation?

The third question in [Chaudhary and Khandelwal, §7](https://arxiv.org/abs/2610.24197v2) asks how much one must refine the grid to separate a law by distinct thresholds. We give an explicit rule for **every six-cell law and every positive refinement factor**, followed by sharp examples for all $k\ge6$. In particular, the least refinement for their Example 4.2 is **5**. They give a working factor of 6 and rule out factors 1 through 4.

[Zixuan He's archived abstract](https://api.datacite.org/dois/10.5281/zenodo.25030343) already gives unbounded refinement at six cells, an order-sharp rate on a family, and a general sufficient bound from shifting repeated thresholds. The version record is unavailable. We use the formulas in the archived description. Our lower bounds match the shift construction exactly in the cases specified here, including He's family. All grids below have denominator $km$ for a positive **integer** $m$. The question of allowing arbitrary sets of rational sites with individually bounded denominators is different.

Let $S$ have mean one and write $p_t=\Pr(kS-1=t)$ for $0\le t\le2k-2$, with total mass one. Call $p$ attainable if $S$ can be the sum of two uniform variables on $[0,1]$, allowing arbitrary dependence. We use two facts from the grid characterization and the remark preceding Example 4.2 in the cited paper.

* The attainable region is the convex hull of the laws of $i+\sigma(i)$ in the $t$ coordinate, with $i$ uniform on $0,\ldots,k-1$ and $\sigma$ a permutation.
* Distinct thresholds on the refined grid amount to a staircase $u$ on $0,\ldots,km-1$ with $u_0=0$ and increments zero or one. Its rejection condition is

$$
 V_t=\min_{i+j+1=(t+1)m}(u_i+u_j),\qquad
 m k\sum_t p_t V_t>T,\qquad T=2\sum_i u_i ,
$$

where both indices are in the fine grid. Lower bounds on the minima suffice to certify a strict violation. Repeating each entry of $u$ the same number of times preserves the test on a multiple of that grid. Indeed the two new residues in each pair must sum to one less than that number.

## The six-cell rule

For a coarse potential $a$ set
$$
 G_a(p)=\sum_t p_t\min_{i+j=t}(a_i+a_j)-\frac13\sum_i a_i
$$
on six cells. Put $A=(0,1,2,2,4,4)$, $B=(0,2,2,3,4,4)$, and $p^R_t=p_{10-t}$. Let $D$ be the maximum of $G_A,G_B$ evaluated at both $p$ and $p^R$.

**Theorem 1.** Set $d=1$ for odd $m$ and $d=2$ for even $m$. A staircase rejects at factor $m$ if and only if at least one of the following holds.

1. A staircase rejects at factor $d$.
2. $3mD>1$.

Thus the first factor is 1 or 2 if the corresponding tests succeed, in that order. Otherwise the law is attainable when $D\le0$, and its first factor is $\lfloor 1/(3D)\rfloor+1$ when $D>0$. The two finite tests require only $2^5$ and $2^{11}$ staircases. The parity distinction matters. The law $(0,0,4,0,0,1,0,2,0,2,0)/9$ is rejected by thresholds $3/12,8/12$, yet passes every factor-three test.

**Sufficiency.** Replication takes care of condition 1. If $m\ge2$, repeat each entry of the relevant $A$ or $B$ on a block of length $m$. Each potential has a single double jump. Raising the last entry before that jump by one makes both jumps distinct, never decreases any $V_t$, and adds exactly two to $T$. This is the shift in Example 4.2 and in He's certificate. It gives rejection if $6mD>2$. For a reflected law, send a fine staircase $s$ to
$$
 u_j=s_{6m-1-j}+j-s_{6m-1}.
$$
Its increments are again zero or one. The reversed indices interchange $t$ and $10-t$. The affine terms preserve the excess because $\sum t p_t=5$. The case $m=1$ follows from the bound on $D$ below.

### Two small polytopes

Let $R_d$ consist of the mean-one laws passing factor $d$, and let $P$ be the attainable hull. Put $h=d+2$. The finite facts used in the proof are checked by [grid_six.py](grid_six.py), using only integer arithmetic.

| Region | Vertices in $P$ | Other vertices | $D$ at each other vertex |
|---|---:|---:|---:|
| $R_1$ | 114 | 6 | $1/9$ |
| $R_2$ | 118 | 14 | $1/12$ |

Cutting $R_1$ by the four inequalities defining $D\le0$ gives $P$. At each exceptional vertex one of the four gaps is $1/(3h)$ and the others are at most $-1/(3h)$. Consequently each pair of different gaps has nonpositive sum throughout $R_d$, and $D\le1/(3h)$ there. In particular condition 2 cannot hold at $m=d$ on $R_d$.

Here is the finite calculation in detail. Work in eleven homogeneous mass coordinates with the one mean equation. The nonnegative starting cone has the ray supported at 5 and the 25 rays supported on one index below 5 and one above. A support of size at least three permits a nontrivial perturbation preserving both total and mean. Add the staircase inequalities in turn. Keep every old ray on the allowed side or on the cutting plane. For rays on strictly opposite sides, include the intersection of their span with that plane when the shared active rows and the mean have rank nine. Indeed their common face then has dimension two. Conversely a new extreme ray must come from a two-dimensional face, since intersecting an old face through its relative interior lowers dimension by at most one. All rays are reduced to primitive integer vectors.

The 32 coarse staircases give $R_1$. For $R_2$ we need only the eight additional normalized rows from factor two cutting vertices of $R_1$. The program checks every factor-two inequality on the resulting vertices. Adding the four coarse bounds instead gives 118 rays, each the ray of a permutation count vector. Every permutation satisfies these bounds by summing the pair inequalities, proving equality with $P$. This check of completeness does not require assuming any facet count. See also the [companion facet census](https://arxiv.org/abs/2610.30058) for the four non-step facets.

Fix $p\in R_d$ with $D>0$. It can be written
$$
 p=(1-\theta)p_0+\theta p_1,\qquad
 \theta=3hD,
$$
with $p_0\in P$ and $p_1$ a convex combination of exceptional vertices having that same positive gap. To see this, cut $R_d$ on the side where the chosen gap is nonnegative. Vertices with positive gap are old exceptional vertices. On the cutting plane the pairwise sum bounds make all the other gaps nonpositive, so the remaining vertices lie in $P$. Taking the chosen gap in the convex combination gives the claimed coefficient. A term with weight zero may be omitted.

### Why small violations cannot be separated earlier

Write $L_r=\sum_{i=0}^5 u_{im+r}$ and $Y_r=L_r+L_{m-1-r}$. Then $T=\sum_{r=0}^{m-1}Y_r$. For each attainable law $p_0$,
$$
 Y_r\ \ge\ 6\sum_t (p_0)_t V_t .
$$
Indeed, for a permutation use the pairs $(im+r,\sigma(i)m+m-1-r)$, then take convex combinations.

Suppose now that $m\ge h$. We claim that for each exceptional vertex $w/(3h)$,

$$
 2\sum_t w_t V_t\ \le\
 \begin{cases}
 2Y_0+Y_{(m-1)/2} & (d=1),\\
 2Y_0+2Y_1 & (d=2).
 \end{cases}
$$

In each case the right side sums $h$ distinct layers, since $Y_{m-1-r}=Y_r$. The proof uses two lists $E,F$ of ordered pairs from $\{0,\ldots,5\}^2$. Each row of `TABLE` in [grid_six.py](grid_six.py) gives $w$, the lists as consecutive pairs of digits, and two indices $a,b$. The program checks the following identities for the entire exceptional set.

* Together the lists have $2w_t$ pairs of sum $t$.
* In $E$, row $i$ occurs $2+[i=a]-[i=b]$ times and column $j$ occurs $2-[j+1=a]+[j+1=b]$ times.
* In $F$, every row and every column occurs $h-2$ times.

Reflected certificates send $(i,j)$ to $(5-j,5-i)$ and $(a,b)$ to $(6-b,6-a)$. Use the inequality $V_{i+j}\le u_{im+r}+u_{jm+m-1-r}$ at $r=0$ for $E$. For $F$ take the middle residue for odd $m$, and $r=1$ for even $m$. The resulting upper bound is the claimed right side plus
$$
 (u_{am}-u_{am-1})-(u_{bm}-u_{bm-1})\le1.
$$
Both sides of the claim are even integers, including the unpaired middle cost $2L_{(m-1)/2}$. This removes the extra one.

Now write $O=6\sum_t (p_0)_tV_t$ and $H=6\sum_t(p_1)_tV_t$. The preceding inequality for the exceptional vertices, averaged over $p_1$, bounds $hH$ by the sum on the selected layers. Applying the permutation bound on all remaining layers gives
$$
 T\ge mO,\qquad T\ge (m-h)O+hH.
$$
If $3mD\le1$, then $m\theta\le h$. Taking the two bounds in proportions $1-m\theta/h$ and $m\theta/h$ gives $T\ge6m\sum p_t V_t$. This proves necessity. For $m<h$ on the specified parity we have $m=d$, already covered.

## Consequences at six cells

**An earlier family.** In [He's description](https://api.datacite.org/dois/10.5281/zenodo.25030343), let
$$
 66p=(1,2,23,2,2,8,1,10,2,14,1),\qquad
 p_\delta=p+\delta(2e_2-e_1-e_3).
$$
At both $\delta=0$ and $1/33$ the factor-two tests hold, the first gap is $\delta$, and all three other gaps are negative. These checks are included in the program. By linearity, the first refinement for $0<\delta\le1/33$ is exactly $\lfloor1/(3\delta)\rfloor+1$. In particular the sufficient bound $6m>2/\delta$ is necessary among refinements of this grid.

**Worst case at a fixed mass denominator.** Let $Q$ be a positive integer. For unattainable six-cell laws with masses in $\frac1Q\mathbb Z$, let $M(Q)$ denote the maximum first refinement, with value zero for the empty case. For $Q\ge11$,
$$
 M(Q)=1+\left\lfloor\frac Q{z}\right\rfloor,\qquad
 z=\begin{cases}3& Q\equiv0\pmod3,\\2& Q\equiv1\pmod3,\\1& Q\equiv2\pmod3.\end{cases}
$$
For $Q=1,\ldots,10$ the values are $0,1,1,1,2,1,1,9,2,2$. The script checks these by enumerating the 11,189 nondecreasing lists in that range whose average site is five.

For the upper bound it suffices to consider laws in $R_2$ with $D>0$. Multiplying a positive gap by $3Q$ gives a positive integer congruent to $-13Q$ or $-15Q$ modulo three, since the two potential sums are 13 and 15. It is therefore at least $z$. For the lower bound, use the following count vectors, written one digit per site in order from 0 to 10.

| Starting $Q$ | Counts | $3QD$ |
|---:|:---|---:|
| 8 | `01200103010` | 1 |
| 13 | `01400302030` | 2 |
| 12 | `01400202030` | 3 |

Each normalized row belongs to $R_2$, with the displayed excess from $A$. Adding any number of copies of `00101000010` preserves the mean and the factor-two tests. This three-count vector has zero $A$ gap and nonpositive other gaps. Thus $Q$ increases by three with $3QD$ unchanged, giving all the required denominators.

## A sharp family on each grid with at least six cells

Let $n=k-6\ge0$ and $0<\varepsilon\le1$. Use the following six-cell laws on site indices.

| Law | 1 | 2 | 5 | 7 | 9 |
|:--|--:|--:|--:|--:|--:|
| $6P_*$ | 0 | 2 | 2 | 1 | 1 |
| $12W$ | 1 | 4 | 2 | 2 | 3 |

The remaining entries vanish. The first is the permutation law for $(2,1,3,4,5,0)$ and the second is Example 4.2. On the $k$-cell grid give each site $2i$, $0\le i<n$, mass $1/k$. On the last six cells use $(1-\varepsilon)P_*+\varepsilon W$ translated by $2n$ and scaled by $6/k$. The resulting site mean is $k-1$, hence the mean of $S$ is one.

**Theorem 2.** A staircase rejects this law at factor $m$ exactly when $m\varepsilon>4$. In particular the first factor is $\lfloor4/\varepsilon\rfloor+1$ for every $k\ge6$.

Here is a direct proof independent of the polytope calculation. Work first with six cells. Set $O=6\sum (P_*)_t V_t$ and $B_*=12\sum W_tV_t$. We have $Y_r\ge O$. The same pair argument as above gives
$$
 B_*\le Y_0+Y_r\qquad(0\le r<m)
$$
using $a=4,b=3$ and the following two lists, written with the row first.

```
E = 02 02 11 11 20 20 34 43 45 45 52 54
F = 01 02 10 11 23 23 32 34 45 45 50 54
```

For $m=1,2,3$, respectively, sum this inequality over the residue lists $(0)$, $(1,1)$, $(0,1,1)$ and use reflection of $Y$. This gives $mB_*\le2T$ in every case. For $m\ge4$ take $r=1$ and use the two reflected pairs of layers to get $T\ge2B_*+(m-4)O$. Together with $T\ge mO$ this rules out rejection whenever $m\varepsilon\le4$ by the same convex combination as before, with $H=B_*/2$ and $h=4$.

For $n>0$ use each of the first $n$ blocks against itself. Pairing opposite residues gives
$$
 m V_{2i}\le 2\sum_{r=0}^{m-1}u_{im+r}\qquad (i<n).
$$
On the remaining six blocks the preceding argument applies to $u_{nm+j}$ and $V_{2n+t}$. It uses the two increment bounds and the pair inequalities only, so the initial value of this suffix may be positive.

Conversely, for $m\varepsilon>4$ use thresholds with fine indices
$$
 nm+\{m,2m,4m-1,4m\}.
$$
The staircase vanishes on the earlier blocks and sums to $13m+1$. On the six-block suffix the admissible bounds at local sites 0 through 10 are
$$
 (0,1,2,2,3,4,4,6,6,8,8).
$$
For instance these are the coarse minima for $A$ and the shifted staircase only increases the replicated values. A pair crossing into the earlier blocks still satisfies the bounds. Subtract $nm$ from both indices, replacing negative results by zero. The sum can only increase, and both indices can be reduced until their sum is exactly the required local antidiagonal index. Monotonicity proves the assertion. These values give $O=26$ and $B_*=53$, certifying an excess of at least $(m\varepsilon-4)/(2km)>0$.

For a denominator $L$ not assumed divisible by $k$, a rejection would persist on the common refinement of denominators $k$ and $L$. This gives the necessary condition $L/\gcd(L,k)>4/\varepsilon$. The converse for such grids is outside the statement.

## Verification scope

[GridAnswer.lean](../../lean/GridAnswer.lean), `GridScale.exact_refinement`, proves both directions of Theorem 2 for every $n\ge0$, $m\ge1$ and rational $\varepsilon=a/b$ with $0<a\le b$. In `Test`, a finite staircase extends by its terminal value, and the auxiliary integer function may be any set of nonnegative bounds on the antidiagonal minima. Each relevant antidiagonal is nonempty and the minima themselves are admissible. The expectation is `score` divided by $2bk$. Clearing denominators gives precisely `Excludes`. The real-parameter proof and the connection to the continuous problem are written above.

Theorem 1 and its consequences use the written argument and [grid_six.py](grid_six.py). The separate [grid_check.py](grid_check.py) tests the explicit family, including all masks at factors 1 through 3 for six cells, the strict boundary and perturbed controls. Both scripts use the Python standard library.
