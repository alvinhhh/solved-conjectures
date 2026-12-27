# Minimum abelian Cayley hosts of three-row grids

**Theorem.** For every integer $s\ge3$, the least order of a finite abelian Cayley graph containing an induced $P_3\square P_s$ is $4s+3$. Every minimizing host and embedding is equivalent, by a group isomorphism, translation and grid reflections (also allowing exchange of axes for the square), to
$$
 A=\mathbb Z_{4s+3},\qquad S=\{\pm 1,\pm4\},\qquad f(i,j)=i+4j
 \quad(0\le i<3,\ 0\le j<s).
$$
In particular the cyclic minimum agrees.

**Scope of prior result.** [Badalov, Minimum abelian Cayley hosts for rectangular grids, v1](https://doi.org/10.6084/m9.figshare.35185552.v1), Theorem 1, assumes both sides at least four. Section 2 makes the same assumption, the finite table in Section 4 has no width-three rectangles and Theorem 2 again assumes all sides at least four. The paper cites [Fokam Souop and Bitjoka](https://arxiv.org/abs/2611.38607v1) for the order 15 of the square of side three. We use Badalov's commuting-square and lattice arguments with the modifications below. The missing transverse inverse-pair argument and the infinite family of potential degree-five exceptions both require attention at width three.

## Reduction by degree

Write $N=|A|, d=|S|$ with $0\notin S=-S$. Assume $N\le4s+3$. The grid has $3s$ vertices and $5s-3$ edges. For the omitted vertices $B$, counting degrees gives
$$
 e(B)=d(N-6s)/2+5s-3\ge0,\qquad dN\equiv0\pmod2.
$$
The central degree gives $d\ge4$. For $s\ge4$, the preceding bound at $d=7$ gives $N\ge(32s+6)/7>4s+3$, and the lower bound increases with degree. At degree six it gives $N\ge13s/3+1$, leaving just $(s,N)=(4,19),(5,23),(6,27)$. At degree five it gives $N\ge4s+6/5$, forcing $N=4s+2$ by parity and $e(B)=2$. The finite cases including $s=3$ are treated at the end.

## Degree four for $s\ge4$

The interior consists of the middle row except its ends. Each such vertex uses all four host neighbors. At an interior vertex the long-axis steps are inverses. Indeed at least one of its two neighbors along that axis is interior. If the steps were not inverses, their sum added to the central label would be a second common host neighbor of the two endpoints, in the image by saturation of the interior endpoint. This is impossible in the grid. Thus the long-axis step is constant, say $a$, on the whole middle row, with $a\ne-a$.

The other two steps $t,u$ from the middle row to the top and bottom are constant over interior columns. Across two consecutive interior vertices the commuting square with one transverse step must be in the image by saturation at the second interior vertex. The corresponding diagonal pair has only one other grid common neighbor, which identifies its fourth vertex. This proves constancy, without yet assuming that $t,u$ are inverses.

For an end column, put its neighboring interior center at zero, the end center at $a$ (reverse the sign locally if needed), and the top and bottom interior images at $t,u$. The next interior column inwards has top image $t-a$, as $s\ge4$. The top corner is adjacent to $a$ and $t$, so its label is one of $2a,a+t,a+u$, excluding zero. The choice $2a$ would put $2a-t\in S$, a chord between $a$ and $t-a$. The choice $a+u$ would put $a+u-t\in S$, a chord between $u$ and $t-a$. Hence the label is $a+t$. Interchanging top and bottom proves the other corner rule at each end.

If $t,u$ are not inverses, both are involutions. Then $H=\{0,t,u,t+u\}$ has order four. The $s$ cosets $ja+H$ are distinct because $\{0,t,u\}-\{0,t,u\}=H$ and the three rows are injectively embedded. Since $4\mid N$ and $4s\le N\le4s+3$, these exhaust the group. Thus $sa\in H$. Choose $c,d'\in\{0,t,u\}$ with $sa=c-d'$. The two vertices $(s-1)a+d'$ and $c$ in opposite end columns differ by a generator, a chord. This excludes the involutions.

We now have an affine embedding with short and long steps $b,a$ and $S=\{\pm b,\pm a\}$. Write $L=\ker((x,y)\mapsto xb+ya)$. As in Badalov's Section 3 the exact criterion is that $L$ avoid all nonzero vectors in
$$
 F=\{(x,y): |x|\le3,\ |y|\le s,\ (|x|,|y|)\ne(3,s)\}.
$$
Indeed box differences give collisions, and a vector in the one-step enlargement gives a chord by subtracting the outward unit step (the remaining difference has grid length at least two). The converse follows by reversing these operations. The claimed cyclic construction satisfies this criterion since $|x+4y|\le4s+2$ on $F$, and integer equality to zero there forces both coordinates zero.

In the enlarged box $[0,3]\times[0,s]$ only the two opposite-corner pairs can collide. If both do, the index of $L$ divides $6s$ by the determinant of $(3,\pm s)$ and is at least $4s+2>3s$, so it equals $6s>4s+3$, impossible. Thus exactly one pair collides, the index is $N=4s+3$, and by reflection $v=(3,s)\in L$. This vector is primitive in $L$ by the criterion. Extend it to an oriented lattice basis. Its second vector must be
$$
 (-4,1)+k(3/g,s/g),\qquad g=\gcd(3,s),\quad 0\le k<g
$$
after adding a multiple of $v$, by the determinant equation. If $k>0$ then $g=3$, and both $k=1,2$ put the vector in $F$ for $s\ge4$. Hence $k=0$. The basis gives exactly the kernel of the displayed cyclic construction, proving equivalence.

## Degree five for $s\ge4$

Since $N=4s+2$, the abelian group has a unique involution $z$, necessarily in $S$. Translation by $z$ is a fixed-point-free automorphism pairing each vertex with an adjacent vertex. Each orbit entirely in the grid is a domino. Mark every other grid vertex M. An M vertex has its mate in $B$, so the number $q$ of M–M grid edges is at most two. If $b_0$ is the number of orbits entirely in $B$, their internal edges are disjoint from the translated M–M edges. Consequently
$$
 q+b_0\le2,\qquad \#\text{dominoes}=s-1+b_0
$$
by counting the two kinds of non-mixed orbits. Whenever two distinct dominoes touch along a grid edge, their other endpoints are adjacent by translation. The resulting four-cycle is a unit square. Thus touching dominoes must be parallel and side by side. In particular no domino can touch another end to end.

We show that this pattern is impossible.

* If an entire column is M, it uses both allowed M–M edges. Every neighboring column is all domino vertices, necessarily three horizontal dominoes extending away from the M column (a vertical one would touch the third vertex end to end). Any column beyond that two-column block is again all M by the end-to-end rule. Hence for $s\ge4$ the only possibility is $s=5$, with the M column between two full blocks. Six dominoes would give $b_0=2$, contradicting $q=2$.
* Suppose no column is all M. If there is a vertical domino, take a maximal consecutive run of identical vertical dominoes, say in the top two rows. The third row of the run is M. A run spanning all columns gives $q\ge s-1>2$. Otherwise orient the grid so there is a column immediately to its right. Call that column 1 locally. Its top two vertices must be M by the touching rule and maximality. Its bottom vertex therefore starts a horizontal domino into column 2. The middle vertex of column 2 must be M since it could touch this domino only by matching the middle vertex of column 1. We have two M–M edges already. The top of column 2 must therefore start another horizontal domino into column 3. Now the middle of column 3 must be M by the same rule, producing a third M–M edge. If a required column is absent, the corresponding domino was already impossible.
* Only horizontal dominoes remain. The middle row must contain one, since otherwise it contains at least three M–M edges. In its two columns each outer row either has the same horizontal domino or consists of two M vertices. All three dominoes would force an adjacent all-M column. Thus at least one outer row is missing a domino. Choose a column just beyond this two-column block on either available side. Its middle vertex is M. If both outer dominoes are missing, the two outer M–M edges have used up the budget. If just one is missing, its M–M edge uses one unit of the budget. In the other outer row the adjacent vertex must be M by the end-to-end rule, giving a second M–M edge to the middle vertex of that column. In either case a missing outer row must now have a domino in the adjacent column, extending away from the block. Its other endpoint forces the next middle vertex to be M by the touching rule, a third M–M edge.

This proves the degree-five exclusion uniformly.

## Finite verification

The accompanying proof component `width_three_check.py` uses only the Python standard library. Run `python3 -B width_three_check.py`. For $s=3$, the degree inequality gives $12\le N\le15$ and $d(18-N)\le24$. The script tests every admissible degree with even $dN$. The other cases are just the three degree-six orders above. All abelian groups of the indicated orders are given by the cyclic-factor tuples in the table, by the classification of finite abelian groups.

Each connection set is a union of singleton and two-element inversion orbits on nonzero elements. The script takes all choices of the required sizes. Translate the center at $(1,1)$ to zero. At every subsequent grid vertex the unused label must lie in the neighborhood of each previously assigned grid neighbor and outside the neighborhood of every previously assigned nonneighbor. The bit masks impose exactly these conditions, and each surviving label is tried. Thus every successful leaf corresponds to a normalized induced embedding and every such embedding occurs. The call counts include one root per connection set.

| Group factors | $s$ | $d$ | Sets | Calls | Embeddings |
|---|---:|---:|---:|---:|---:|
| 12 | 3 | 4 | 10 | 460 | 0 |
| 2,6 | 3 | 4 | 18 | 1152 | 0 |
| 13 | 3 | 4 | 15 | 771 | 0 |
| 14 | 3 | 4 | 15 | 807 | 0 |
| 14 | 3 | 5 | 15 | 1842 | 0 |
| 14 | 3 | 6 | 20 | 2096 | 0 |
| 15 | 3 | 4 | 21 | 1085 | 16 |
| 15 | 3 | 6 | 35 | 5213 | 0 |
| 15 | 3 | 8 | 35 | 3427 | 0 |
| 19 | 4 | 6 | 84 | 25140 | 0 |
| 23 | 5 | 6 | 165 | 78001 | 0 |
| 27 | 6 | 6 | 286 | 177880 | 0 |
| 3,9 | 6 | 6 | 286 | 128836 | 0 |
| 3,3,3 | 6 | 6 | 286 | 20098 | 0 |

At order 15 the successful sets are $\{\pm1,\pm4\}$ and its multiple by 2. Each has eight normalized embeddings, all affine as tested by constancy of the two directed step sets. The two axes must use different inverse pairs, so these are exactly the signed axis choices. This completes the proof.

An [independent check](independent.py) enumerates ordered columns and compares complete maps. The [coverage argument](COVERAGE.md) explains why each normalized embedding appears once.
