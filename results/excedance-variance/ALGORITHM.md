# All extremal orders from the cycle rank

This gives a finite description of **every** minimizing and maximizing order in [Question 8.5](https://arxiv.org/pdf/2612.39302v1#page=12). A graph of cycle rank $r$ needs only $2^{O(r^2\log(r+1))}$ candidate circulation vectors, independently of the number of vertices. For the maximum alone we give a shorter list of at most $4^{3r}$ trials. All candidate lists depend only on the graph. Evaluate the objective on the lists to choose all ties for given weights. For rational weights the whole procedure takes this factor times a polynomial in the input length, including the computation of the objective.

The description uses [Yaqubi and Mirzavaziri's Theorem 5.1 and Proposition 6.1](https://arxiv.org/pdf/2612.39302v1#page=6). The latter, following Pretzel, says that equality of all circulations means equivalence by rotations and swaps of consecutive nonneighbors. We specify the extremal classes and construct a representative of each. Their number can be much smaller than the number of orders. Listing individual orders can require factorial output.

## Coordinates and a test for realizability

Fix a spanning forest $T$ and reference directions for the edges. Number the $r=|E|-|V|+\#\mathrm{components}$ edges outside $T$, called chords. The case $r=0$ has every order optimal for both questions. Assume $r\ge1$. Orient each fundamental cycle $C_i$ forward on its chord $i$. Choose one traversal of every other undirected simple cycle as well. For each cycle $C$ let $a_C\in\{-1,0,1\}^r$ be its signed chord vector. In particular $a_{C_i}=e_i$.

For an order write $z_i$ for ascents minus descents around $C_i$. Then the circulation around $C$ equals $a_C\cdot z$, since subtracting the indicated fundamental cycles as signed flows leaves a circulation on a forest, which is zero. If $w_C$ is the probability that $C$ occurs as a permutation cycle in either direction, the order-dependent objective is
$$
 Q(z)=\sum_C w_C(a_C\cdot z)^2 .
$$
The variance is $(\operatorname{Var}(\mathrm{fix})+Q(z))/4$. Each $w_C$ is positive since all other vertices may be fixed. The fundamental rows therefore make $Q$ positive definite.

**Feasible vectors.** The integer vectors of orders are exactly those satisfying
$$
 z_i\equiv |C_i|\pmod 2,\qquad
 |a_C\cdot z|\le |C|-2\quad\text{for every }C. \tag{1}
$$
Necessity follows since a cycle in a linear order has at least one ascent and at least one descent. For sufficiency assign $h_e=1$ to every tree edge and choose $h_i$ on each chord to give the prescribed fundamental circulation. These values are odd by parity. Seek integral potentials $p$ making
$$
 s_{uv}=h_{uv}+2(p_v-p_u)\in[-1,1]
$$
on each reference edge $uv$. Use lengths $(1-h_{uv})/2$ from $u$ to $v$ and $(1+h_{uv})/2$ in the reverse direction. The two-edge backtracks have length one. Every other simple directed cycle has positive length by (1), since its length in this system is half its number of edges minus half its signed $h$-circulation. Thus shortest distances from an extra source with zero arcs to every vertex exist, are integral and give the required potentials by the triangle inequalities.

Now $s$ takes values $\pm1$ and has the prescribed circulations. Orient each edge according to its sign. A directed cycle would attain absolute circulation equal to its length, violating (1). A topological order realizes $z$. Consequently every vector returned below describes a whole class, including all orders obtained from its representative by the moves of Proposition 6.1.

## Two finite lists

Put $R=(r-1)!$ and $H=2rR$. For the **minimum**, take all feasible integer vectors with
$$
 \|z\|_\infty<H. \tag{2}
$$
For the **maximum**, use the two signed versions $a=\pm a_C$ of each row with $b_a=|C|-2$. Choose every independent $r$-tuple of these rows and every choice of integer slacks $0\le t_a<H$. Solve
$$
 a\cdot z=b_a-t_a \tag{3}
$$
on the chosen rows and keep just the integral solutions satisfying (1). Repetitions may be removed.

Evaluate $Q$ on the first list and retain all points at its smallest value. Do the same with the largest value on the second list. An arbitrary order is extremal in the requested direction exactly when its fundamental circulations appear in the corresponding retained list.

### Why the minimum list suffices

At a nonzero feasible $z$, choose a sign of every row so that its product with $z$ is nonnegative. Consider the cone where these signed products are all nonnegative. It lies in a fixed closed orthant by the fundamental rows. Its extreme rays have integral generators of infinity norm at most $R$. Indeed the active rows on such a ray have rank $r-1$, and signed maximal minors give a nonzero null vector with entries bounded by $(r-1)!$ by determinant expansion. Choose its sign along the ray. This includes the one-dimensional case with empty minor one.

Write $z=\sum_{j=1}^s\lambda_j v_j$ with $s\le r$, $\lambda_j\ge0$ and these bounded generators. To see the decomposition, intersect the cone with the hyperplane where the sum of the signed coordinates in the orthant is one. This is a compact polytope of dimension at most $r-1$. Express the normalized point as a combination of its vertices and eliminate affine dependencies until at most $r$ remain.

If (2) fails, some $\lambda_j\ge2$. Then $z-2v_j$ preserves parity, stays in the cone and weakly decreases all absolute cycle circulations. At least one fundamental absolute circulation decreases strictly. Thus it is feasible and has smaller $Q$. This proves (2) for **every** minimum.

### Why the maximum list suffices

At a feasible $z$ take all rows with slack below $H$. If they have rank $k<r$, choose $k$ independent rows and $k+1$ columns on which they still have rank $k$. Their signed maximal minors, extended by zeros, give a nonzero integer vector $v$ annihilated by all the chosen small-slack rows, with $\|v\|_\infty\le k!\le R$. For $k=0$ take a unit vector. The chosen rows span every row of slack below $H$, so each such row annihilates $v$. Every row outside this set has slack at least $H\ge 2|a\cdot v|$. Hence $z+2v$ and $z-2v$ both satisfy (1). The mean of their objective values is $Q(z)+4Q(v)>Q(z)$. A maximum therefore has $r$ independent small-slack rows and occurs in (3).

## A shorter list for the maximum

Delete bridges and discard isolated vertices. In each remaining component split the edges into maximal paths with degree-two interiors, allowing a path to return to its initial vertex. Treat a component that is just a cycle as a single closed path. If the component has rank $s$ and any branch vertices, suppress the degree-two interiors. The resulting connected multigraph has minimum degree three, at most $2s-2$ vertices by the degree sum and at most $3s-3$ edges. A pure cycle contributes just one path at rank one. Deleting bridges preserves the sum of the ranks, so there are at most $3r$ paths.

Choose a traversal of each path. A simple cycle either avoids the path or uses all its edges. Suppose the signs of the edges in this traversal include at least two of each sign. Reverse one positive edge for one alternative orientation and one negative edge for another. Both path words still have both signs, so no cycle using the path is directed, and no other cycle changed. Both alternatives are therefore induced by linear orders. The changes to the circulation of any cycle are opposite, and at least one cycle changes because the path is on a cycle. Thus the two fundamental vectors are distinct and have the old vector as midpoint. Strict convexity of $Q$ excludes a maximum there.

Consequently a path of length $\ell$ can have sum only in $\{\pm\ell,\pm(\ell-2)\}$ at a maximum. Try these choices on every path, obtain the fundamental circulations by signed addition, filter by (1) and retain all best ties. This gives at most $4^{3r}$ trials. The realizability test supplies representatives, so no enumeration of the position of a single exceptional sign is needed.

The shorter list can be searched in $4^{3r}$ times a polynomial in the input length. Precompute the matrix $\sum_C w_C a_C a_C^\top$ once by the procedure below, using column vectors. Evaluate $Q$ by this matrix. For each trial, realize each proposed sum by any word of signs of that length, skipping impossible sums, and orient bridges arbitrarily. Every cycle traverses each path it uses in full, so the position of an exceptional sign has no effect on its circulation. A cycle is directed precisely when its absolute circulation equals its length. Thus a topological sort tests feasibility and yields a representative on success. Store one order for each distinct best fundamental vector in a balanced search tree. The logarithm of the number of trials is $O(r)$, so scoring, testing and recording each trial take polynomial time.

## Computing the data

There are at most $2^r-1$ simple cycles. For each subset of chords, take the symmetric difference of their fundamental cycles. This gives the unique even-degree edge set with that chord subset, since two such sets would differ by an even-degree subgraph of a forest. Keep the connected nonempty 2-regular sets for the cycle list. Equations (2) and (3) now give the claimed bound on the number of candidates.

Here is an exact method to compute the law without listing permutations. Use the same symmetric differences, this time keeping every union of vertex-disjoint cycles, including the empty union. For a union of $s$ cycles multiply by $(2x)^s$ for their two orientations and cycle weights. On the remaining vertices a permutation can only use transpositions of weight $x$ and fixed points of weight $xy$. Sum over matchings of the remaining chords, deleting their endpoints and including their weights. Ignore all unused chords. The remaining edges form a forest. At a leaf, either take its fixed weight and remove it or take the weight of the edge to its parent and remove both endpoints. A rooted tree calculation with the two states matched to parent or free from parent evaluates this recurrence in polynomial time. Isolates have weight $xy$.

Add the resulting weights for the normalizing constant, and separately for every cycle occurring in each union. Dividing yields all $w_C$. The first two fixed-point moments can be obtained by marking fixed weights with a variable and keeping its derivatives through order two at one. Across the two choices of chord subsets each chord belongs to a long cycle, to a transposition or to neither, so at most $3^r$ pairs of subsets are needed. For positive rational $x,y$ the unnormalized weights and their sums have denominators dividing the product of the input denominators raised to $|V|$, and the number of permutations is at most $|V|!$. Compare the unnormalized cycle scores, since their common divisor is the positive partition function. Scaling the masses by the common denominator bounds each by the product of the larger numerator or denominator from each input raised to $|V|$. Thus the computation uses polynomial bit lengths, with the additional determinant sizes bounded in terms of $r$. This proves the running-time assertion.

The procedure is an exact characterization via finitely many comparisons. It need not be efficient for dense graphs. See the [hardness results](HARDNESS.md) and the direct descriptions for [complete multipartite graphs](ORDERS.md) and [wheels](WHEELS.md).
