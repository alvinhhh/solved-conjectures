# Finding either extreme is NP-hard

For the uniform law on graph-supported permutations, each of the following searches is NP-hard.

* Find any vertex order minimizing the variance of the number of excedances. This holds even for connected four-colorable graphs with clique number at most three.
* Find any vertex order maximizing that variance. This holds even for connected bipartite graphs.

These statements concern the order part of [Question 8.5](https://arxiv.org/pdf/2612.39302v1#page=12). The reductions read a solution from **any** optimum order. Computing its variance is unnecessary. We make no assertion of membership in NP for exact comparison of variances.

## Extracting a weighted four-cycle objective

Let $H$ be a simple graph on $n\ge4$ vertices with integer labels $1\le a_v\le A$. Regard orders as circular when convenient. Each unoriented simple four-cycle $C$ contributes $\prod_{v\in C}a_v$ if the four vertices occur around the circle in cycle order or its reverse, and zero otherwise. Sum these contributions to obtain the integer $T$. Chords are allowed. Different cycles on the same four vertices are counted separately.

We construct an unweighted graph $G$ in time polynomial in $n,A$ such that every minimum or maximum variance order restricts on $H$ to the corresponding optimum of $T$. Put
$$
 M=64(nA)^5,\qquad f_v=\lceil M/a_v\rceil.
$$
Attach $f_v-1$ new private leaves at $v$. Project a supported permutation to $H$ by erasing the leaves and converting each parent–leaf transposition into a fixed parent. A fixed vertex of the projection has $f_v$ possible extensions at that vertex. A moved one has just one, since a leaf can only be fixed or transposed with its parent. Thus the unnormalized weight on a projected permutation moving the set $S$ is proportional to $\prod_{v\in S} f_v^{-1}$.

By [Theorem 5.1](https://arxiv.org/pdf/2612.39302v1#page=6), after removing terms independent of the order and multiplying by positive constants, we can optimize
$$
 U=\frac{M^4}{8}\sum_{\sigma\in S(H)}
 \left(\prod_{v:\,\sigma(v)\ne v}f_v^{-1}\right)
 \sum_{C\in\sigma,\ |C|\ge4}d_C^2 .
$$
Here $d_C$ counts ascents minus descents around $C$. Triangles have $d_C^2=1$ in all orders. All cycles of length at least three lie in $H$, and every order on $H$ extends to $G$.

For four moved vertices the only contributions come from four-cycles. Each has two directions, with $d_C^2=4$ exactly for the circular orders counted by $T$ and zero otherwise. These terms give $T$ with $a_v$ replaced by $M/f_v$. Since $0\le a_v-M/f_v\le A^2/M$, the change in the sum is at most $4n^4 A^5/M$ by telescoping each product. For $j\ge5$ there are at most $n^j$ permutations moving $j$ vertices, and the sum of squared circulations is at most $j^2$. The tail is at most
$$
 \frac{M^4}8\sum_{j\ge5} j^2(nA/M)^j
 \le \frac{50(nA)^5}{8M},
$$
since successive terms have ratio at most $36nA/(25M)<1/2$. Hence $|U-T|<1/4$ uniformly in the order. Integer comparisons with distinct $T$ are preserved. The two reductions below use polynomially bounded $A$.

## Minimum via a cone

Start with an unweighted simple graph $J$ for [Simple Max Cut](https://doi.org/10.1016/0304-3975(76)90059-1). Replace each edge by a path of three edges with its own two internal vertices, obtaining $D$. Form $H$ by adjoining one vertex adjacent to all of $D$. All labels are one. We may pad $J$ by isolated vertices to ensure $n\ge4$.

The graph $D$ has no cycle of length below nine. Each four-cycle of $H$ consists of the new vertex and a two-edge path in $D$. Rotate the order to put the new vertex first, which does not change $T$. Orient the edges of $D$ from earlier to later. The path contributes exactly when it is monotone. Thus, with $d^-,d^+$ the in- and out-degrees,
$$
 T=\sum_{u\in V(D)}d^-(u)d^+(u).
$$

Label each original vertex a source or sink according to its majority incident direction, breaking ties arbitrarily. Its incident edges disobey this label at most $\min(d^-,d^+)\le d^-d^+$ times. If the endpoints of a replaced edge get the same label, then some endpoint incidence disobeys its label or an internal vertex has one incoming and one outgoing edge. Indeed, if neither happens, source and sink alternate across the three edges. Distinct original edges use distinct incidences and internal vertices. The number of uncut edges in the decoded cut is at most $T$.

Conversely, impose any cut as pure source and sink labels at the original vertices. On a three-edge path between opposite labels alternate the directions in traversal order. Between equal labels the first and last directions along the traversal are opposite, so either choice for the middle edge produces exactly one monotone two-edge path. This orientation is acyclic. An original vertex cannot belong to a directed cycle, and the graph left by removing them is a matching. A topological order now attains the number of uncut edges. Consequently
$$
 \min T=|E(J)|-\operatorname{MaxCut}(J)
$$
and the decoding above returns a maximum cut from every optimum. The cone is connected. All original vertices can share one color, the two internal vertices of every path can use the next two colors and the cone vertex a fourth. Since $D$ is triangle-free the clique number is at most three. Leaves preserve these properties.

## Maximum via a complete bipartite graph

Take an instance of [3-Partition, Garey and Johnson, §4.2](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=54) with $3k$ positive integers $a_i$ of sum $kB$, where $B/4<a_i<B/2$. The problem is strongly NP-complete, so we can take $B$ polynomially bounded. We may assume $k\ge2$.

Use $H=K_{k,3k}$ with $k$ hubs of label one and one vertex of label $a_i$ per item. The hubs divide a circular order into $k$ gaps. For each of the $\binom k2$ choices of a hub pair, let $s$ be the sum of item labels in either of its two arcs. The corresponding contribution to $T$ is $s(kB-s)$, because an alternating order chooses an item on each arc.

Equivalently, write $s_{i,j}$ for the sum in $j$ successive gaps beginning at gap $i$, with indices modulo $k$. Then
$$
 2T=\sum_{j=1}^{k-1}\sum_{i=0}^{k-1}s_{i,j}(kB-s_{i,j}).
$$
For each $j$ the $k$ arc sums have mean $jB$. The strict concavity of $s(kB-s)$ gives the upper bound obtained by replacing every $s_{i,j}$ by $jB$. Equality for $j=1$ requires all gaps to sum to $B$, and that condition suffices for equality at every $j$.

Every assignment of the items to gaps is possible. Each gap of sum $B$ has exactly three items by the input bounds. The instance is therefore positive if and only if all gaps in a maximizing order have sum $B$. The added leaves preserve connectedness and bipartiteness. This completes the second reduction.
