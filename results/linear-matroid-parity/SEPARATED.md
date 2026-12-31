# Line graphs of maximum degree three at the perfect matching threshold

Let $H$ be a finite simple graph on $2n$ vertices with a perfect matching, $n\ge2$. Suppose $L(H)$ has maximum degree at most three. Let $X(H)=I_n(L(H))$ consist of the edge sets of $H$ with no perfect matching. Let $H_0$ be the spanning subgraph retaining exactly the edges in some perfect matching. Write $P$ for its perfect matching polytope.

**Theorem.** One always has
$$
 C(X(H))\ \le\ 2n-2+\max\{0,\lfloor n/4\rfloor-1\}.                       \tag{1}
$$
If $P=\operatorname{aff}(P)\cap\mathbb R_{\ge0}^{E(H_0)}$, one has the sharp bound
$$
 C(X(H))\ \le\ 2n-2+\left\lfloor\frac{n-1}{7}\right\rfloor.              \tag{2}
$$
In this class equality holds for some connected $H$ at every $n\ge2$. The extra hypothesis means that every brick of $H_0$ is Birkhoff–von Neumann by [the tight-cut product formula](PERFECT.md). In particular the two estimates agree and are sharp without the extra hypothesis for $2\le n\le11$. We make no assertion of an exact extremum here for unrestricted $n$ or for hosts where a matching of size $n$ need not be perfect.

## 1. The contracted graph

Discarding edges outside $H_0$ removes only cone vertices. In $H_0$ an edge incident with a vertex of degree one must be an entire component, since it is in every perfect matching. For each edge $uv$ we have $\deg(u)+\deg(v)\le5$ by the line graph hypothesis and simplicity. Thus every connected component other than a single edge or an even cycle has only degrees two and three, and no two degree-three vertices are adjacent.

Fix such a component $F$ of order $2m$. Let $t>0$ count its degree-three vertices. Suppress the degree-two vertices to get a connected cubic multigraph on $t$ vertices, initially allowing loops. Let $a$ and $o$ count the paths of even and odd length represented by its edges. Then $a+o=3t/2$. Every even path uses exactly one of its endpoints in a perfect matching. An odd path uses both or neither. Once the endpoint pattern is given the internal edges are forced. This follows by alternating at each internal vertex. A returning path of odd length is impossible since its outer edges could never occur.
The even edges form a forest. Indeed a connected component of the even-edge graph on $u$ vertices has at most $u$ edges, since each uses a different vertex. Equality would use up all the vertices in every matching. There could be no incident odd edge, by the requirement that every outer edge occur. This contradicts cubicity since $3u\ne2u$. Thus the component is a tree, also excluding even loops. Count isolated vertices as trees. Each tree has just one vertex left over for an odd path. No odd edge can have both endpoints in one tree since it could never be selected.

Contract these trees, retaining all odd edges as distinct edges of a connected loopless multigraph $J$. Its order $c=t-a$ is even. In fact the selected odd paths give a perfect matching of $J$. Conversely a perfect matching of $J$ selects a root in each tree, namely the endpoint of its selected odd path. Orient the tree away from the root so that each even path uses its endpoint farther from the root. This is the only possible assignment, by deleting leaves. Every edge of $J$ occurs in a perfect matching.

This bijection induces an affine isomorphism $P(F)\cong P(J)$. Project to one outer edge per odd path. Each edge of an odd path has coordinate equal to the corresponding coordinate of $J$ or its complement. On deleting one tree edge, the indicator that the root lies on a specified side is the sum of the coordinates of the odd edges attached on that side of this tree. The even path uses the endpoint on that side precisely if the indicator is zero. This gives the affine inverse. In particular a full-support face of $P(F)$ maps to a full-support face of $P(J)$.

We have $|E(F)|-2m=t/2=o-c$. Since even paths have length at least two and odd paths at least three,
$$
              2m\ge t+a+2o=3t+c\ge4c.                                \tag{3}
$$

## 2. Two counts

For a connected graph $B$ with every edge in some perfect matching let $b(B)$ be its brick count. The [dimension formula](PERFECT.md#3-dimension-and-terminal-pieces) gives
$$
     b(B)=|E(B)|-|V(B)|+1-\dim P(B).
$$
Thus $b(F)=b(J)=b$. In any tight-cut split, order minus two is additive. Each brick has at least four vertices. Hence $c\ge2b+2$.
For the second count we use the [Lovász–Plummer ear decomposition theorem, stated as Theorem 1.3 here](https://dmtcs.episciences.org/articles/15655/download#page=4). A matching-covered graph other than a single edge can be built from an even cycle through matching-covered graphs by adjoining at each step one odd ear or two disjoint odd ears. An even cycle suitable as a start exists in $F$, since two distinct perfect matchings differ along alternating cycles and deleting any one such cycle leaves a perfect matching on the remaining vertices.

A step adding $j$ ears increases edges minus vertices by $j$. It increases the dimension of the perfect matching polytope by at least one. Indeed each old perfect matching extends using the even-position edges of each added ear. These extensions give an affine copy of the old polytope with zero on the first edge of an ear. Some new perfect matching uses that edge. By the dimension formula the brick count increases by at most $j-1$. Starting at an even cycle with zero bricks shows that at least $b$ double-ear steps are required. Consequently
$$
        t/2=|E(F)|-2m\ge 2b,\qquad
        2m\ge3t+c\ge14b+2.                                          \tag{4}
$$

## 3. Bounding the collapse

For a polytope $Q$ of perfect matchings in $N$ edge coordinates let $\rho(Q)$ be the maximum of $N-\dim D$ over the faces $D$ with full support, including $Q$ itself. The [geometric collapse lemma](MATCHING.md#1-a-collapse-lemma) gives $C(X(H))\le\rho(P)-1$. The [perfect matching case of the graph bound](MATCHING.md#2-equations-for-a-full-support-face) gives $\rho(P(J))\le3c/2-2$ for $c\ge4$. It holds also for $c=2$ since the polytope is then a simplex on parallel edges with no full-support proper face.
The affine correspondence in §1 therefore gives
$$
 \rho(P(F))\le |E(F)|-o+3c/2-2=2m-1+(c/2-1)
                            \le2m-1+(\lfloor m/4\rfloor-1).           \tag{5}
$$
For either a single edge or an even cycle the only full-support face is the whole polytope, with $\rho=2m-1$. For disjoint components $\rho$ adds, since faces of a product are products of faces and the full-support condition holds factor by factor. With component half-orders $m_i$ summing to $n$, the sum of $\max(0,\lfloor m_i/4\rfloor-1)$ is at most $\max(0,\lfloor n/4\rfloor-1)$, by adding just the positive terms. This proves (1).

Under the extra hypothesis the whole polytope is the only full-support face. Its codimension is the sum of $2m_i-1+b_i$ by the dimension formula. By (4) we have $7b_i\le m_i-1$ also for single edges and even cycles, on which $b_i=0$. This gives (2).

## 4. Equality examples

For $2\le n\le7$ take the even cycle of length $2n$. For $n\ge8$ put $q=\lfloor(n-1)/7\rfloor$ and $s=n-1-7q$. Use $q$ rows with a left pair and a right pair of distinct terminals in each row. Within each row join every left terminal to every right terminal by a path of length three. Between rows join the two right terminals of one row to the two left terminals of the next by two paths of length two, one on each track. Close the left pair at the start by a path of length $3+2s$ and the right pair at the end by a path of length three. All path interiors are disjoint and new. This is a connected simple graph with $14q+2+2s=2n$ vertices and $16q+2+2s=2n+2q$ edges. The only degree-three vertices are the terminals, and none are adjacent.
On a perfect matching both first left terminals have the same status, matched through the closing path or into their row. Within a row the numbers of left and right terminals matched internally are equal. The paths to the next row reverse the status. Thus in each of two possible phases, alternate rows are active and match internally. In each active row choose independently either of the two matchings of the underlying $K_{2,2}$. All paths then have forced edge patterns. This also works for $q=1$, when a phase can have no active row. Every edge occurs, since each path takes both patterns.

Here is a description of $P$ by its affine hull and nonnegativity. Use one coordinate $\alpha$ for the first phase probability, read from a suitable edge of the left closing path. The other phase probability is $1-\alpha$, also an edge coordinate. In each row $i$ take two coordinates $x_i,y_i$ giving the probabilities of its two internal choices. Each can be read from an outer edge of one path in that choice. They sum to the probability of the phase activating that row. Every other edge coordinate is one of these probabilities or its complement, by the path patterns. All these affine identities hold on the affine hull.

Any nonnegative point satisfying these identities is realized by first sampling the phase, then choosing independently in each active row with probabilities proportional to $x_i,y_i$. Zero-probability phases need no conditional choices. Thus the extra hypothesis holds. The dimension is $q+1$ since one can choose $0<\alpha<1$ and each $x_i$ strictly between zero and the corresponding positive phase probability, with $y_i$ then fixed. The [convex representation and homology formula](PERFECT.md#1-a-geometric-calculation) give
$$
 C(X(H))=L(X(H))=R(X(H))=2n+2q-(q+1)-1=2n+q-2 .
$$
The cycle case gives $2n-2$ by the same formula. This proves sharpness.
