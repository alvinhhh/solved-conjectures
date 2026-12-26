# Strictness of the co-chordal cover bound in codimension at least three

**Theorem.** Write $H_{n,r}$ for the graph on binary strings of length $n$ with edges at Hamming distance greater than $r$. For all integers $r,n$ with $r\ge 2$ and $n\ge r+3$,
$$
  \operatorname{cochord}(H_{n,r}) \ge 2^r+1.
$$
In particular four co-chordal subgraphs cannot cover $H_{5,2}$. This answers the question in [Selvaraja, §5.5](https://arxiv.org/html/2611.20820v1#S5.SS5) in the negative. The conclusion concerns the cover number only.

## 1. Two exact counts

Restrict a proposed cover to a coordinate subcube of dimension $r+3$. Co-chordality is hereditary, so it suffices to work in dimension $n=r+3$. Put
$$
 m=r+1=n-2\ge 3,\qquad L=m+1=n-1\ge4,\qquad q=2^{m-1}.
$$
Call a subcube obtained by fixing one coordinate a layer. We can take the cover graphs to be spanning by adding isolated vertices. We use two familiar chordal graph facts. A chordal graph has a simplicial vertex, and if it is not complete it has two nonadjacent simplicial vertices (Dirac's theorem). Equivalently, in a co-chordal graph with an edge, we may choose two adjacent vertices each of whose nonneighbors, excluding the vertex itself, form an independent set. Call such a vertex a center. A co-chordal graph also has no induced pair of disjoint edges, since their complement is a four-cycle.

For completeness, the stated form of Dirac's theorem follows by induction. In a noncomplete chordal graph take two nonadjacent vertices and an inclusion-minimal set separating them, disjoint from them. Each separator vertex has a neighbor in both of their components after deletion, by minimality. The separator is a clique, since two nonadjacent separator vertices would be joined by shortest paths internally in each of these components, giving an induced cycle of length at least four. In the smaller graph on the separator and one component, there is a simplicial vertex off the separator, either by completeness or by induction and the clique property. It stays simplicial in the original graph. Doing this in both components gives the two required vertices.

Every coordinate $m$-cube induces exactly a matching of $q$ antipodal edges. Each co-chordal graph contains at most one of these edges. This proves the lower bound $q$. Suppose we have equality, and refer to the $q$ covering graphs as colors. On every such cube each color occurs once, so **every distance-$m$ edge belongs to a unique color**. If a center of a color lies in such a cube, the color's edge there has to meet the center. Otherwise both endpoints are nonneighbors of that center. In particular, every distance-$m$ edge at a center belongs to its color. The same argument applies inside a layer to a center of a restricted color.

Fix any layer, identifying it with the $L$-cube. Write $\bar x$ for the antipode *in this layer*. Its antipodal pairs, called diagonals, are also vertices of the folded cube, with two distinct pairs adjacent when some representatives have distance one. This graph is connected, $L$-regular and triangle-free. Indeed each single-coordinate flip gives a different neighbor, and three flips cannot return a string to itself or its complement for $L\ge4$.

The diagonals belonging to one color form a clique in the folded cube. Otherwise the two edges have no possible connecting edge of distance at least $L-1$ and form an induced pair of disjoint edges. Thus at most two diagonals have any one color. There are $2^{L-1}=2q$ diagonals, so **every diagonal has a unique color, and each color owns two adjacent diagonals**.

## 2. The form of a layer

In this layer choose two adjacent centers for each restricted color by Dirac's theorem. Every restricted color has edges by the first count. Mark the two chosen vertices of each color. A vertex cannot be chosen for two colors by uniqueness on distance-$m$ edges.

The diagonal through any chosen center belongs to its color. Indeed each of the color's two diagonals either contains the center or has an endpoint at distance at least $L-1$ from it. Thus the diagonal through the center is equal or adjacent to each of the two, and triangle-freeness forces equality with one of them.

Label each folded vertex by its number of marks, zero, one or two. The two folded vertices owned by any color have total label two, since they contain its two marks and diagonal uniqueness excludes all other marks. Consequently the numbers of vertices labeled zero and two are equal. Every neighbor of a double-marked vertex is unmarked. Otherwise the neighbor's mark is at distance $L-1$ from one of the two marks, forcing the same color by uniqueness, and that color has only two chosen marks. By regularity all edges at zero-labeled vertices are therefore accounted for by double-marked vertices. Connectivity leaves two possibilities.

* **Parity type.** All labels are zero or two. Across each cube edge the mark status changes, so precisely one parity class is marked. The two marks of a color are antipodes.
* **Coordinate type.** Every diagonal has one mark. The two marks of a color are then at distance $L-1$. At each marked $x$ exactly one coordinate flip leads to an unmarked vertex. Indeed if the flip leads to an unmarked vertex, its antipode is marked, is at distance $L-1$ from $x$, and must be the other mark of that color. Conversely that other mark gives such a flip. By complementation the same unique change of status holds at each unmarked vertex. A status-changing edge propagates to the opposite edge of every square containing it, because neither of the two adjacent edges can change status. Hence all edges parallel to it change status and no others do. For some free coordinate $k$ and bit $b$ the marks are exactly $x_k=b$. The two marks of each color agree at $k$ and differ in all other free coordinates. We say the layer points to $k$.

We will use the following local degree bounds, always counting just distance-$m$ edges of a single color. At an unmarked vertex in a parity layer the degree is at most one. At an unmarked vertex in a coordinate layer the degree is at most two, and if it is two, one of the edges fixes $k$, meaning that its endpoints agree in coordinate $k$.

To see this, the two marks of the color force its edge on every coordinate $m$-cube in the layer containing either mark. In parity type this accounts for all such cubes. In coordinate type the only exception is the opposite half $x_k=1-b$. A vertex cannot be at distance $L-1$ from both marks, since both would then be within one of its antipode, whereas the marks have distance at least $m\ge3$. Thus an unmarked vertex can receive at most one edge through a mark, plus at most the one exceptional edge. This also proves that a vertex with all its $L$ distance-$m$ edges in the layer of one color is necessarily marked for that color.

## 3. Incompatibility between layers

Make the above choices in every layer. For a vertex $x$, let $I(x)$ be the set of indices $i$ for which it is marked in the layer fixing coordinate $i$ at $x_i$. All these marks have the same color, since any two of the layers share the distance-$m$ edge at $x$ fixing their two indices. Call $x$ full if $I(x)=[n]$. A full vertex exists. Take a center of any color on the entire cube. All its incident distance-$m$ edges have that color, so the layer degree bounds force it to be marked everywhere.

If $i\notin I(y)$, the layer fixing $i$ at $y_i$ contains, for each $j\in I(y)$, the edge at $y$ fixing $i,j$, all of the same color. Thus
$$
 \begin{array}{ll}
 |I(y)|\le1 &\text{if this layer has parity type},\\
 |I(y)|\le2 &\text{if it points to }k,\text{ with equality only if } k\in I(y).
 \end{array} \tag{*}
$$

Fix a full $x$. Among its $n$ layers let $p$ have parity type and $d=n-p$ have coordinate type. For a coordinate layer indexed by $i$, denote its target by $k_i\ne i$. On flipping bit $a$ at $x$, every parity layer indexed by $i\ne a$ loses its mark, and each coordinate layer indexed by $i\ne a$ retains its mark exactly when $k_i\ne a$. We make no assumption about the new layer indexed by $a$.

1. If $p=0$, choose any target $a$, with $s_a>0$ indices pointing to it. After flipping $a$, the $s_a$ corresponding layers lose their marks, and all other indices except possibly $a$ remain marked. If $a$ is marked, ($*$) gives $n-s_a\le2$. If $a$ is unmarked, equality at two marks is impossible by ($*$), so $n-1-s_a\le1$. Either way $s_a\ge n-2$. There must be at least two distinct targets since no index points to itself, but $2(n-2)>n$.
2. If $p=1$, flip any coordinate $a$ indexing a coordinate layer. The sole parity layer loses its mark, so at most one mark remains. At least $n-3$ of the $n-2$ coordinate layers other than $a$ must therefore point to $a$. Summing over all $n-1$ such choices requires more than the available $n-1$ coordinate layers.
3. If $p\ge2$, after any single flip at least one parity layer loses its mark, so at most one mark remains. Each original coordinate layer $i$ certainly retains its mark for the $n-2$ flips outside $\{i,k_i\}$. Summing gives $d(n-2)\le n$, hence $d\le1$. If $d=1$, write $i$ for its index and $k$ for its target. Flip both $k$ and a bit $b\notin\{i,k\}$. Layer $i$ loses its mark, while the $n-3$ unchanged parity layers retain theirs. For $n>5$ this exceeds two. For $n=5$ those two marks exhaust the permitted two without including index $k$, contrary to ($*$).

It follows that all layers through $x$ have parity type. Every two-bit flip of $x$ retains at least $n-2\ge3$ marks, so is full by ($*$). In the opposite layer at any index $i$, the $n-1$ points obtained by flipping $i$ and one other bit are therefore marked. They vary in each free coordinate, excluding coordinate type. Consequently every layer marks exactly the vertices of the same global parity as $x$.

Finally, for each $i$, the layer antipode $y_i$ of $x$ in layer $i$ is the other mark of its color. Each $y_i$ is full because every layer uses the same parity. Choose distinct $i,j,k$. The vertices $y_i,y_j$ share layer $k$ on the side opposite to $x$, and are marked there for the same color. Their distance is two, while the two chosen marks of a color have distance at least $m\ge3$. This contradiction proves the theorem. $\square$
