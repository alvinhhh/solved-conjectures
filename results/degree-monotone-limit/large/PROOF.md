# Trees with equal leaf depths

Write $h(n,k)$ for the minimum size of a graph of order $n$ saturated for degree-monotone paths on $k$ vertices, as in [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). Here a path is simple, and we orient it so that the ambient degrees are nondecreasing. Inserting a nonedge changes both endpoint degrees. We give a uniform construction for $k\ge9$. Put $D=k-4$, $q=k-1=D+3$ and define
\[
 L=\begin{cases}
  3\cdot2^{a-1}& D=2a,\\
  2^{a+1}& D=2a+1.
 \end{cases}
 \qquad t=L-2.
\]
Then
\[
 \limsup_{n\to\infty}\frac{h(n,k)}n
 \le \frac{60t+95}{41t+70}
 =\frac{60}{41}-\frac{305}{41(41t+70)} .
\]
For $k=9$ the bound is $455/316$ and for $k=10$ it is $695/480=139/96$. We prove this by exhibiting a ready saturated graph on $41t+70$ vertices with $60t+95$ edges.

A vertex is ready if raising its label by one with no change to the edges produces a nondecreasing path on $q$ vertices ending there or on $k$ vertices anywhere. The construction uses the lower two levels of the four-level construction in the [accompanying bounds](../bounds/PROOF.md). Its upper levels replace cycles of degree-four vertices by trees whose leaves also have degree four. For the earlier row and hub construction and a sufficient endpoint criterion see [Akbar Davoodi, §5](https://arxiv.org/pdf/2612.23384#page=7).

## Construction

Make a tree $T$ of diameter $D$ in edges. For even $D$ start at a central vertex with three children. For odd $D$ start at a central edge with two children at each endpoint. Extend each branch by binary branching until all leaves are at distance $a$ from the central vertex or the nearer endpoint of the central edge. Each internal vertex has tree degree three. There are $L$ leaves and $t=L-2$ internal vertices by the degree sum. Call the internal vertices adjacent to leaves parents. There are $p=L/2$ parents, each with two leaf neighbors. A given leaf has at least two leaves at distance $D$, reached through the center. Each parent is at distance $D-1$ from at least two leaves, obtained by omitting the last edge of such diameters.

Take five copies of $T$ indexed by $i$ modulo five. Number the internal positions from $0$ to $t-1$ with the parents first. Introduce $t$ hubs $H_j$ and join internal vertex $j$ of copy $i$ to $H_{j+s_i}$, with indices modulo $t$ and
\[
                  (s_0,s_1,s_2,s_3,s_4)=(0,p,0,p,0).
\]
Each hub has one neighbor in each tree. The parent indices and their shift by $p$ cover all indices since $2p\ge t$. Thus every hub has parents in at least two different trees.

At each leaf attach three new cubic vertices, called supports. For each of the $3L$ support positions, take the five corresponding supports in cyclic order of copies, join each consecutive pair through a separate new vertex of degree two, and add no other edges. These degree-two vertices are called lows. Each low sees two supports from different trees. Every support sees two lows and one leaf. All tree vertices now have degree four, and the hubs have degree five. The graph is connected. The numbers of lows, supports, tree vertices and hubs are $15L,15L,5(t+L),t$ respectively. This gives the stated order and size.

## Unmodified paths

At most one low and one support can precede the tree part of a path. It stays in one tree for at most $D+1$ vertices, and if it continues to a hub it must leave at an internal vertex, after at most $D$ tree vertices. Hubs are independent. Hence the maximum order is $D+3=q$.

A path ending at a specified leaf of order $q$ is obtained by starting with a low and a support at an opposite leaf and following a diameter. We can avoid any one other prescribed leaf or support in doing this. A path to a specified parent of order $q-1$ is obtained in the same way, stopping one edge earlier. It too can avoid any one prescribed leaf or support. Appending the hub of a parent yields order $q$.

## Changing one or two labels

All paths in this section use the new labels. A path with an unchanged prefix can always be checked in the original graph.

* Raising a leaf or hub preserves its order-$q$ path ending there. Raising a support gives order $k$ by following an order-$q$ path to its leaf and then visiting the raised support. Raising an internal tree vertex $c$ gives order $k$ by following an order-$(q-1)$ path to a parent in a different tree at the hub of $c$, then that hub and $c$.
* For a low $b$ with supports $z,z'$, the path $z,b,z'$ followed by a diameter starting at the leaf of $z'$ has order $3+(D+1)=k$ after raising $b$. This also handles every insertion at $b$. Neither support can be the other endpoint. If the other endpoint is a tree vertex, choose the order of the supports so the diameter is in a different tree.

These single changes give readiness. For the remaining missing edges we check the following cases.

1. **An internal vertex $c$ and a support, leaf or hub.** Use the single-raise path for $c$, choosing the parent prefix to avoid the other endpoint. If that endpoint is a hub it cannot be the hub of $c$.
2. **Two internal vertices $c,d$.** If some parent at the hub of $c$ is in neither affected tree, use that parent's prefix, the hub and $c$. Otherwise the two affected trees are distinct, and $c$ itself is a parent since its hub sees only one vertex in each tree. Take the order-$(q-1)$ path ending at $c$, then $d$ across the new edge and then the hub of $d$. The last three labels are five. This argument also covers a shared hub.
3. **A support and another support, leaf or hub.** Use the single-raise path for the first support. Its own leaf cannot be the other endpoint, and the starting leaf and support can be chosen to avoid the other endpoint.
4. **Two leaves, or a leaf and a hub.** Use the order-$q$ path ending at the leaf, avoiding the other endpoint, and append it across the inserted edge. The raised leaf has label five.
5. **Two hubs.** Use a parent prefix and the two hubs, both now labeled six.

All paths described have distinct vertices. Thus the graph is saturated and ready. A disjoint union of ready saturated graphs is again ready saturated. For a new edge across components use readiness at the endpoint of smaller original degree, breaking ties arbitrarily. An ending path extends across the edge, while an internal certificate of order $k$ already suffices.

For padding take $K_q$ and $K_{q+1}$ minus one edge in the latter case. Both are ready saturated. In the almost complete graph an increasing Hamilton path would have to begin with both smaller-degree vertices, which are nonadjacent. Raising one permits a Hamilton path from the other to the raised one. Each larger vertex ends a path in a $q$-clique, and adding the sole missing edge gives a clique. The coprime orders $q,q+1$ allow a bounded padding size for each residue modulo $41t+70$. The remaining vertices can therefore be filled by copies of the tree graph, proving the upper bound.

## Finite checks

[verify_blocks.py](verify_blocks.py) builds both these graphs and the [cycle blocks](LINEAR.md) for $k=9,10$. It exhausts the original paths in increasing order of degree, constructs witnesses on raising each vertex and inserting each missing edge, and checks each witness for length, distinctness, adjacency and order with the new labels.

| Type | $k$ | Order | Size | Single raises | Insertions |
|---|---:|---:|---:|---:|---:|
| Tree | 9 | 316 | 455 | 316 | 49,315 |
| Tree | 10 | 480 | 695 | 480 | 114,265 |
| Cycle | 9 | 164 | 240 | 164 | 13,126 |
| Cycle | 10 | 205 | 300 | 205 | 20,610 |

[padding.py](padding.py) checks the integer choices in the uniform bound for every $8\le q\le80$ and every $15(q-1)\le r<56q$. The proofs for arbitrary orders are independent of these tests.
