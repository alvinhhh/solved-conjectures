# Restricted size Ramsey numbers with an odd number of odd star capacities

[Main counterexample](PROOF.md) · [Three two-leaf stars](FOUR.md) · [Five two-leaf stars](SIX.md) · [Further thresholds](SIX_MORE.md)

**Written supplement.** Take positive integer capacities $d_1,\ldots,d_p$. In star color $i$ the target is $K_{1,d_i+1}$. Set $S=\sum_i d_i$ and let $h$ count the indices with odd $d_i$, repetitions included. Assume $h$ odd. The other colors belong to a separate finite palette, with a family of forbidden completely edge-colored cliques of order at least two. Its finite Ramsey threshold $b\ge2$ means that some coloring of $K_{b-1}$ in this palette avoids the family, and none on $K_b$ does. Copies preserve the specified colors. All graphs are finite and simple.

We determine the value for all these parameters except for the two uniform ranges $S=h=3,b\ge7$ and $S=h=5,b\ge8$. The [three-star proof](FOUR.md) uses a finite enumeration for thresholds five and six. The [five-star proof](SIX.md) and its [continuation](SIX_MORE.md) use graph arguments through threshold seven. The conclusions hold for every auxiliary family of the given threshold. In particular the section on [distinct targets](#consequences-for-the-formula-in-the-earlier-literature) gives infinitely many counterexamples to the odd formula of Miralaei and Shahsiah, including three distinct star sizes. A single explicit example is proved separately in [the main text](PROOF.md).

Work in the notation of [Low, revised version, 7 December 2026](https://arxiv.org/abs/2612.04750v2), Theorems 3.1 and 7.1 and Appendix A.1. This is a question suggested by the omission in [v1, Section 5.3](https://arxiv.org/pdf/2612.04750v1), as v2 explicitly makes clear. No claim of priority is intended.

By Low’s Theorem 3.1 the mixed Ramsey order is $n=(S+1)(b-1)+1$. Set $k=S+1$, $q=b-1$, $n=kq+1$, $r=(k+1-h)/2$, $u=\lfloor k/r\rfloor$. Thus $k$ is even and $1\le r\le k/2$. Write $F$ for the graph of edges deleted from $K_n$ and $M$ for the maximum number of deletions retaining forcing. In all avoidance constructions any additional deleted edges are simply omitted. The answer is $\binom n2-M$.

For an induced vertex set $X$ of the deletion graph write $w(X)=2e(X)-|X|$. Call $X$ good if it has no isolated vertex, has order $k+1$, and has weight at least $h$, equivalently at least $k+1-r$ edges. By [Low, Theorem 7.1](https://arxiv.org/pdf/2612.04750v2#page=14), the existence of any good set implies avoidance, without a support hypothesis. Indeed, by Lemma 5.4, the complement on that set decomposes into $j=\max(0,k-e(X))$ two-factors and $S-2j$ matchings. Since $j\le (S-h)/2$, allocate the two-factors among star colors up to the capacities $\lfloor d_i/2\rfloor$, then use the matchings for the remaining units of degree. Split the other vertices into $q-1$ sets of order $k$, using a one-factorization in each, with $d_i$ matchings per color. For pairs across parts copy a pattern-free auxiliary coloring of $K_q$. Any auxiliary clique uses at most one vertex per part.

Conversely, in any avoiding coloring let $L$ be the union of the deletion graph and all star-color edges. Then $\alpha(L)\le q$, so $\chi(L)\ge k+1$. Any $K_{k+1}$ in $L$ gives a good set, by the degree bound $S$ and the bound $\sum_i\lfloor(k+1)d_i/2\rfloor$ on the number of star edges. These arguments use only the specified threshold of the auxiliary family in its separate palette.

## Upper bounds from components

A connected component admits a connected induced subset of each positive order up to its size, by removing leaves of a spanning tree. Thus a component on more than $k$ vertices contains a good set. A deletion graph supported on at most $k$ vertices has at most $D=\binom k2$ edges. The bound $D$ is attained by a clique and isolates by Low's support-bounded necessity direction.

Assume henceforth the support has at least $k+1$ vertices and there is no good set. Every isolate-free odd set of order at most $k+1$ has weight at most $h-2$. Indeed one can enlarge by pairs, either taking an edge in the remaining support or, if it is independent, two vertices with neighbors in the current set. This never decreases weight. This pair extension also appears in the [AFTD analysis of OP-3005 for one odd capacity](https://rainwangphy.github.io/aftd-platform/blog/2026-12-07-op-3005/).

Let $Z$ be the union of components containing cycles, $z=|Z|$, and $y=e(Z)-z\ge0$. All remaining components are trees, counting isolates. Write $T$ for their number. In particular $e(F)=n-T+y$.

If $z>k$, take cyclic components in any order up to the first partial sum exceeding $k$. The preceding sum must be exactly $k$, because otherwise the last component can be trimmed to a connected part of order at least two and the cost in edges relative to vertices is at most one. Place any earlier component last in that prefix and any later component first after the prefix. Interchanging that earlier component of order $s$ and the next one of order $t$ shows that $s=t$. For $t>s$ one crosses $k$ without hitting it, and for $t<s$ the next addition of $s$ does likewise. Hence all cyclic components have a common order dividing $k$. For any union of cyclic components of total order $k$ with an edge outside, shorten one component by one vertex keeping it connected and add the outside edge. This costs at most two edges relative to order, so requires $r=1$ to avoid a good set. Moreover all those components must be simple cycles, since any connected graph containing a cycle other than the whole graph has a proper cycle which can be extended to a connected induced set of order one less, retaining a cycle. Thus if $z>k$ then $r=1$, $y=0$ and $z<n$, because the common order cannot divide $n=kq+1$. If $z=k$, the same shortening argument gives $r=1$, $y=0$. In either case $e(F)\le n-1$.

Now $z\le k-1$. If some tree has order at least three, the largest $r+y$ nontrivial trees (or all if fewer) together with $Z$ have total order at most $k$. Otherwise one can fill $k+1-z\ge2$ vertices from these trees using connected parts of order at least two. To see this, take a shortest nonincreasing prefix meeting the required order. Twice the prefix length is at most the required order, since for length at least two the preceding sum is at least twice its length plus one. Vary each contribution between two and the available order. The resulting set has at least $k+1+y-(r+y)$ edges. Since the support exceeds $k$, there are more than $r+y$ nontrivial trees, and each tree after these largest ones has order at most $u$. At least $n-k$ vertices remain in these smaller trees, so $T\ge r+y+\lceil(n-k)/u\rceil$. It follows that
$$
 e(F)\le P:= n-r-\left\lceil\frac{n-k}{u}\right\rceil .
$$
A forest attaining this count with no good set is obtained by taking $r$ paths of total order $k$, each of order at least $u$, distributing the remainder $k-ru$ on one of them, then paths on the remaining $n-k$ vertices in groups of size $u$ with a possibly shorter last group. Any $r$ components together have at most $k$ vertices.

If every tree has order at most two, let $W=w(Z)=z+2y$. For odd $z$, we have $W\le h-2$. For positive even $z$, let $d$ be the least degree on $Z$. Removing a vertex of degree $d$ leaves no isolates, since either $d\ge2$ or the removed vertex was a leaf in a component containing a cycle. Thus
$$
 W-2\lfloor 1+W/z\rfloor+1\le W-2d+1\le h-2.
$$
In particular $W\le(h-1)z/(z-2)\le2(h-1)$. When $z=0$ use $W=0$.

## Formula and attainment

For $u=2$, let $a=h-1$ and let $x=2\lfloor\sqrt a/2\rfloor$ be the largest even integer not exceeding $\sqrt a$. Put
$$
 B_h=\max\left\{x(x+2),\ a+2\left\lfloor\frac{a}{x+2}\right\rfloor\right\}.
$$

The values obtained are
$$
 \begin{array}{ll}
 u=2:& M=\max\{D,(n-1+B_h)/2\},\\
 u\ge3,\ r\ge2:& M=\max\{D,P\},\\
 r=1,\ k\ge8:& M=\max\{D,n-1\}.
 \end{array}
$$
For $k=2$ the first line takes precedence. In the two remaining parameter pairs $(k,h)=(4,3),(6,5)$ the last expression is an upper bound.

For $(k,h)=(4,3)$ the upper bound is attained for $q\le5$. For $(k,h)=(6,5)$ it is attained for $q\le6$. The [four-cycle argument](FOUR.md), [six-cycle argument](SIX.md) and [continuation through order 31](SIX_MORE.md) extend the small cases below. For larger $q$ in those two rows there is a uniform lower bound $M\ge\max\{D,\lfloor3n/4\rfloor\}$, and we give the precise remaining independence questions.

In every use below a critical subgraph for chromatic number $k+1$ is chosen minimal under both edge and vertex deletion among subgraphs of chromatic number greater than $k$. It then has chromatic number exactly $k+1$ and minimum degree at least $k$, since a coloring extends over a vertex of smaller degree. For a noncomplete such graph on $m$ vertices, $k\ge4$, the degree excess $2e-km$ is at least $k-2$ by Dirac, with equality possible only on $2k+1$ vertices. See also [Bernshteyn and Kostochka, Theorems 1.2 and 1.4](https://arxiv.org/pdf/1609.09122v4#page=2).

### When most components are edges

First, $u=2$ implies $3r>k$, or $k>3(h-1)$. We evaluate the maximum feasible even weight on a positive even number $z$ of vertices in the bound derived above. Include weight zero separately for an empty graph. Write $v=z-2$, a positive even integer. The constraints are
$$
 z\le W\le z(z-2),\qquad W\le a+2\lfloor W/z\rfloor.
$$
Writing $m=\lfloor W/z\rfloor$ gives $mv\le a$. Hence the upper bound for fixed $v$ is
$$
 \min\{v(v+2),\ a+2\lfloor a/v\rfloor\}.
$$
For $v^2\le a$, the first term is attained by the complete graph. For $v^2>a$, the second term is feasible whenever $v\le a$. Indeed it equals $(v+2)\lfloor a/v\rfloor+(a\bmod v)$, so its quotient on division by $z$ is exactly $\lfloor a/v\rfloor$ and it is even. For $v>a$ no positive candidate is feasible. All feasible orders are at most $k-1$ because $v\le a$ and $k>3a$. The first branch increases and the second is nonincreasing. Thus for $a\ge2$ it suffices to use $v=x$ if positive and $v=x+2$ (which is at most $a$), giving exactly $B_h$. For $a=0$ only weight zero is feasible and the formula gives zero.

For $h\ge3$, $z=W=h+1$ is feasible, so $B_h\ge h+1$. The bound from the forest case satisfies $P=(n-1)/2+(h-1)/2$. In the case of trees of order at most two, odd $z$ gives $e(F)\le(n+h-2)/2$ and even $z$ gives $e(F)\le(n-1+B_h)/2$, since at least one isolate is left in this last case. These prove the claimed upper bound.

Use a matching on $n-1$ vertices for $B_h=0$. Otherwise take maximizing $z,W$, put a graph with $(W+z)/2$ edges on $z$ vertices with degrees differing by at most one, and take a matching on $n-z-1$ other vertices and one isolate. The almost regular graph exists by minimizing the degree-square sum for this edge count. If two degrees differ by at least two, one can transfer an edge from the higher-degree vertex to the lower-degree one, using a neighbor of the former distinct from and nonadjacent to the latter. Its minimum degree is $d=\lfloor 1+W/z\rfloor\ge2$.

Any isolate-free set of order $k+1$ would have to use an odd number of vertices from this graph. Removing one vertex costs at least $2d-1$ in weight. Removing $s\ge3$ vertices costs at least $s(d-1)\ge2d-1$, since at least $sd/2$ edges are removed. The matching contributes zero, so no good set exists. In the pure matching case this follows from parity. To see forcing, any avoiding coloring would give a $(k+1)$-critical subgraph $Q\subseteq L$ with no $K_{k+1}$. Its total degree excess over $k$ is at most $B_h$, because each vertex has at most $k-1$ star edges and all the positive excess of deletion degrees over one sums to $B_h$. For $k\ge4$, Dirac's bound as quoted in [Low, Lemma 5.6 and its proof](https://arxiv.org/pdf/2612.04750v2#page=11) requires excess at least $k-2$, impossible since $B_h\le2(h-1)<k-2$ (for $h=1$, use $k\ge4$). When $k=2$, $L$ is the union of two matchings, hence bipartite.

### When longer path components are possible

Suppose $u\ge3$. The case of trees of order at most two gives at most $(n-1)/2+h-1$ edges. For $q=1$, $k\ge4$ this is at most $D$, and for $r=1,q\ge2$ it is at most $n-1$. For $r\ge2$ we have $k\ge6$ and $h-1\le k-4$. If $n\le D$ the bound is at most $D$, and if $n>D$, then $n\ge D+1\ge6(k-4)$, so the same bound is at most $\lfloor 2n/3\rfloor\le P$, the last inequality following from $3r\le k$ and $u\ge3$. Finally for $r=1$ one has $P\le n-1$. This completes the upper bounds.

For $k\ge8$ the forest above with $P$ edges is forcing. When $r=1$ take instead $q$ disjoint cycles of length $k$ and one isolate, with $n-1$ edges. There is no good set in this construction either. A subset of order $k+1$ without isolates must take partial nonempty portions from at least two cycles, since a single partial portion would have size one modulo $k$. Each such portion costs at least one edge relative to its order. In both constructions $\Delta(L)\le k+1$ and $L$ has no $K_{k+1}$. By [Rabern and Vlessis, Theorem 1.1, 23 December 2026](https://arxiv.org/pdf/2612.39535v1#page=1), applied with parameter $k+1\ge9$, this implies $\chi(L)\le k$, contradicting avoidance. This uses the recent proof of the Borodin–Kostochka conjecture as a cited theorem, also announced by [Wang](https://arxiv.org/abs/2612.33470).

For $k=6,r=2$, the extremal forest above consists of disjoint three-vertex paths and one isolate. If an avoiding coloring existed, take a 7-critical subgraph $Q$ on $m$ vertices of $L$. Since this has minimum degree six, its induced deletion graph has no isolates and consists of edges and three-vertex paths. Hence
$$
  2e(Q)-6m\le \lfloor m/3\rfloor-3\mathbf 1_{m\text{ odd}},
$$
using the three odd capacities. The [Kostochka–Yancey bound, Theorem 3](https://arxiv.org/pdf/1209.1050#page=3) gives $2e(Q)-6m\ge 2(m-7)/3$, impossible if $m>14$. For $m\le14$, the excess is at most four for even orders and less than four for odd orders. This contradicts Dirac's bound and its even-order strictness from Low, Lemma 5.6, since $Q$ cannot be complete.

## The two small values with all capacities one

In this section $k\in\{4,6\}$ and $h=S=k-1$, so the star-colored edges form $k-1$ matchings. Write $F_0=qC_k\sqcup K_1$. This has no good set by the two-partial-portions argument above. For $k=6$, $2qC_3\sqcup K_1$ works equally well for that argument, since three divides six.

**Small thresholds.** For $q\le3$ the exact value is $M=\max(D,n-1)$. Indeed suppose an avoiding coloring exists for $F_0$, and take a vertex-minimal induced subgraph $G$ of $L$ with $|G|>k\alpha(G)$. Put $t=\alpha(G)$. Deleting one vertex shows $|G|=kt+1$, and deleting a closed neighborhood shows $\delta(G)\ge k$, since an independent set in its complement can be augmented by the chosen vertex. In particular every vertex of $G$ is incident with a deletion inside $G$. The isolate of $F_0$ is absent, so $t\le q-1$. The case $t=1$ is excluded by absence of a good set.

In fact $t=2$ is impossible for *any* $q$. There are then $2k+1$ vertices. The restricted deletion graph consists of whole cycles and induced paths of order between two and one less than the common cycle length. There are at least two path components by reduction modulo that length, which divides $k$. Thus there are at most $2k-1$ deletions and at most $k(k-1)$ star edges, so the complement $T=\overline G$ has at least $k^2+1$ edges. It is triangle-free with all degrees between $k-1$ and $k$. It is nonbipartite because an independent side of order $k+1$ in $T$ is impossible.

A shortest odd cycle of length $l$ is induced, and each outside vertex has at most two neighbors on it. Otherwise among consecutive neighbor gaps one is odd and has length at most $l-4$, yielding a shorter odd cycle through the outside vertex. Thus $l(k-1)\le 2(2k+1)$, forcing $l=5$ for both values of $k$. By Mantel's theorem
$$
 e(T)\le5+2(2k-4)+(k-2)^2=k^2+1.
$$
Equality forces all outside vertices to have two neighbors on the cycle, and the outside graph to be $K_{k-2,k-2}$. The two sides have disjoint sets of neighbors on the cycle by triangle-freeness. Thus at least one side sees exactly two cycle vertices and those two have degree $k$. For $k=6$ this contradicts the sum of degrees of the cycle vertices, which is $26<2\cdot6+3\cdot5$.

For $k=4$ equality requires precisely seven deletions in $G$, hence one four-cycle and paths of orders two and three. We show directly this is impossible. The two outside sides of the bipartite graph see disjoint subsets of the five-cycle. Every cycle vertex needs an outside neighbor, since its degree in $T$ is at least three. Consequently the subsets have sizes two and three. Number the cycle $0,1,2,3,4$ so the first side sees $0,2$. Both vertices on that side see both of these. The other side must use the nonconsecutive pairs $1,3$ and $1,4$. In $G$ this gives a triangle $A$ consisting of vertex 1 and the first side, adjacent to two nonadjacent tips $x=3,y=4$. The remaining four vertices form a clique $B$, consisting of 0, 2 and the other side. Each tip has two neighbors in $B$, and these pairs partition $B$. No other edges are present.

Each tip needs two deletions, since its degree is five. In $A\cup\{x,y\}$ at least three edges must be deleted, since three matchings cover at most six of its nine edges. Consider where the deleted four-cycle lies.

* If it lies in $B$, both tips must have degree two among the remaining deletion components $P_3\sqcup K_2$, which have only one such vertex.
* If it lies in $A\cup\{x,y\}$, it must contain all of $A$, or an omitted vertex of $A$ has no deletion neighbor left. Say it contains $x$. The tip $y$ must use its two neighbors in $B$ as the ends of the deleted three-vertex path. The other two vertices of $B$ form the deleted edge. But then $B\cup\{x\}$ has seven undeleted edges of $G$, too many for three matchings.
* If it crosses, it must use one tip and three vertices of $B$. A lone vertex of $B$ has only one neighbor across, the two tips are nonadjacent, and the crossing graph consists of two disjoint stars. The remaining vertex of $B$ must use a deleted edge to the other tip, leaving at most two deletions in $A\cup\{x,y\}$, a contradiction.

This completes the small-threshold proof. The independent enumeration in [odd_check.py](odd_check.py) also checks the 20 possible labeled complements with the cycle and bipartition fixed and all 165 distinct embeddings of the required deletion graph in the resulting isomorphism type.

**A lower bound for every threshold.** Disjoint paths of order four, with a final shorter path if needed, give
$$
  \max\{D,\lfloor3n/4\rfloor\}\le M\le\max\{D,n-1\}.
$$
There is no good set, since $r=1$ and no component has order $k+1$. Suppose avoidance and take the minimal induced obstruction $G$ as before. Every nontrivial cut of $G$ has at least $k$ edges. Indeed on each shore of order $s$ we can discard up to $(s-1)\bmod k$ vertices without changing $\lceil s/k\rceil$. The two allowances sum to $k-1$ since the two orders sum to $kt+1$. If there are at most that many crossing edges, assign each to a shore within these allowances and remove its endpoint there. Minimality supplies independent sets of the original rounded sizes in both remaining shores. Their union has size $t+1$, a contradiction.

Since $\chi(G)>k$, take a $(k+1)$-critical subgraph $Q$ on $m$ vertices and write $d=(k+1)m-2e(Q)$. Let $p$ be the number of induced deletion paths on these vertices. Minimum degree $k$ ensures all have orders two through four. Thus $d\ge2p\ge m/2$, and for odd $m$ we have $d\ge m/2+k-1$ by matching parity. [Kostochka and Yancey, Theorem 3](https://arxiv.org/pdf/1209.1050#page=3) gives
$$
 d\le 2m/k+(k-2)(k+1)/k.
$$
This excludes odd $m$ for both values of $k$, so the vertices of $Q$ form a proper shore in $G$.

There are at most $d-2p$ crossing star edges, by counting unused star degree on this shore. A path fragment of order $s$ has at most $4-s$ crossing deletion edges since its ambient path has order at most four. Thus the cut size is at most
$$
 d-2p+4p-m\le 2d-m.
$$
When $k=4$, the even-order critical graph cannot be 5-Ore, since each Ore composition adds the two orders and subtracts one, starting at five. [Rabern and Vlessis, inequality (2.2)](https://arxiv.org/pdf/2612.39535v1#page=3) gives $d\le m/2+1$, so the cut size is at most two. When $k=6$, the preceding Kostochka–Yancey bound yields cut size at most $(28-m)/3$, which is below six for $m>10$. At $m=8,10$, the strict even-order Dirac bound requires $2e(Q)-6m>4$. This is impossible since $2e(Q)-6m=m-d\le m/2\le5$ is even. There are no smaller even orders by minimum degree. All cases contradict the cut bound or density.

**What remains.** For $q\ge4$ in these two cases, attaining $n-1$ requires exactly $qC_4\sqcup K_1$ for $k=4$, or either $qC_6\sqcup K_1$ or $2qC_3\sqcup K_1$ for $k=6$. For $z<k$ the other bounds above are strictly smaller than $n-1$. For $z=k$ equality would force $y=0,T=1$. The sole tree would have $n-k=k(q-1)+1>k$ vertices, giving a good set. In the cyclic case $z>k$ the common cyclic order divides $k$, and there is one tree component. The order of this tree is congruent to one modulo the cycle length. Order greater than one is excluded because one can then take enough complete cycles on $k$ minus that cycle length vertices, plus a connected part of the tree on one more vertex than that length. This would give a good set.

It would suffice to show that the indicated deletion graph, united with any $k-1$ edge-disjoint matchings on its complement, has independence number at least $q+1$. A minimal induced obstruction has order $kt+1$, minimum degree $k$, maximum degree at most $k+1$, and $t\le q-1$. The [computer-assisted exclusion](FOUR.md) gives $t\ge5$ when $k=4$. The [six-cycle and triangle exclusions](SIX_MORE.md) give $t\ge6$ when $k=6$. The cited Borodin–Kostochka theorem does not cover these maximum degrees.

## Consequences for the formula in the earlier literature

The [author-posted text of Miralaei and Shahsiah, Conjecture 5.4](https://www.researchgate.net/publication/340234993_On_the_multicolor_size_Ramsey_number_of_stars_and_cliques) ([published article](https://doi.org/10.1016/j.disc.2020.111899)) gives, for ordinary clique targets and odd $h$, the prediction
$$
 M_{\rm MS}=\max\{\tbinom{k}{2},(n-1)/2\}.
$$
The [nine-vertex example](PROOF.md) refutes this. There is also an infinite family with pairwise distinct star targets. Take any even $k\ge10$, capacities $(1,3,k-5)$, and an ordinary auxiliary clique $K_b$ with $b\ge k$. Here $h=3$, $u=2$, $B_3=4$ by the bounds above. Consequently
$$
 M=(n-1)/2+2=M_{\rm MS}+2 .
$$
The construction is a four-cycle, a matching on $n-5$ vertices and a single isolate. The strict inequality here needs only Dirac's critical graph bound and the elementary degree count on a hypothetical clique of order $k+1$. Indeed any isolate-free set of that odd order uses exactly three vertices of the four-cycle, hence has weight one. This contradicts the required weight three. Outside the four-cycle every vertex of $L$ has degree at most $k$, and the other four have degree at most $k+1$. A noncomplete $(k+1)$-critical subgraph requires excess at least $k-2>4$.

The smallest member of this displayed family has $(d_1,d_2,d_3)=(1,3,5)$, $b=10$, $n=91$. It gives $\widehat r^*=4048$, while the prediction is $4050$.

## Why the small independence question is necessary for a threshold-only formula

For either exceptional $k$, the assertion that the answer depends only on $S,h,b$ for every auxiliary family and every $q$ implies attainment of the proposed $n-1$ bound at each $q\ge4$. Here is a reduction that avoids assuming arbitrary clique-free graphs can be colored in an arbitrary auxiliary palette.

For $q\ge6$, take as auxiliary colors the two-element subsets of $[q]$. Forbid all colored triangles and four-cliques that do not arise by injectively labeling their vertices in $[q]$ and giving each edge the pair of its endpoint labels. Also forbid all colored $(q+1)$-cliques. This family has threshold $q+1$ by the natural labeling of $K_q$. We claim that $F_0$ retains forcing for this family. In an avoiding coloring let $J=\overline L$, the graph of auxiliary edges. Each vertex is missing at most $k+1$ neighbors. For every edge $uv$ of $J$, its common neighborhood has at least $n-2(k+2)>2(k+1)$ vertices. This neighborhood induces a connected graph, since in a disconnected induced graph every component has at most $k+1$ vertices by considering a vertex in a different component, and a smallest component has at least half the order outside it. The same connectivity holds for each single neighborhood.

A triangle determines the label of each of its vertices uniquely by intersecting the two incident edge labels. The labels it assigns to $u,v$ do not depend on the third vertex, by moving that vertex along a path in the common neighborhood and using the four-clique rule at each step. Thus each edge has a consistent label for each end. The connectedness of each single neighborhood then identifies the labels assigned at any vertex by all its incident edges. We obtain a proper $q$-coloring of $J$, which yields a clique of order at least $k+1$ in $L$, a contradiction.

For the ordinary one-color auxiliary clique $K_{q+1}$, a union of the proposed deletion graph and $k-1$ edge-disjoint matchings with independence number at most $q$ gives avoidance directly. If *every* extremal cycle type listed above fails to force at some $q\ge4$, this failure persists for all larger $q$. Add groups of $k$ vertices, with the prescribed cycles in each, one-factorize the other internal edges by restriction from $K_k$, and give all crossing edges the auxiliary color. An auxiliary clique grows by at most one vertex per new group. Thus failure at any such threshold would give differing answers for two palettes of the same threshold at some $q\ge6$. Conversely, success for at least one cycle type with the ordinary auxiliary clique at each $q$ proves the same formula for every auxiliary family. This leaves precisely the stated two independence questions for the general threshold-only prediction.

## Source and verification notes

The catalogue question asks for a value and supplies no candidate equality of its own. [Low v1](https://arxiv.org/abs/2612.04750v1) and [v2](https://arxiv.org/abs/2612.04750v2) distinguish the unrestricted minimum deletion problem from the restricted size problem. The latter explicitly omits the odd branch in Appendix A.1. [Javadi and Miralaei, Theorem 1.4](https://doi.org/10.1016/j.disc.2025.114676) concerns positive even parity. The [public AFTD argument for OP-3005](https://rainwangphy.github.io/aftd-platform/blog/2026-12-07-op-3005/) already removes the support bound for one odd capacity. A focused search on 25 December 2026 for the original and revised titles, OP-3005/3006, the authors, Conjecture 5.4, and odd restricted size Ramsey numbers did not locate the counterexample or a general odd-case determination. This is a limited search.

The arithmetic loop in [odd_check.py](odd_check.py) checks the formula on sample parameters. For $k=4$, [verify.py](verify.py) checks the 56 five-neighbor choices at $q=2$, and the finite enumeration in [odd_check.py](odd_check.py) checks the order-nine obstruction at $q=3$. Those two proofs do not require computation. The cases $q=4,5$ use [four_check.py](four_check.py) as part of their proof.
