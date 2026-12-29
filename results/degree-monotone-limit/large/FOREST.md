# Sharp density when the fours induce a forest

Fix $k\ge9$. In a finite simple graph a degree-monotone path is a simple path whose ambient degrees in one orientation are nondecreasing. Call the graph saturated if it has no such path on $k$ vertices but inserting any missing edge, with both degrees updated, creates one. This is the saturation problem of [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12), restricted here to the following class.

* Call all vertices of degrees two, three and four lows, supports and fours, respectively. Every low has two support neighbors.
* Every support has two low neighbors and one four neighbor.
* Every vertex of degree at least five (hub) has only degree-four neighbors.
* The fours induce a forest.

There is no prescribed split of the neighbors of a four among these types.

Put $q=k-1$, $D=k-4$ and
\[
 L_* = \begin{cases}
 3\cdot 2^{a-1} & D=2a,\\
 2^{a+1} & D=2a+1,
 \end{cases}
 \qquad t=L_*-2,\qquad A=60t+95,\qquad B=41t+70.
\]
**Claim.** Every saturated graph in the class of order $v\ge 3$ and size $m$ satisfies $Bm\ge Av$. Equality is attained at every positive multiple of $B$ by the construction in [Trees with equal leaf depths](PROOF.md). Thus the lower limit of achievable densities as the order grows is exactly $A/B$. The lower bound below is independent of that construction. It does not apply to unrestricted saturated graphs.

## Hub insertions

First suppose there are no hubs. For two nonadjacent fours, insertion raises both to five. They can appear only at the end of a nondecreasing path, so a path of order $k$ requires an original path of order $q$ ending at one of them. Such a four has at most one four-neighbor. Indeed, all fours on its path form a terminal segment in a forest, so any other four-neighbor could extend the path to order $k$. Consequently the fours of forest degree at least two form a clique, of size at most two. Each tree path then has at most four vertices, and at most two lower-degree vertices can precede it (a low and a support, or a single vertex of degree one). Paths avoiding fours have order at most two. Hence there is no original path of order $q\ge8$, and by the same insertion argument *all* fours form a clique of size at most two.

If a support exists, insert an edge between a low and a four. The raised four can only be last. Deleting both changed vertices from a putative new monotone path leaves at most two consecutive runs of unchanged vertices, each with at most two vertices below degree four, and at most one unchanged four in total. This gives order at most $2+4+1=7$. If there are no supports, there are no lows either, and even an unoriented simple path has at most four vertices. One added edge gives at most eight. Both alternatives contradict saturation, since a complete graph in the class without hubs has order at most two (orders three through five violate the neighborhood or forest conditions). This also explains the small-order exception.

Now fix any hub $H$. A vertex of degree zero or one cannot exist. Inserting its missing edge to $H$ leaves $H$ a strict local maximum and the other changed vertex of degree at most two. Its only possible old neighbor is a four or a vertex of degree one. In the former case the old edge still points strictly upward, and in the latter the old pair can only give a path of order at most three using the new edge. Thus no path of order $k$ is created.

For each four $x$ write $g(x)$ for the largest order of an original nondecreasing path ending there. Two consequences of saturation are
\[
 \begin{array}{ll}
 g(x)=q &\text{if }x\text{ has no hub neighbor (a peak)},\\
 g(x)\ge q-1 &\text{if }x\text{ has a support neighbor}.
 \end{array}
\]
For a peak insert $xH$. The raised $x$ has label five and can continue only to the raised $H$, which is terminal. Without the new edge no new path is possible, and deleting the last vertex of a new path proves the first assertion. In particular a peak has forest degree at most one by the extension argument above.

For the second assertion take a support $z$ at $x$ and insert $zH$. Raising $H$ alone cannot help. The raised $z$ has label four, so a path leaving it by an old edge must continue to $x$, with at most a low before $z$. This was already allowed. In all other cases the path ends at $z$ or continues only to $H$. To reach order $k$ it must enter $z$ from $x$, giving an original prefix of order at least $k-2=q-1$ ending at $x$.

## Accounting for one tree

For a component $T$ of the four-forest let $n$ be its order, $E$ the number of incidences with hubs and $Z$ the number of supports at its vertices. The degree sum gives $Z=2n+2-E$. Globally the numbers of lows and supports agree by counting their mutual edges. The number of hubs is at most $\sum_T E/5$. Therefore
\[
 v\le\sum_T(2Z+n+E/5)=\sum_T(5n+4-9E/5),\qquad
 m=\sum_T(5Z+4n+E)/2=\sum_T(7n+5-2E).
\]
The second equality uses the exact sum of hub degrees. It suffices to prove nonnegativity for every tree of
\[
 F=(15-13t)n+(26t+31)E-35t-30,
\]
its contribution to the lower estimate on $Bm-Av$. A singleton has $g\le3$, so it has no support and $E=4$, giving $F=56t+109>0$.

In a nonsingleton tree every internal vertex sees a hub, so its tree degree is two or three. Write $L$ for the number of leaves, $b$ for the number of degree-two tree vertices, and $e$ for the number of hub incidences beyond one per internal vertex. There are $L-2$ tree vertices of degree three, and
\[
 n=2L-2+b,\quad E=L-2+b+e,\quad
 F=61(L-L_*)+(13t+46)b+(26t+31)e.                 \tag{1}
\]
If $b+2e\ge5$, then $L\ge2$ gives $F\ge-61t+(13t+31/2)5>0$. It remains to treat $b+2e\le4$.

## Peripheral depths

Here $e\le2$, so every leaf has a support. For every vertex $x$ of $T$,
\[
 g(x)=3+\operatorname{ecc}_T(x),
\]
where eccentricity is measured in edges. A farthest vertex is a leaf and can start the tree segment after a low and a support. Conversely there are at most two preceding vertices and the tree segment is simple. Thus the diameter is at most $D$. A leaf without a hub has eccentricity $D$, and any vertex with a support has eccentricity at least $D-1$.

There is a leaf without a hub. Otherwise $2\le L\le e\le2$ and $b=0$, giving a single edge whose leaves violate the support condition. The diameter therefore equals $D$.

Root the tree at its center for even $D=2a$, or split it at the central edge and root the two halves at its endpoints for odd $D=2a+1$. At depth $j$ from the corresponding root, eccentricity equals $D-a+j$. Indeed the endpoints of a fixed diameter have depth $a$ on opposite branches or sides. No vertex has greater depth, by its distance to an opposite endpoint. That endpoint realizes the stated maximum by the route through the center. Consequently leaves have depth $a$ or $a-1$, with every shallower leaf consuming at least one extra hub incidence. A tree vertex of degree two at depth below $a-1$ (that is, $j<a-1$) has no support and so consumes one extra hub incidence as well.

Complete the tree to the full tree of depth $a$ by filling every missing child position. The even center has capacity three, and all other nonterminal positions have capacity two, including the odd roots after the central edge is removed. The completed tree has $L_*$ leaves. A leaf at depth $a-1$ costs one leaf relative to completion. A degree-two tree vertex at depth $j$ lacks one child, costing $2^{a-j-1}$ leaves, including when it is a root. These counts add because the missing subtrees are disjoint and the shallow leaves are counted by their net increase. Let $s$ count shallow leaves and $r$ count degree-two tree vertices with $j<a-1$. Then
\[
 s+r\le e,\qquad L_*-L\le s+(b-r)+r\,L_*/3.
\]
Here $2^{a-1}\le L_*/3$ in both parities. In particular $L_*-L\le b+eL_*/3$. Substituting in (1) gives
\[
 F\ge (13t-15)b+\frac{17t-29}{3}e\ge0
\]
since $t\ge6$. This proves the claim.

Equality requires every hub to have degree five and every tree to have $b=e=0$ and $L=L_*$. Thus the tree must be full, each internal vertex has just one hub neighbor and each leaf has three supports. These are necessary conditions, with no assertion that arbitrary wiring gives saturation. The cited upper construction supplies the wiring for five copies and verifies readiness as well as saturation, so disjoint repetitions give the stated equality orders. The padding graphs used there for unrestricted orders need not belong to the restricted class.

The [finite check](forest.py) independently tests the small-surplus estimates on tree shapes through diameter seven. The proof above covers all diameters.
