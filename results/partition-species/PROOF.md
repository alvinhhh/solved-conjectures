# Counting natural conjugacy classes with incidence graphs

Let $P_X$ consist of partitions of $X\sqcup X'$ for a finite set $X$.
In a product stack the first factor above the second and identify the
two middle rows. Keep the induced partition on the outer rows.
Write $A\sim B$ when some $G,H\in P_X$ satisfy
$$
 AG=GB,\qquad BH=HA,\qquad HAG=B,\qquad GBH=A.
$$
Use witnesses in the specified monoid throughout. The symbol $n$ in
$n$-conjugacy stands for *natural*. We also write $n=|X|$.

We construct a species answering [Problem 7.7 of Araújo et al.](https://arxiv.org/pdf/2301.04252v3#page=51).
The two finite formulas below count its isomorphism types using vertex
permutations, with no conjugacy tests. We give a proof of the bridge
to the four equations to make precise which restrictions on witnesses
are needed. For partial Brauer diagrams the distinction changes the answer
already at $n=3$, as detailed in [the paired case](BRAUER.md).

## 1. The species

On a label set $X$, take bipartite graphs with distinguished upper and
lower sides. The edges have labels in bijection with $X$. Both sides have
no isolated vertices. Include a partial matching **between the vertex
sets**, independent of the edges. Mark its participants. The vertices
carry no names, so isomorphisms on a fixed label set preserve sides, edge labels and the
matching. Equivalently the two endpoint maps specify two partitions of
$X$, and a partial matching joins blocks of these two partitions.
This convention also specifies the empty object.

For a set $A$ of edges call an incident vertex *exposed* if it is marked
or has an edge outside $A$. Impose the following condition.

> Every connected set of at least two edges has two distinct exposed
> upper vertices or two distinct exposed lower vertices.

Connectivity here uses shared endpoints only. The partial matching plays
no role in it. Two parallel edges on their own would violate the condition,
so the graphs are simple. Simplicity alone is insufficient. For example,
two edges meeting at a common upper vertex, with no marked vertices,
fail the condition.

To pass from a partition diagram to the graph, take each nonempty row
part of a block as one vertex and match the two parts of every transversal
block. Edge $i$ joins the vertices containing $i$ and $i'$. Conversely
identify matched vertices as whole blocks and leave unmatched ones as
one-row blocks. These operations are inverse. Transport of the labels
along a bijection acts on both ends of each edge and transports the
matching. Identities and composition are preserved, and the two maps
commute with transport.

The condition is precisely [Definition 5.3, p. 32](https://arxiv.org/pdf/2301.04252v3#page=32).
Indeed, on restriction to $A\sqcup A'$ an incident vertex is exposed
exactly when its block remains transversal or has been shortened.
With no surviving transversal the first clause applies. With one
surviving transversal there is one distinguished exposed vertex on
each side, and one further exposed vertex on either side is necessary
and sufficient. With at least two surviving transversals the condition
holds automatically. In particular it is necessary to retain the information on which vertices are
marked when testing normality.

### Testing the condition without enumerating edge sets

For each upper vertex $u$ and lower vertex $v$, allow edges to be
adjacent only through vertices other than $u,v$. Keep every component
in this modified adjacency whose only possible marked endpoints are
$u,v$. Check that **the union** of all kept components is a matching
of edges in the original bipartite graph. In particular even at $u$ or
$v$ no two kept edges may meet.

If this fails, take a connected component of that union in the original
adjacency with at least two edges. Every incident vertex other than $u,v$
is unmarked, and all its incident edges are in this same component.
Thus the component violates the condition. Conversely suppose $A$ violates
the condition. Pick $u,v$ covering all its exposed endpoints, choosing
arbitrarily on a side without one. Every allowed step from $A$ stays
inside $A$, and $A$ meets no other marked vertex. The union therefore
contains $A$ and fails the matching test. For the empty graph there is
nothing to check. A traversal of incidence lists which scans each allowed
vertex once per choice of $u,v$ gives an $O(n^3)$ test with $O(n)$ space.

## 2. Isomorphism type series and cycle index

Let $a_{n,r}$ count the isomorphism types with $n$ edges and $r$ matched
pairs. The rank of a diagram is the number of transversals.
For a partition $\lambda=(1^{m_1}2^{m_2}\cdots)$ write
$z_\lambda=\prod_j j^{m_j}m_j!$.
Take three cycle types $\lambda\vdash r,\mu\vdash p,\nu\vdash q$ and
permutations $\rho,\alpha,\beta$ of these types. Use $r+p$ upper and
$r+q$ lower vertices. Match the first $r$ vertices on each side by index.
Let $\mathcal O$ be the set of orbits of
$$
 (\rho\sqcup\alpha)\times(\rho\sqcup\beta)
$$
on the rectangular array of cells. For $U\subseteq\mathcal O$ use its
union as the occupied cells and let $I(U)$ be one if there are no
isolated vertices and the test of §1 passes, zero otherwise. Then
$$
 \boxed{\displaystyle
 Z(\mathbf p;y)=
 \sum_{r,p,q\ge0}\;\sum_{\lambda\vdash r,\,\mu\vdash p,\,\nu\vdash q}
 \frac{y^r}{z_\lambda z_\mu z_\nu}
 \sum_{U\subseteq\mathcal O} I(U)\prod_{O\in U}p_{|O|}.}
$$
Here the $p_j$ are the power-sum variables of the cycle index. Specializing
$p_j=x^j$ gives $\sum a_{n,r}x^ny^r$. The sum is locally finite since
$r+p,r+q\le n$ for every term of degree $n$.

To prove the formula, forget the edge labels and temporarily label the
vertices. The group preserving the displayed matching and sides is
$S_r\times S_p\times S_q$. A fixed array is exactly a choice of cell
orbits. For each unlabelled object its stabilizer acts faithfully on the
occupied cells, since all vertices are incident. Conversely every
automorphism of the edge structure induces these vertex permutations.
Summing the cycle monomials over the stabilizer and dividing by its size
gives the cycle index contribution of the object. Summing instead over
all arrays and all group elements fixing them, then dividing by the
group order, gives the same average. Grouping the permutations by cycle
type yields the formula.

### A square formula using just one permutation

Regard each whole block as a vertex. Put an arc from the block of $i$
to the block of $i'$ for every $i$. Loops are allowed. There are no
repeated arcs by §1. A vertex present as both a tail and a head
corresponds to a marked pair. Split each vertex into its outgoing and
incoming copies, omitting empty copies, for the test in §1.

Pad the vertex set to size $2n$ by isolated vertices. For $s\in S_{2n}$
let $\mathcal C(s)$ be the cell orbits of $(u,v)\mapsto(su,sv)$.
Let $J(U)$ test the split graph just defined and $r(U)$ count vertices
present on both sides. A second expression is
$$
 \boxed{\displaystyle
 \sum_r a_{n,r}y^r=
 \sum_{\theta\vdash 2n}\frac{1}{z_\theta}
 \sum_{\substack{U\subseteq\mathcal C(s_\theta)\\
                  \sum_{O\in U}|O|=n}} J(U)y^{r(U)},}
$$
where $s_\theta$ has cycle type $\theta$. This follows from Burnside's
lemma. Isomorphisms of the occupied arcs are exactly relabelings of
their incident vertices, extendible arbitrarily to the equally many
unused vertices. Permutations of the unused vertices therefore require
no additional factor. The only allowed action is simultaneous on rows
and columns.

Extracting a coefficient requires a finite sum. The polynomial bound
above applies to testing a single graph.

## 3. Why this counts the four-equation classes

[Theorem 5.8, p. 34](https://arxiv.org/pdf/2301.04252v3#page=34)
already classifies full partition conjugacy by simultaneous relabeling
of normal forms. Here is a self-contained argument using the incidence
criterion. It is also the basis of the formal verification.

A colouring of a diagram is a choice of zero or one for each block.
Write $u\,P\,v$ when the two vectors of colours on the rows are so
obtained. Two positions lie in the same block exactly when their colours
agree in every colouring. Stacking is relational composition, since
colours extend precisely when they are constant on every component of
the glued diagram. Components confined to the middle may be coloured
arbitrarily. The relation is rectangular. If $x\,P\,y$, $z\,P\,y$
and $x\,P\,w$, then $z\,P\,w$, by agreement on the through blocks.

The four equations for $P,Q$ are equivalent to
$$
 (GH)P=P=P(GH),\qquad Q=HPG.
$$
For example the intertwining equations turn $GBH=A$ into the two
stabilizations. Substitution gives the converse and shows $HG$ stabilizes
$Q$ on both sides. Witnesses compose by multiplying the forward factors
in order and the reverse ones in reverse order. Thus the relation is an
equivalence, and simultaneous permutations always give conjugates.

### Existence

Call an index inactive if both positions are singleton blocks. Suppose
$P$ fails the incidence test on a connected set $A$ of at least two
indices. For each side $c$ choose $f_c\in A$ incident to the sole exposed
vertex on that side if there is one, otherwise any index of $A$.
Choose $r\in A$. Let $T_c$ relate a vector $u$ to $w$ when

* on $A$, $u$ is constant on each restricted row block of side $c$,
* $u=w$ off $A$,
* $u(f_c)=w(r)$.

These equality constraints define a partition. Set $G=T_{\rm upper}$
and $H=T_{\rm lower}^{\rm op}$, where the superscript exchanges the
rows. In $GHP$, the vector entering $P$ is constant on $A$, since there
it respects the row blocks of both sides and $A$ is connected. It agrees
with the outer top vector off $A$ and at $f_{\rm upper}$. Changing to that
outer vector preserves validity for $P$. Indeed every block relating
the changed part to any other part of the diagram is incident to the
exposed upper vertex. Conversely, given a colouring of $P$, flatten
the upper vector on $A$ to its value at $f_{\rm upper}$. The result is
admissible for $P$ by the same argument, and using this flattened vector
also between $G$ and $H$ gives a colouring of $GHP$ with the original
outer vectors. Hence $GHP=P$. The lower argument gives $PGH=P$.

In $HPG$ the positions of $A$ except at $r$ are free on both outside
rows. Every previously inactive index outside $A$ remains inactive.
No index of $A$ was inactive, by connectivity and size. Thus the number
of active indices strictly decreases. Repetition proves existence.

### Rigidity

Suppose $EP=P=PE$ and $E^2=E$, with $P$ normal. The same-row
identifications of $E$ hold in $P$ by the two outer rows. A nontransversal
block of $E$ survives as an entire block of $P$. Its indicator colouring
can be composed with all zeros on $P$ in the appropriate order, so it
cannot pick up any other positions.

Take a connected component $A$ of the edges of $E$ in the incidence
description. It is connected also in $P$. Every exposed endpoint of $P$
on $A$ belongs to a transversal of $E$, since the one-row blocks persist
and cannot extend outside $A$. In any colouring $u\,E\,v$, choose
$w$ with $u\,E\,w\,E\,v$ by idempotence. The vector $w$ is constant on
$A$. At an upper endpoint in an $E$-transversal, $u$ agrees with $w$
by comparing both with $v$ at a lower position of that block. The lower
version follows by comparing with $u$. Hence all the exposed endpoints
on each side agree in every colouring of $E$, so lie in a single row
block of $E$ and therefore of $P$. Normality forces $|A|=1$. This proves
that $E$ has no distinct same-row positions in one block. Such diagrams
are partial bijections.

Now suppose $P,Q$ are normal and naturally conjugate. In the finite
monoid choose $k>0$ making both $(GH)^k$ and $(HG)^k$ idempotent, by
taking an idempotent power of the ordered pair. Replacing $H$ by
$H(GH)^{k-1}$ preserves both stabilizations and $HPG=Q$. Thus $GH,HG$
may be taken idempotent. The preceding argument makes them partial
bijections. The top row of $GH$ and bottom row of $HG$ force $G$ to
be a partial bijection too.

Extend the strings of $G$ to a permutation $e$ of $X$. The induced
permutation on row vectors sends $u$ to $eu$ with $(eu)(e i)=u(i)$.
Then $u\,G\,(eu)$ for all $u$. An idempotent partial bijection contains
every diagonal pair of colourings, because its strings are fixed points.
For $x\,G\,y$, choose $x\,G\,w\,H\,x$ and $y\,H\,z\,G\,y$. Rectangularity
gives $z\,G\,w$, so $y\,(HGH)\,x$. Finally
$$
 (HGH)PG=Q,\qquad GQ(HGH)=P.
$$
It follows in both directions that $u\,P\,v$ if and only if
$(eu)\,Q\,(ev)$. Equality of all such colours recovers the blocks, proving
that $Q$ is the simultaneous relabeling of $P$ by $e$.

Together these arguments give a bijection between natural classes and
isomorphism types of the species, including the empty diagram.

## 4. Related counting methods

The use of the cycle index is standard [species theory](https://doi.org/10.1017/CBO9781107325913).
[Dolinka et al.](https://arxiv.org/abs/1408.2021) use coloured component
graphs and partition sums to count idempotent elements in these monoids.
[Shalile](https://arxiv.org/abs/0911.5271) uses component words for
permutation conjugacy of Brauer diagrams.
[Kudryavtseva and Mazorchuk](https://doi.org/10.5486/PMD.2007.3354)
study the equivalence generated by interchanging factors of a product.
The graph restriction here comes from Definition 5.3, and the reduction
in §3 is what permits counting simultaneous permutation orbits of a
restricted family for the four-equation relation.

For the full partition count, [asymptotics](GROWTH.md) and
[rank fluctuations](DISTRIBUTION.md) use the square representation.
For the two paired families see [reduction and fibres](BRAUER.md)
and [the port series](PORTS.md).
