# Five capacity-one colors and the independence bound through $q=4$

Continue the [small-threshold argument](ODD.md#the-two-small-values-with-all-capacities-one) with $k=6$. Take $q$ disjoint six-cycles or $2q$ disjoint triangles and one additional isolated vertex. Add any five pairwise edge-disjoint matchings from the complement. If the resulting graph has independence number at most $q$, a minimal obstruction has
$t\ge4$, hence at least 25 vertices. In particular both
$4C_6\sqcup K_1$ and $8C_3\sqcup K_1$, united with any five
edge-disjoint matchings in the complement, have independence number at
least five. In the notation of the proof this gives $M=24$ when
$k=6,h=5,q=4$. The [continuation](SIX_MORE.md) treats $q=5,6$.

## Reduction

Use the minimal induced obstruction $G$ from the small-threshold
argument, so $|G|=6t+1$, $\alpha(G)=t$, every proper induced
subgraph on $s$ vertices has independence number at least
$\lceil s/6\rceil$, and all degrees are six or seven. Call these
vertices low and high, respectively, and write $h_v=0,1$ accordingly.
The isolated vertex of the deletion graph is absent, so $t\le q-1$.
The cases $t=1,2$ were already excluded in the proof.

At least nine vertices are low. Indeed the induced deletion graph has
no isolates and has at least two path components, since its whole cycles
have common order $c=3$ or $6$ and a single path of order between
two and $c-1$ cannot give residue one modulo $c$. Its degree deficit
from two is thus at least four. Each of the five matchings also leaves
at least one vertex uncovered on this odd order. The deficits add, and
each vertex has deficit at most one from total degree seven.

For nonadjacent $u,v$ we have
$$
 |N(u)\cap N(v)|\le 1+h_u+h_v. \tag{1}
$$
Otherwise their closed neighborhoods together have order at most 12,
leaving at least $6(t-2)+1$ vertices, from which minimality gives an
independent set of size $t-1$. In particular, a vertex outside a
six-clique sees at most three of its vertices, and at most two if low.
Indeed it misses some vertex of the clique because there is no
seven-clique, so (1) applies. If it sees three, all three missed
vertices are high. Distinct six-cliques are disjoint. An intersection
of order at least four violates the outside-neighbor bound, while an
intersection of order one through three gives degree at least eight at
a common vertex.

## A low vertex on 19 vertices

Suppose $t=3$. For any low $x$, put $U=N[x]$, $H=G-U$.
The complement of $H$ is triangle-free on 12 vertices because
$\alpha(H)\le2$. If bipartite, it gives two disjoint six-cliques in
$H$, since neither side can have seven vertices.

Otherwise $e(H)\ge35$. To check this, take a shortest odd cycle of
length $l\ge5$ in the complement. It is induced and each outside vertex
sees at most two of its vertices, by the odd-gap argument in the proof.
Mantel's bound on the remaining vertices gives at most
$$
 l+2(12-l)+\lfloor(12-l)^2/4\rfloor\le31
$$
complement edges. Let $a$ be the number of missing edges in $U$
and $b$ the number of high vertices in $U$. The cut out of $U$
has size $2a+b$, and at least $9-(7-b)=2+b$ vertices of $H$ are low.
Thus
$$
 70\le 2e(H)\le84-(2+b)-(2a+b),\qquad a+b\le6. \tag{2}
$$

We claim in this nonbipartite case that $x$ belongs to a six-clique.
Let $D$ be the missing-edge graph on the six neighbors of $x$,
with degrees $m_v$. Each edge $uv$ of $D$ has at least
$7-m_u-m_v$ common neighbors in $G[U]$, so by (1)
$$
 (m_u+h_u)+(m_v+h_v)\ge6.
$$
Two disjoint edges would give a sum of at least 12 over their four
ends, whereas the sum over all six vertices is $2a+b\le12$.
Equality forces $a=6,b=0$ and every missing edge to lie on those
four ends. They then induce a complete graph in $D$, giving a
nonadjacent pair of low vertices with three common neighbors in $G$,
impossible. A graph with pairwise intersecting edges is either covered
by a single vertex or is a triangle with isolates. The triangle would
give four common neighbors to a nonadjacent pair, also impossible.
Removing a vertex covering all missing edges leaves a six-clique in
$U$ containing $x$, proving the claim.

## The six-cliques

There cannot be three six-cliques. The remaining vertex sees at most
three vertices of each, leaving at least three choices per clique
nonadjacent to it, and at least four in one clique by the degree bound.
Choose one available vertex from a clique other than that last one.
It excludes at most two choices across the remaining two cliques
combined, since every clique vertex has at most two external neighbors.
The two remaining lists are nonempty and together have size at least
five. One has size at least three, so a nonadjacent pair can be chosen
by picking from the other first. This gives an independent four-set.

There must be at least two six-cliques. Otherwise each low vertex would
be in a six-clique by the preceding section, impossible for nine low
vertices. Write the two cliques as $A,B$, and the seven remaining
vertices as $R$. Every low vertex in $R$ is adjacent to all the
others in $R$ and has no external neighbors. Indeed its corresponding
$H$ must consist of the two six-cliques as a vertex partition, since
the other case puts it in a six-clique.

Each of $A,B$ is either entirely high or has at most one high vertex.
To see this take a low $x\in A$, with sole external neighbor $y$.
The corresponding $H$ cannot contain two six-cliques, so (2) holds.
Writing $d_A(y)=|N(y)\cap A|$ and $b_A$ for the number of high
vertices of $A$, we get
$$
 6-d_A(y)+b_A+h_y\le6.
$$
If $y\in B$ then $d_A(y)\le1+h_y$. If $y\in R$ then it is high
and sees at most three vertices of $A$. Seeing three would force
the other three high in $A$ by (1), contradicting $b_A\le3-1$.
Thus again $b_A\le1$. The same holds for $B$.

## Finishing the 19-vertex case

Take any nonadjacent pair $u,v$ in $R$, which exists since there
is no seven-clique. Both are high. Let $A',B'$ consist of the vertices
in the respective cliques missed by both. If both lists are nonempty
they must be completely joined to one another, since otherwise there
is an independent four-set. Consequently both lists have size at most
two.

If neither clique is entirely high, no outside vertex can see three in
either clique. Thus each list has size at least two, forcing two on
each side and a complete join. Its vertices each have two external
neighbors and are high, contradicting the one-high bound.

We may therefore assume $B$ entirely high. There are at most ten high
vertices in total, so $A$ has at most one and $R$ has at most four.
Every high vertex of $R$ misses at most three other vertices there,
since all low vertices there are universal in $R$. It therefore has
at most four neighbors outside $R$. Now $|A'|\ge2$, and a nonempty
$B'$ would require at least eight incidences from $u,v$ to the two
cliques, with equality only if both lists have size two. Equality would
again force two high vertices in $A$. Thus $B'$ is empty for every
such pair.

It follows that on every edge of the missing-edge graph of $R$, the
two endpoints see complementary triples in $B$. Every nontrivial
component of that graph is bipartite by alternation of the triples, and
has minimum degree at least two since each endpoint spends at least
three of its seven incident edges outside $R$. With at most four high
vertices available, the only possibility is a four-cycle and three
isolates. Its four vertices have exactly three external neighbors each,
all in $B$, using up all twelve external incidences of $B$. The
three remaining vertices of $R$ are low and have no external neighbors.
This leaves no edges from $A$ to its exterior, contradicting minimum
degree six. This rules out $t=3$.

## Further restriction at t = 4

A 25-vertex obstruction must contain a six-clique. Suppose otherwise.
For each low x use U,H,a,b as before, now with H of order 18.
In fact a+b is at least eight. The missing graph D has two disjoint
edges as above. Write W for their four ends. The sum of m+h over W is
at least 12. Moreover for each edge, among the two vertices of D
outside W, any common neighbor in G counts against (1) in addition
to x. Thus the number of D-edges from W to those two vertices plus
the number of high vertices in W is at least four. Adding these two
bounds gives 16 at most twice a+b.

The sum of deficits from seven in H is at least 2+2(a+b), hence at
least 18. Its minimum degree is at least five by (1) applied with x.
Suppose v has degree five in H. Let V be its closed neighborhood in H,
let f count missing edges there and g be the sum over V of degrees
in H minus five per vertex. The cut in H has size 2f+g. The remaining
12 vertices have independence number at most two and no six-clique,
thus at least 35 edges by the previous argument. Their deficits from
seven in H sum to at least 18-12+g. Hence
70 ≤ 84-(6+g)-(2f+g), giving f+g ≤ 4.
But f is positive. For a missing pair in V with missing degrees i,j
and degrees 5+p,5+q in H, the common neighborhood in H has size at
least 6-i-j and at most p+q. Indeed otherwise their closed neighborhoods
in H cover at most 11 vertices, leaving seven from which to select two
nonadjacent vertices. Thus 6 ≤ i+j+p+q ≤ f+1+g, impossible.

Consequently all vertices in H have degree six there and a+b=8 for
every low x. Every vertex outside U touching U is high with exactly
one neighbor in U. A low neighbor z of x cannot have missing degree
m at least two in D. Its m external neighbors are high and miss all
6-m other vertices of U adjacent to z. Thus the corresponding a+b at
z is at least m(6-m)+m, greater than eight for 2 ≤ m ≤ 5.

Equality in the two bounds on W forces exactly four internal D-edges
on W (the sum of m+h is 12 and the external contribution is four).
Neither disjoint edge can have a common D-neighbor, since this would
make the bound on the sum strictly larger than 12 by inclusion-exclusion.
Thus the two additional edges form a matching between the two pairs.
All four vertices have missing degree at least two, hence are high.
This exhausts a+b=8. So U consists of a low triangle joined to two
disjoint high edges.

The low vertices therefore split into triangles with identical closed
neighborhoods within each triangle. Their four-element high neighbor
sets are disjoint. Indeed for each low $x$, every vertex outside $N[x]$
has degree six in $G-N[x]$. A low vertex there has no neighbor in $N[x]$.
A different low triangle lies entirely outside $N[x]$, so all of its high
neighbors lie outside $N[x]$ as well. There are exactly three triangles
by the nine-low bound and order 25. Take one of the four vertices outside all three closed
neighborhoods. It sees at most one of the four high neighbors of the
first triangle, so one can choose a nonneighbor from each of those
two high edges. Together with the chosen outside vertex and one low
vertex from each other triangle this gives five independent vertices,
a contradiction.
