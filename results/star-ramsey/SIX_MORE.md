# Five two-leaf stars at auxiliary thresholds six and seven

Take $q$ disjoint six-cycles and an isolated vertex, or $2q$ disjoint triangles and an isolated vertex. Add any five pairwise edge-disjoint matchings from the complement. **If $q\le6$, the union has an independent set of order $q+1$.** More generally, any vertex-minimal induced obstruction in such a union has order at least 37.

For the [mixed Ramsey problem](ODD.md), take $k=6$, $h=S=5$, $q=b-1$. Such an independent set would have every pair in an auxiliary color. Thus either cycle construction retains forcing after deleting $6q$ edges. The upper bound on deletions in the general proof gives equality for $q=5,6$. At $b=6$ the order is 31 and the restricted size is $465-30=435$. At $b=7$ the order is 37 and the restricted size is $666-36=630$. This works for **every** auxiliary family at those thresholds.

We continue the [small cases](SIX.md). The proof here is written and uses no exhaustive graph search. We use the independent transversal obstruction of [Hou and Wang, Lemma 5](https://arxiv.org/pdf/2611.27126v1#page=3). All graphs are simple. For a vertex set, its order and edge count refer to the induced subgraph. A tight set has order $6j$ and independence number $j$. The deficit $D(H)$ below is local to this proof.

The isolated vertex of the deletion graph has degree at most five in the union. It cannot be in the minimal obstruction, so its independence number $t$ is at most $q-1$. Part 1 rules out $t\le4$. The remaining parts work at $t=5$ and split according to the number of six-cliques. The argument gives no conclusion for all $q\ge7$.

1. [Orders through 25 and the transversal lemma](#part-1)
2. [Existence of a six-clique at order 31](#part-2)
3. [At most one low vertex in each six-clique](#part-3)
4. [Excluding three or more six-cliques](#part-4)
5. [Tight sets of orders 12 and 18](#part-5)
6. [Excluding exactly one six-clique](#part-6)
7. [Excluding exactly two six-cliques](#part-7)

## Part 1

**Orders through 25 and the transversal lemma**

Let G be the vertex-minimal induced obstruction of the union described above, of order
6t+1 and independence number t. Write D(H) = 7|H| − 2e(H). All degrees
in G are 6 or 7, and call a degree-six vertex low. Every induced
subgraph W of order 1 modulo 6 has D(W) ≥ 7. Each
matching misses at least one vertex and the cycle graph has degree
deficit at least two in W. In G the deficit from cycle edges is at least
four, since no vertex can have cycle degree zero and a single partial
path of order between two and five cannot give residue one modulo six.
For the triangle version, use residue one modulo three instead. In
particular D(G) ≥ 9. The same bound for arbitrary W is not needed.

The general structural facts used below from [the first argument](SIX.md),
sections “Reduction” and “Further restriction at t = 4”, hold for any graph
of maximum degree seven minimal with order exceeding six times its
independence number, provided it has no K7. In particular distinct K6s
are disjoint. For nonadjacent vertices, their codegree is at most
1 + h(x) + h(y), where h is degree minus six. An outsider sees at most
three vertices of a K6. For a low x not in a K6, if a is the number of
missing edges and b the number of high vertices in N[x], then a+b ≥ 8.
This last inequality uses just the codegree bound and the two disjoint
missing edges argument from the cited section.

### Thirteen vertices

A graph J of order 13, maximum degree at most seven and independence
number at most two satisfies D(J) ≤ 3 provided it contains no K7.
Indeed its complement T has minimum degree five, is triangle-free
and is nonbipartite. A shortest odd cycle has length five, since an
outside vertex sees at most two cycle vertices by the odd-gap argument,
so its length l satisfies 5l ≤ 26. Of the eight outside vertices at
least seven see two cycle vertices, as the cycle needs 15 external
incidences. Number the cycle modulo five, and call an outside vertex
of type i if it sees i−1 and i+1. Two typed vertices can be adjacent
only for consecutive types.

If all eight have types, just one cycle vertex has degree six and the
others have degree five. Take the former as vertex zero. The counts
of types 0, ±1, ±2 are respectively 2, 2 each and 1 each, by solving
the five consecutive-neighbor-sum equations. Including the cycle vertices
themselves in their corresponding classes, T is contained in the blow-up
of the five-cycle with these class sizes increased by one. Only the
three vertices in class zero can have degree six and all others have
degree at most five. This gives D(J) ≤ 3.

If the eighth vertex w sees only vertex zero of the cycle, all cycle
degrees are five. The counts of types 0, ±1, ±2 are now 1, 1 each
and 2 each. Apart from cycle vertex zero, w can see only types 0 and
±2, and it must see at least three of the four vertices of types ±2.
One of these neighbors thus misses two possible neighbors of the
opposite type by triangle-freeness. Even counting w, it has degree at
most 5−2+1, a contradiction.

### Reduction

Suppose A is a K6 with at least two low vertices. Put R = G−A and let
b denote the number of high vertices of A. Every independent t-set in R
must dominate A. If two low vertices have distinct outside neighbors
y,z, each such set contains both, and adding yz to R destroys all of
them. Otherwise all low vertices have the same outside neighbor y.
In this case b ≥ 3. Choose a vertex of A missed by y. It is high with
two outside neighbors u,v. Every independent t-set in R contains y and
at least one of u,v. Add yu and yv to R, omitting edges already present.

In either case the new graph J has maximum degree at most seven, as
each endpoint has lost enough incident edges. Its independence number
is at most t−1, its order is 6(t−1)+1, and D(J) ≥ D(G)+2b−2j where
j is the number of edges added, at most two. J contains no K7 because
a missing pair in the original G on those seven vertices would have
at least four common neighbors there. A minimal obstruction inside J
therefore has at least 13 vertices.

### Nineteen vertices

In any minimal obstruction of order 19 with D ≥ 7, a K6 has at most
one low vertex. Otherwise the preceding reduction gives a 13-vertex J
with D(J) ≥ 5 for distinct neighbors, or ≥ 9 for the shared neighbor,
contrary to the thirteen-vertex result.

Such a 19-vertex obstruction is impossible. At least one low vertex x
lies outside all K6s since there are at most three such cliques. Then
H = G−N[x] has order 12 and independence number at most two. Its
deficit is D(H) = D(G) − 7 + 2(a+b) ≥ 16, where a,b count missing
edges and high vertices of N[x]. The shortest odd cycle estimate in
[the first argument](SIX.md), “A low vertex on 19 vertices”, gives
D(H) ≤ 14 unless H partitions into two six-cliques. Thus there are at
least two six-cliques, and every low vertex outside all six-cliques
has a closed neighborhood whose complement consists of two six-cliques.
Three six-cliques are impossible by the argument in the cited note,
“The six-cliques”. For exactly two, the remaining seven vertices
have at least five low vertices, each universal among the seven with
no neighbors elsewhere. A nonedge there must join the other two vertices,
and each has at most two neighbors in the two cliques combined.
The lists left in the two cliques have at least two vertices each
and at least eight combined. Choosing from the smaller first leaves
a choice in the other, a contradiction.

### Twenty-five vertices

For G of the union described above with t=4, no K6 can have two low vertices.
Indeed apply the reduction above. The whole J has D(J) ≥ 7 since
D(G) ≥ 9. By the preceding results the minimal obstruction in J
would have to be on a set W of 13 vertices. Always D(G[W]) ≥ 7,
because the matchings contribute at least five and the cycle graph
contributes at least two. Hence D(J[W]) ≤ 3 forces both edges to
have been added inside W and D(G[W]) = 7. In particular the shared
neighbor case holds, with y adjacent to at least two vertices of A.

Repeat the reduction for each vertex of A missed by y. The same W
must result every time. In fact R[W] has at most three edges to R−W
since J[W] has deficit at most three. Each candidate W' has every
nontrivial cut in R[W'] of size at least four. This follows since
J'[W'] is a minimal obstruction with every nontrivial cut of size at
least six ([the general reduction](ODD.md), “A lower bound for every
threshold”), and at most two edges were added. Distinct sets W,W'
of size 13 in R of size 19 intersect and would violate the cut bound.

Consequently all the vertices of A missed by y, at least three, send
both their outside edges to W. Together with the at least two edges
to y this gives at least eight edges to W, contrary to D(G[W]) = 7.

### A residual graph on eighteen vertices

Suppose x is low and outside every K6 of G on 25 vertices. Set U=N[x]
and H=G−U. Then H has order 18, independence number three, and
D(H) = D(G)−7+2(a+b) ≥ 18 by the missing-edge bound above. Assume H
has at most one K6. We show it has exactly one, say A, and
H−A has independence number two, with at most four edges to A.

Every independent set I in H has |N_H[I]| ≥ 6|I| by minimality in G
applied to the part left over. In particular the minimum degree in H
is at least five, and two nonadjacent vertices have at most the sum
of their excess degrees over five as common neighbors in H.
If v has degree five, write V=N_H[v], f for the missing edges there,
g for the sum of the excess degrees over five in V. If f>0, a missing
pair with missing degrees i,j and excess degrees p,q satisfies
6 ≤ i+j+p+q ≤ f+1+g by the common-neighbor bound. Hence
D(H−V)=D(H)−12+2(f+g) ≥ 16. But this graph on 12 vertices has
independence number at most two and cannot partition into two K6s,
so its deficit is at most 14. Therefore V must be a K6 as required.

If H has no degree-five vertex then equality forces it to be 6-regular.
There is an independent triple I outside all K6s of H. This is clear if
there is none, and if A is the sole K6, H−A has deficit 18, too much
for independence number two. For i in I the vertices whose closed
neighborhoods meet I just in i form a clique C_i, by maximal size of I.
Each has order at most five since i belongs to no K6. The total of
the sizes of the three closed neighborhoods is 21, with union of size
18, so at most three vertices are multiply covered. Thus each C_i
has order five and there are precisely three doubly covered vertices.
Take z covered by i and j. It misses at least one vertex of each
of C_i,C_j, or i or j belongs to a K6. Thus it sees at most two in
each by the common-neighbor bound in H. Choose a nonneighbor of z
from C_i and then a nonneighbor of both from C_j, possible as each
clique vertex has just two external neighbors in H. These choices,
z and the third vertex of I are independent, a contradiction.

So V=A for a degree-five vertex of H and H−A has independence number
two. As D(H−A) ≤ 14 and D(H)=12+D(H−A)−2e(A,H−A), the cut has
size at most four.

### Exactly one K6 is impossible

If A is the only K6 in G, each of the at least eight low vertices x
outside A misses A, by the residual result. At least c−4 of the c
edges leaving A end in N[x], where c is 11 or 12. Two nonadjacent
such lows x,y have at most one common neighbor and together require
at least c−8 edges from A to that common neighbor. This is impossible
for c=12. For c=11 a common neighbor must see three vertices of A and
hence see its sole low vertex, since all three missed vertices must be
high. Only one vertex can do this and it has at most four neighbors
outside A. Every low vertex outside A must be an endpoint of such
a nonedge since there are at least eight of them. This is impossible.

### Two-clique extension

For any t, let A,B be distinct six-cliques. If x,y are nonadjacent
outsiders and there is no independent transversal of A,B avoiding their
neighbors, one of the two cliques is covered by x,y. Indeed, suppose
the surviving lists A',B' are both nonempty, of orders a,b. They must
be completely joined. For each w in {x,y}, fix u in A' and choose v in B
missed by w and u, possible since they see at most three and two in B.
The three independent vertices w,u,v have closed neighborhoods whose
union has size at least 19 by minimality, while their sizes sum to at
most 24. The excess counts at least d_{A∪B}(w)+b since the two cliques
are counted already by u,v and u sees B'. By symmetry we have
d_{A∪B}(w)+max(a,b) ≤ 5. Adding for x,y gives
12−a−b+2max(a,b) ≤ 10, impossible.
A covered clique receives complementary triples from x,y, so both
vertices and every member of that clique must be high.

### Exactly two six-cliques are impossible at t=4

Let the cliques be A,B and R the remaining 13 vertices, with no K6.
There are at least seven low vertices in R.

First suppose a low y of R sees a vertex of A. Write r=d_A(y) ∈ {1,2}.
By the residual result for U=N[y], the other clique B must be disjoint
from U and W=G−(U∪B) has independence number two. It consists of
A'=A−U and X=R−U with |A'|=6−r and |X|=6+r.
There are two disjoint nonedges in X. Otherwise the nonedges all
share a vertex, since three pairwise intersecting nonedges forming a
triangle contradict independence number two. This would leave a K6.
Each nonedge covers A' by its two ends. The two disjoint ones use up
all external capacity of A'. In particular all its vertices are high,
and every other vertex of X has no neighbor in A'. Since no vertex
can cover A' alone, each of these other vertices is universal in X.
If r=2 this gives four universal vertices plus an adjacent pair among
the four endpoints, a K6. Thus r=1 for every low vertex of R touching
either clique.

It follows that the four endpoints are high, as each sees at least
two vertices of A' of order five. The remaining three vertices of X
are universal there. Since |R|=13 and at least seven of its vertices
are low, some x in X is low (there are just six vertices of R−X).
It has N[x]=X. Thus S=R−X consists of six vertices. Each nonedge
of S must cover A or B by the two-clique extension, since otherwise
adjoining x gives five independent vertices. It cannot cover A since
the external capacity of A' was used up in X. A nonedge in S exists
and thus B is entirely high and two vertices of S are high. This makes
at least five high in A, six in B and six in R, more than the sixteen
available.

We are left with all low vertices of R missing both cliques. Choose
two nonadjacent ones x,y. They have exactly one common neighbor w:
their two six-element neighborhoods lie in the other eleven vertices
of R and the codegree bound applies. Thus R is the disjoint union
of w and two six-sets S_x=R−N[x] and S_y=R−N[y].
Each six-set has a nonedge. Every such nonedge must cover A or B by
the two-clique extension, so each six-set has at least two high vertices,
and at least one clique, say A, is entirely high.

If B has a low vertex, there are at most five high vertices in R.
All nonedges of both six-sets require complementary triples in A.
Taking one nonedge from each uses all twelve edges leaving A. No
other vertex of either six-set can then be an endpoint of a nonedge.
Each chosen endpoint has four neighbors in its six-set and three
in A, leaving no capacity for B. Only one high vertex at most remains
in R, insufficient for the at least eleven edges leaving B.

If B is entirely high, exactly four high vertices are in R, two in
each six-set. They constitute the only nonedge in each, so again bear
four internal and three external neighbors. In particular w is low
and must see six of the eight remaining low vertices in the six-sets.
It sees at least two in each. Any low vertex of a six-set it misses
therefore has at least two common neighbors with w, impossible.

### Any number of six-cliques

The two-clique extension in fact holds for an arbitrary disjoint
family of six-cliques in a minimal obstruction at any t. This uses
the independent-transversal obstruction in X. Hou and X. Wang,
[Independence number, clique number, and maximum degree, Lemma 5,
pp. 3–4](https://arxiv.org/pdf/2611.27126v1#page=3), and the
redundancy count of their (4). The equality argument below uses the
six-clique sizes.

For a union C of s of the cliques let d_C(w) count neighbors there of
an outsider w. For u in C write c_C(u) for its number of neighbors in
C outside its own clique, at most two. For an independent transversal
T of these s cliques anticomplete to w we have
$$
 d_C(w)+\sum_{u\in T} c_C(u) \le 2s+1.                 \tag{1}
$$
Indeed the independent set T plus w has closed neighborhoods of total
order at most 8(s+1) and union of size at least 6(s+1)+1 by minimality.
Every vertex of C is already counted by its own representative.

For one outsider w there is always a transversal avoiding its neighbors,
and any prescribed vertex v it misses in one clique may be used.
Induct on the number of cliques. Restrict each remaining clique to
its list of nonneighbors of w and erase within-list edges. These lists
have an independent transversal by induction. Retain all edges incident with the extra vertex in each application below. If none avoids v, apply
the cited Lemma 5 with v as the extra vertex. It gives s ≥ 1 lists,
an independent transversal T of them and an independent set containing
v and at most s−1 other vertices in those lists, jointly totally
dominating the s lists in the graph with internal edges erased.
Their full cliques C are thus covered by neighbors of w, cross-edges
from T, and at most 2s more edges. By (1) this gives
6s ≤ 2s+1+2s, impossible. This proves the induction; nonempty choices
exist because w sees at most three in any clique.

Now take two nonadjacent outsiders x,y. Apply the same argument to
the lists of nonneighbors of x with y as extra vertex, assuming no
transversal avoids both. The cited lemma gives a union C of s cliques,
a transversal T and a set {y}∪Z where Z is in C, |Z| ≤ s−1 and
every member of Z misses y. Thus
$$
 6s \le d_C(x)+\sum_{u\in T}c_C(u)+d_C(y)+\sum_{z\in Z}c_C(z)
 \le (2s+1)+(2s+1)+2(s-1)=6s.
$$
Here the second bound on d_C(y) uses (1) and the one-outsider result.
Equality requires d_C(y)=2s+1. But then (1) applied to every
transversal avoiding y, with any one prescribed vertex missed by y,
shows that every such vertex has c_C=0. In particular Z contributes
zero, so equality forces s=1. That clique is covered by x,y, proving
the claim.

### Conclusion through q=5

If G on 25 vertices has exactly three six-cliques, at least six of the seven
remaining vertices are low. A nonedge among the seven exists, and it cannot cover any
six-clique, since a low endpoint sees at most two and the other at
most three. The extension just proved gives an independent five-set.
Four six-cliques cannot account for nine low vertices, since each has
at most one. The no-clique case was excluded in [the first argument](SIX.md),
“Further restriction at t = 4”. This completes the exclusion of t=4.
As the isolated vertex of the initial cycle graph cannot be in the
minimal obstruction, t≤q−1, giving the required conclusion at q=5
for both the six-cycle and triangle versions. The argument uses no
assumption on q for the exclusion of t=4 itself.

## Part 2

**Existence of a six-clique at order 31**

Use the notation of [Part 1](#part-1), and suppose to the contrary that G has
no K6. Call an induced graph H tight if |H|=6k and α(H)=k. Minimality
of G implies every independent I in H has |N_H[I]| ≥ 6|I|. Consequently
δ(H) ≥ 5, and any two nonadjacent vertices have codegree at most the
sum of their excess degrees over five. If v has degree five, removing
N_H[v] gives another tight graph with deficit D at least D(H)−2, by
the argument with f+g ≥ 5 in [Part 1](#part-1) (its neighborhood is not a K6).

A tight 12-set J has minimum internal degree six, since the nonneighbors
of each vertex are a clique of order at most five. Moreover D(J) ≤ 10:
otherwise its even deficit is 12 and it is 6-regular, so its complement
is triangle-free and 5-regular. This is impossible: a bipartition gives
a K6 and the shortest odd cycle estimate 5l ≤ 24 precludes length l ≥ 5.

Consider now tight H on 18 vertices with D(H) ≥ 16 or on 24 with D(H)
≥ 18. We treat the orders in turn. In order 18 there is no vertex of
degree five since deletion would give D ≥ 14 on 12 vertices. At most
two vertices thus have degree seven. We can choose an independent
k-set I of degree-six vertices by minimality (at least 16 remain).
After excluding order 18 below, the same argument for order 24 shows
there is no degree-five vertex, since deletion would give D ≥ 16 on
18 vertices. At most six vertices have degree seven, and the other
at least eighteen contain an independent four-set. Indeed otherwise
any eighteen of them form a tight graph with D ≥ 18, already excluded.

For each i in I, the set C_i of vertices whose closed neighborhoods
meet I precisely in i is a clique of order at most five. The union
of the k closed neighborhoods has order 6k and their sizes sum to 7k,
so equality is forced: each C_i has order five, all remaining k vertices
are covered twice, and each i sees exactly two doubly covered vertices.
Associate to each doubly covered vertex the pair of its centers i,j.
The resulting loopless multigraph on I has every degree two.

If z corresponds to ij, let X,Y be its nonneighbors in C_i,C_j.
Both have order at least two by the original codegree bound (z cannot
complete a K6). They are completely joined, or one could replace i,j
by z and a nonadjacent pair. In particular the four vertices of
C_i−{i} together use at least
4−|X|+|X||Y| ≥ 6
edges outside their clique just on z and C_j. If i has two distinct
partners these costs are disjoint. This requires all four vertices to
have degree seven in H. A simple cycle in the multigraph would require
at least twelve such vertices. Therefore it consists of doubled pairs,
impossible when k=3. This proves the exclusion for order 18.

When k=4, the two paired groups, each consisting of two C_i and the
two vertices doubly covered by those centers, partition H into two
tight 12-sets. Indeed an independent triple in one group could replace
its two centers in I.

Finally for each low x of G, H_x=G−N[x] is tight on 24 vertices with
D(H_x) ≥ 18 by the missing-edge inequality in [Part 1](#part-1). Thus every
H_x has minimum degree six and partitions into two tight 12-sets.
There is another low y in H_x since at least nine lows exist. Let J be
its tight 12-set. All six neighbors of y lie in J by the internal degree
bound. Hence J−N[y] has five vertices, each with at most one neighbor
outside J in the whole graph. Each has degree at most five in H_y,
a contradiction.

## Part 3

**At most one low vertex in each six-clique**

This note uses the definitions, estimates and transversal lemma in
[Part 1](#part-1). Two preliminary improvements apply beyond the cycle problem.

First, in any minimal obstruction of maximum degree seven, a proper
nonempty set W of odd order has D(G[W]) ≥ 7. Indeed its cut has at
least six edges by the two-shore deletion argument cited in [Part 1](#part-1),
and the deficit is odd. In particular the 25-vertex proof in [Part 1](#part-1)
only needs D(G) ≥ 9, with no condition on a cycle decomposition.
For the no-clique case of that proof one may also use the exclusion
of a tight K6-free 18-set with D ≥ 16 in [Part 2](#part-2).

Second, no minimal obstruction of order 19 has D(G) ≥ 5.
To see this, every K6 has at most one low vertex by the reduction in
[Part 1](#part-1). Indeed if b≥1 then the resulting 13-vertex graph has
deficit at least five (for the shared-neighbor case b≥3), and if
b=0 then G has at least six lows, hence D(G)≥7 and the same conclusion.
If there are three K6s use the transversal lemma with the last vertex.
For two, write R for the remaining seven vertices. Each nonedge in R
must cover one of the two cliques by complementary triples. Thus at
least one clique is entirely high, R has at most three high vertices,
and if both cliques are high it has at most two. Each endpoint of a
nonedge in R has at least three neighbors outside R and therefore
misses at least two others in R. This requires at least three high
vertices, so only one clique can be entirely high. All nonedges now
use complementary triples in that clique, making the missing-edge
graph bipartite by alternation. Three vertices cannot support a
nonempty bipartite graph of minimum positive degree two.

For a low x outside all six-cliques the graph H=G−N[x] has order 12,
independence number two and D(H)≥14. If there is no K6 in H this
contradicts the 12-set bound in [Part 2](#part-2). It remains to consider
one K6 A in G, with R=G−A of order 13. Every low x in R misses A,
and S_x=R−N[x] has six vertices. Every nonedge of S_x must cover A
by complementary triples. In particular A is entirely high, and
R contains at least five low vertices.

In fact S_x has exactly one nonedge. If p vertices are incident with
some nonedge, each sends three edges to A. Writing f for the number
of nonedges, the graph of these nonedges is bipartite by alternation
and f≤p²/4. Thus 14≤D(H)≤24−6p+2f forces p=2 for 2≤p≤6. Its two
endpoints have all their degrees accounted for within S_x and A.

If x,y are two nonadjacent low vertices of R, then R is partitioned
into S_x, S_y and their unique common neighbor w as in [Part 1](#part-1).
Take one nonedge endpoint from each six-set so their triples on A
intersect, possible by complementarity. These vertices see neither
each other nor w. The two pairs of endpoints use all twelve edges
leaving A, so w has no neighbor in A either. An uncovered vertex
of A therefore completes an independent four-set.
Otherwise the low vertices of R form a clique of order five, say L.
For each x in L, six edges from A go to S_x and the other six must
reach its two neighbors outside L, three each. Every outside neighbor
of L thus receives three edges from A. But it sees at most two in L
by the codegree bound, so the ten edges leaving L have at least five
outside ends, requiring at least fifteen edges from A. This is impossible.

Now suppose G has 31 vertices and D(G)≥9, and A is a K6 with at least
two low vertices. Perform the reduction in [Part 1](#part-1) to obtain J on
R=G−A. Any proper minimal obstruction inside J has order 13 or 19.
By the preceding improvements it has deficit at most three. Thus both
new edges were added inside it and its original deficit was seven.
If the low vertices in A share an outside neighbor y, then J itself
has deficit at least 11, so cannot be minimal by the order-25 result.
For each vertex of A missed by y repeat the reduction. All resulting
proper obstructions contain y and must coincide, since a cut of size
at most three in R cannot split one whose internal cuts have size
at least four, as in [Part 1](#part-1). This applies also to nested sets by
considering the cut of the smaller one. The common set receives at
least eight edges from A against deficit seven, a contradiction.

In the distinct-neighbor case, just one edge was added. Consequently
J must itself be minimal. Its deficit is at least 9+2b−2, so b=0.
Every vertex of A is low and every outside neighbor of A sees at most
two of its vertices by the codegree bound. There are therefore at least
three distinct outside neighbors. For any one of them v we can perform
the reduction with two others, leaving v untouched. Then v has degree
at least six in G−A by minimality of the resulting J. Thus it sees
only one vertex of A. The six outside neighbors are all distinct.
Yet G−A has an independent five-set by minimality, which would have
to contain all six. This proves the claim.

## Part 4

**Excluding three or more six-cliques**

### Transversal extension with three outsiders

Here G is any minimal obstruction of maximum degree seven. In addition
to the lemma in [Part 1](#part-1), an independent triple of outsiders with
at least one low vertex has an independent transversal of the six-cliques
avoiding all three unless a single clique is covered by the triple.
If at least two are low such a transversal always exists.

Indeed assume no clique is covered. Every pair has a transversal by
[Part 1](#part-1). Let x be low, and y,z the other two. In the notation of
the proof there, apply the same domination lemma with lists avoiding
x,y and with z as the extra vertex. For the resulting s cliques C,
the union of the closed neighborhoods of x,y and the transversal T
has size at least 6(s+2)+1. Their individual sizes sum to at most
8(s+2)−1. Therefore
$$
 6s\le d_C(x)+d_C(y)+\sum_{u\in T}c_C(u)+d_C(z)+\sum_{v\in Z}c_C(v)
 \le 2s+2+d_C(z)+\sum_{v\in Z}c_C(v).
$$
Every member of Z misses z, so has c_C at most 2s+1−d_C(z) by the
prescribed-vertex extension of [Part 1](#part-1). Also |Z|≤s−1 and c_C≤2.
For s≥2 this is impossible: if d_C(z)≤2s−1 the right hand side is
at most 6s−1, if d_C(z)=2s it is at most 5s+1, and for d_C(z)=2s+1
it is at most 4s+3. Hence s=1 and the single clique is covered.

To see the stronger statement for two lows, a low-low pair has at
most three total incidences in a clique and a low-high pair at most
four. Indeed each pair misses a vertex of the clique, and the
redundancy bound on the pair plus that vertex gives these numbers.
If the high vertex sees three, each low sees at most one. If it
sees at most two, add the low-low bound. Thus six cannot be covered.

### Application to t=5

By [Part 3](#part-3) every six-clique has at most one low vertex.
Five cliques are impossible by counting lows. With four cliques there
are at least five lows among the remaining seven vertices. Each nonedge
among those seven must join two high vertices seeing complementary
triples in some clique. Each endpoint thus has at least two nonneighbors
in the seven, impossible.

Suppose there are exactly three cliques, with union C and 13 other
vertices R. At least six lows lie in R. There are two nonadjacent lows
x,y there, or R contains a K6. Every other member of R sees x or y by
the stronger triple extension. Consequently
d_C(x)+d_C(y) ≤ 1. Write S_x=R−N[x] and likewise for y.

First take any such pair both missing C. As in [Part 1](#part-1), R consists
of S_x, S_y of size six and a common neighbor w. Each nonedge in
either six-set must have ends seeing complementary triples of one
clique, by the triple extension. Both six-sets have nonedges.
If in each six-set exactly two vertices are incident with nonedges,
those two have four internal neighbors and three in their corresponding
clique, leaving no other neighbors. Take a transversal avoiding w, then
one endpoint of each pair missing the transversal, an independent six-set.

Otherwise some six-set has at least three vertices incident with nonedges.
They and the at least two endpoints in the other six-set require at
least fifteen incidences, so at least two cliques are entirely high.
There are at least eight lows in R. Hence the endpoint counts are three
and two exactly, with every other vertex, including w, low. The missing
graph on the three endpoints is a path or a triangle. A triangle would
use all three cliques if the three pairs required different cliques,
and using two would force one vertex to see six clique neighbors
despite its three low neighbors inside the six-set. Using just one
is impossible by alternation. Thus it is a path. Each leaf and both
endpoints of the other nonedge already use all seven neighbors.
Among the seven low vertices of the two six-sets, w misses at least one, say u, since w has degree six. In the six-set opposite u, take a leaf of the path or an endpoint of the unique nonedge, as appropriate. Its four neighbors in its own six-set and three in a clique exhaust its degree. It therefore sees neither u nor w. This gives an independent triple of outsiders containing two lows. Extending it to the three cliques gives an independent six-set, a contradiction.

It remains that x sees one clique vertex and y none. Then R is
partitioned by S_x=N_R[y] of order seven and S_y=N_R[x] of order six.
Every nonedge of S_y has two high endpoints seeing complementary
triples in a clique A. Hence R has at least seven lows. Every nonedge
of S_x has two high endpoints by the stronger triple extension. It
takes at least two disjoint nonedges to avoid a K6 in S_x unless the
only nonedges form a triangle. Such a triangle is impossible: for each
edge the endpoints must jointly cover a clique except possibly for
the one vertex seen by x. Each endpoint needs at least two neighbors
there. A triangle vertex sees four others in S_x, so cannot send two
edges to each of two cliques. Thus all three nonedges would cover
the same list of at least five vertices, each of which would have to
see at least two triangle vertices. This requires ten incidences against
the available nine.

Therefore S_x has at least four high vertices and S_y at least two.
Equality holds throughout. Each of the four lows of S_y sees all
others in S_y and misses y. Each must see exactly one clique vertex
since the case of a low pair missing C was excluded. Thus each has
S_x as its set of nonneighbors in R. The two disjoint nonedges of
S_x cannot both cover a full clique: A has already spent six edges
on S_y, and only A is entirely high by equality in the low count.
Fix one such nonedge covering no full clique. With each of the four
lows of S_y it must cover some clique. Its ends have at least three
neighbors apiece within S_x (the three lows), leaving at most eight
total edges to C. So there is only one possible clique in which
they see five vertices, and all four lows must see the same sixth
vertex. That vertex has at most two external neighbors, impossible.

## Part 5

**Tight sets of orders 12 and 18**

Use [Part 1](#part-1), [Part 3](#part-3) and [Part 2](#part-2). In fact the argument
holds for any minimal obstruction G of order 31 with D(G)≥9.

Suppose J is such a 12-set, and R=G−J has order 19. Its cut has
size s≤D(J)≤10. Each vertex in J sees at most one outside neighbor
since J has minimum degree six. Give each v of R weight d_J(v).
These weights are at most three. Indeed J plus v has an independent
triple by minimality. It consists of v and two vertices in J. The
union of their closed neighborhoods has size at least 19 but at most
12+2+8−d_J(v), proving the claim.

Any independent four-set of R has total weight at least seven. Otherwise
at least six vertices of J remain available, two nonadjacent, giving an
independent six-set. In particular s≥7. Add a matching on the positive
weight vertices of R to ensure every independent set remaining has weight
at most six, thus making a new obstruction of order 19. To do this, pair
vertices in order of decreasing weight, leaving the last one unpaired if
necessary. The sum of the larger weights of the pairs and any leftover
is at most (s+3)/2 by the alternating sum bound, hence at most six.
Only s−6≤4 pairs at most are needed: each matched pair reduces the
possible weight by at least one, so stop when the total reduction reaches
s−6. Existing edges in the proposed matching need no addition.

The new graph has maximum degree seven. It has no K7 by the codegree
bound in G, since the additions form a matching. Its deficit is at least
D(G)−D(J)+2s−2(s−6)≥11. The 19-vertex result forces a minimal obstruction
on 13 vertices W, which has deficit at most three. Consequently W has
at most three edges to R−W in R. This W is the only possible one for
any such added matching. Indeed in each candidate W' the minimum degree
after addition is at least six and at most three vertices have degree six.
Every cut of W' with smaller shore of size k≤6 has size at least
k(8−k)−min(k,3)−min(k,4) ≥ 5 before addition, by summing the degrees
and discounting the matching. Two different candidates would intersect
and split one another.

At least three of the six vertices of R−W have positive weight: all six
need an outside neighbor, and only three edges at most lead to W. We
may now choose the matching to have at most one pair inside W. If there
are at most six positive vertices this is automatic. If there are eight
or more, pair eight including at least three outside W, with at most
one pair inside W. With seven, three pairs suffice for s≤9. For s=10
at least two weights are at least two. Pair two such vertices, then
make two further pairs among the remaining five with at most one pair
in W overall. This is possible since if the first pair was within W,
at least three of the five are outside W, and otherwise at least one
is outside W. These choices reduce the maximum weight to at most six.

The same W is forced, yet D(G[W])≥7 by the cut bound and at most one
added internal edge can reduce this by two. This is impossible.

### There is no tight K6-free set of order 18 either

Suppose H is such a set. Every vertex has internal degree at least six,
as deleting a degree-five vertex with its neighbors would leave a
forbidden tight 12-set without a K6. Moreover D(H)≤10. Otherwise at
least twelve vertices have internal degree six. They contain an
independent triple since an induced 12-set of independence number two
is forbidden. Applying the doubled-pair argument in [Part 2](#part-2) to that
triple is impossible with three centers and at most six degree-seven
vertices.

Now R=G−H has order 13. As before give its vertices weights d_H(v).
Every weight is at most four, since H plus v contains an independent
four-set whose closed neighborhoods cover at least 25 and at most
18+3+8−d_H(v) vertices. The weight sum s≤D(H)≤10. Every independent
triple of R must have weight at least seven, since otherwise at least
twelve vertices of H remain, containing an independent triple by the
12-set exclusion. In particular s≥7.

List the weights in decreasing order a,b,c,d,e,... . If a≤2 we are
already done. Otherwise join the first vertex to the next two of
positive weight, and if b+c+d≥7 join the second and third vertices.
The last condition forces a=b=3, b+c+d=7 and all subsequent weights
zero, so c≥2. No vertex uses more new edges than its weight. Triples
containing the first vertex now have weight at most six: when b,c>0
use a+d+e≤6, since 3d+e≤10−a and e≤d, so d+e≤(10−a)/2, with the
only possible excess at a=4 requiring d+e≥3, 3d+e≥7, impossible.
If c=0 the assertion is immediate. Triples not containing the first
vertex have weight at most six as well by the additional edge when
necessary.

Thus the augmentation gives a 13-vertex graph of maximum degree
seven with independence number at most two, without a K7 since only
edges inside one triple were added and a missing pair would have four
original common neighbors. Its deficit is at least
9−10+2s−6≥7, contradicting [Part 1](#part-1).

## Part 6

**Excluding exactly one six-clique**

The lemmas in [Part 5](#part-5) are used throughout.

### Seventeen vertices

If an induced K6-free graph F on 17 vertices has independence number
at most three, then D(F)≤19. Its minimum degree is at least five,
since otherwise deleting a closed neighborhood leaves at least twelve
vertices of independence number at most two. Two nonadjacent vertices
must have closed neighborhoods covering at least twelve vertices of F
(the rest form a clique of order at most five). Thus their codegree is
at most the sum of their excess degrees over five.

Suppose D(F)≥21. Some vertex has degree five. For every such vertex v,
with V=N_F[v], use f and g as in [Part 1](#part-1). Since V is not a clique,
f+g≥5. The remaining eleven vertices have independence number at most
two and no K6. Their deficit is at most 19 by the shortest odd cycle
estimate in the complement (at most 5+12+9=26 complement edges).
Hence 19≥D(F)−12+2(f+g) forces D(F)=21 and f+g=5.

All missing pairs in V must have missing degrees i,j and excess degrees
p,q satisfying i+j+p+q=6=f+1+g. Thus every missing pair meets all
others and contains all positive excess. The missing graph cannot be a
triangle since that would force g=0, f=3. There cannot be just one missing edge because its endpoints would
have four common neighbors in the original G. Thus the missing edges
form a star with at least two edges, and the excess is concentrated
at its center. Since the center has excess at most two, f≥3, and
since v is universal in V, f≤4. The other five vertices form a K5 of
degree-five vertices. The center has one or two neighbors in this K5,
and degree six or seven respectively.

The degree-five vertices therefore split into disjoint five-groups,
their connected components, by applying the description at each vertex.

The number of degree-five vertices exceeds the number of degree-seven
vertices by four, so there are either one or two five-groups. For one
group, only one vertex has degree seven. In the twelve other vertices
there is an independent triple by [Part 5](#part-5). It sees at most 2+1+1
group vertices by the description at each group member, and thus extends.
For two groups there is a nonadjacent pair among the other seven.
It sees at most four in each group, which are anticomplete to one
another. Again the pair extends to four, a contradiction.

### Application

Let A be the sole K6 in G and x a low vertex outside it. Then H=G−N[x]
is tight of order 24 with D(H)≥18. It contains A since otherwise the
argument in [Part 2](#part-2) for tight 24-sets would give forbidden tight
12-sets. In particular all low vertices outside A miss A. Also every
outsider z sees at most two vertices of A. For a missed vertex a of A,
the union N[z]∪N[a] has size at least 14: otherwise its complement is
a K6-free tight 18-set. Thus the pair has at most two common neighbors.

We claim H has minimum degree six. If v has degree five, its closed
neighborhood V cannot be A since H−A would then be tight of order 18
and K6-free. As before H−V is tight of order 18 with deficit at least
16, and must contain A. Denote its other twelve vertices by B.
They contain an independent triple by [Part 5](#part-5). Each such triple
covers A, so its three members each have two neighbors there. Call
all vertices of B with two neighbors in A marked. Their number m is
at most six. Fix one independent triple. Each of its members has at
least six nonneighbors among the other eleven in B (internal degree
at most five). Count these nonneighbors with multiplicity. The three
members themselves contribute six, unmarked vertices at most one each
since any independent triple is marked, and the other marked vertices
at most two each by the absence of an independent four-set. Thus
18≤6+(12−m)+2(m−3), forcing m=6 and equality. In particular A uses
all its twelve external edges here and each of the three selected
vertices has internal degree five in B. Each other marked vertex is
nonadjacent to two of the selected triple, so belongs to such a triple
and likewise has degree five in B. Hence all twelve vertices of A and
the marked set have degree seven in H−V. The six others have degree
at least five, so D(H−V)≤12, impossible.

Now H has at most six degree-seven vertices. If A consists entirely
of these, all vertices of H−A have degree six in H. They contain
an independent four-set by [Part 5](#part-5). The doubled-pair argument in
[Part 2](#part-2) applies: each private clique has size at most five and a
doubly covered vertex cannot complete it to a K6 since its center
is outside A. We obtain two disjoint tight 12-sets, one necessarily
K6-free, impossible.

Choose any a of A of degree six in H. Its sole neighbor z outside A
in H gives a K6-free graph F=H−(A∪{z}) on 17 vertices of independence
number at most three. With b the number of degree-seven vertices of H
in A∪{z}, its deficit is
D(F)=D(H)−7+2(6−d_A(z)+b)≥19.
The seventeen-vertex bound forces equality. Thus all of A and z have
degree six in H and z sees two members of A. The same holds for every
neighbor of A in H, by using its adjacent clique vertex as a. There
are three such neighbors, each seeing a disjoint pair.

Among the at least twelve vertices of H−A of degree six in H, choose
an independent triple including z and avoiding one of the other two
neighbors of A, say w. Indeed z sees just four vertices of H−A, so
even after excluding w at least six candidates remain, containing a
nonadjacent pair. Add one vertex of A adjacent to w to give a four-set
I of degree-six vertices. As in [Part 2](#part-2) the private cliques for I
must total at least twenty vertices. Each center outside A accounts
for at most five. The center in A accounts for at most four: at least
two members of A see z, and if the private clique includes w then
it contains at most two members of A. This contradiction finishes.

## Part 7

**Excluding exactly two six-cliques**

Suppose the only six-cliques are A and B, and write R for the other
19 vertices. At least seven vertices of R are low, by [Part 3](#part-3).

### No tight 12-set can contain just one K6

Suppose J consists of a K6 A and six other vertices X, not a clique,
and α(J)=2. Each nonedge in X sees complementary triples on A. The
graph of nonedges on its nonisolated vertices is bipartite by alternation,
and has at most four vertices, since each uses three of the twelve
edges leaving A. If it has two vertices, both have degree seven in J
and one may adjoin both to an independent four-set in G−J, impossible.

If it has three vertices, it is a two-edge path. The two leaves have
degree seven within J, and the center sees three members of A, the
other three being saturated by the two leaves. Every independent
four-set in G−J must dominate the center and all three members of A
seen by the center, or else a leaf and an unblocked vertex can be added.
Each of these four vertices has at most one external neighbor. It must
have one by existence of a four-set. The three isolated vertices of
the missing graph must also be dominated, since the three saturated
members of A cannot be blocked and have no neighbors among those
isolates.

If it has four vertices, their contacts exhaust all edges leaving A.
So every independent four-set in G−J must dominate all of X. Each
of the four endpoints has at most one external neighbor, as it has
at least two neighbors in X (the two isolates), and in fact at least
three: each of the complementary triples can occur at most twice,
so it misses at most two in X. Again each has exactly one external
neighbor.

In both cases four vertices have sole external neighbors forced into
every independent four-set in G−J. If two are distinct, join them.
Otherwise one vertex w sees all four, and as J plus w contains an
independent triple, w must miss some other vertex required to be
dominated (in the path case the remaining possible vertices belong to
a clique consisting of the two leaves and the three saturated members
of A). This other required vertex has at most two external neighbors.
Join w to both of them, or to the sole one if there is just one.

In either case the augmented graph on 19 vertices now has independence
number at most three and maximum degree seven, and no K7 by codegrees.
Writing p for the number of nonisolated vertices and f for the number
of nonedges of X, we have D(J)≤24−6p+2f≤10 for p=3,4.
The cut of J has at least six edges, so the augmented deficit is at
least 9−10+12−4=7. By [Part 3](#part-3) a proper minimal obstruction on
13 vertices would be needed, of deficit at most three. Its original
deficit was at least seven and thus it uses both added edges. But w
had at least four neighbors in J, and even after adding two edges its
degree on the remaining vertices is at most five. This is impossible.

### Tight 18-sets

A tight 18-set K containing just one K6 A cannot have D(K)≥16. Indeed
any degree-five vertex would leave a forbidden tight 12-set after
closed-neighborhood deletion, so K has minimum degree six and at most
two vertices of degree seven. At least four members of A have just
one neighbor each in X=K−A. Their neighbors in X include at least
two distinct vertices. An independent triple exists in X by [Part 5](#part-5),
and every such triple must contain both of these forced vertices.
For each vertex u in X, deleting a forced vertex other than u leaves
an 11-set of independence number two without a K6, so u has at least
five neighbors in X. Thus u sees at most two in A, and only if it has
degree seven in K. A triple covering A would require three such vertices,
impossible.

### All low vertices in R miss both six-cliques

For any low x in R, H=G−N[x] is tight of order 24 with D(H)≥18.
It cannot be K6-free by [Part 2](#part-2) and [Part 5](#part-5). Suppose it contains
just A. As in [Part 6](#part-6) it has minimum degree six: a degree-five
vertex with noncomplete closed neighborhood leaves a tight 18-set of
deficit at least 16 with at most one K6, and a complete one leaves a
K6-free tight 18-set. If all of A have degree seven in H, the doubled
pair argument in [Part 6](#part-6) applies unchanged.

For any degree-six a of A in H, its unique external neighbor z in H
gives F=H−(A∪{z}) of order 17 with independence number at most three
and no K6. The seventeen-vertex lemma gives
18−7+2(6−d_A(z)+b) ≤ D(F) ≤ 19,
where b counts degree-seven vertices of H in A∪{z}. Thus d_A(z)≥2+b.
If d_A(z)=3 then b≤1 and z must have degree seven in H (otherwise
it misses a degree-six member of A, contradicting the tight codegree
bound). In all cases all of A have degree six in H. Thus there are
at least two different possible z. Every such z has d_A(z)≤2 since
deleting another in its place leaves a 17-set of minimum degree five.
The final independent four-set contradiction of [Part 6](#part-6) now
applies unchanged. Hence H contains both A and B as claimed.

### The low vertices in R

Write L for those lows. For any nonadjacent x,y in L, the set
S=R−N[x]−N[y] has size five or six. Every nonedge in S must have
endpoints seeing complementary triples in A or in B, by [Part 1](#part-1)
applied after taking x,y. No vertex can see triples in both, since
the one-outsider estimate there gives d_{A∪B}≤5.

If |S|=6, there must be nonedges of both kinds. Otherwise adding the
one covering clique to S gives a forbidden tight 12-set with just one
K6 (and S is not a clique). Thus both cliques are entirely high and
at least four vertices of S use at least twelve edges to them.

Three independent lows x,y,z in R are impossible. Their closed neighborhoods must cover R. Otherwise, for an uncovered vertex v of R,
take an independent transversal of A and B avoiding v by [Part 1](#part-1).
Both representatives also miss x,y,z, so these six vertices are independent. Their sizes total 21, so at least two of the
three pairs have a common neighbor. The corresponding six-sets S
are disjoint since every vertex in one sees only the remaining
member of the triple among the three, counting itself. They use
all 24 available edges to A and B, so in each six-set exactly two
vertices see triples in A and two in B. These four endpoints each
have four internal neighbors and three clique neighbors, leaving
no others. The seven vertices of R outside both six-sets have a
nonedge. Take its ends, one endpoint seeing A in the first six-set,
and one seeing B in the second. These four are independent and see
only three members of each clique. The two lists of size three have
nonadjacent representatives, impossible.

Therefore L is partitioned into two cliques P,Q. Indeed L has at least seven vertices, independence
number two and a triangle (if triangle-free, each neighborhood has
size at most two, and the nonneighbors of a vertex form a clique
of size at least four). Extend the triangle to a maximal clique.
Each other low sees at most one member by the low-low codegree bound,
so any two others miss some common member and must be adjacent.
Each vertex of Q (the other clique) sees at most one in P. If |L|≥9,
no vertex of P sees all of Q by degree. In that case the same codegree
bound shows each member of P sees at most one in Q, and two disjoint
crossing edges would give a nonadjacent low pair two common neighbors.
Hence for |L|≥9 there is at most one crossing edge.

In fact there is no pair x,y of nonadjacent lows with a common neighbor.
Otherwise consider its six-set S as above. In the missing-edge graph
on S each nonisolated vertex is of type A or B and has degree at most
two, since opposite triples have capacity two. Each type involves at
least two vertices, and if just two they are both leaves. If both
types involve three vertices, each is a two-edge path. Consequently
there are two leaves which either see complementary triples of one
clique or see triples in different cliques. Both leaves have no
neighbors outside S and their clique. Since S contains no low, they belong to
the analogous S' for every nonadjacent pair of lows. No new vertex
outside S can be in S': it would miss both leaves and would have
to see their two opposite triples. Thus S'⊆S always. But both cliques
are entirely high, so |L|≥9 and each of P,Q has size at least four.
For either low clique C, the high vertices of R complete to C form a
clique, since two nonadjacent ones would share at least four neighbors.
As R has no K6, there are at most 5−|C| of them. Among the 13−|L| high
vertices of R outside S, at least (13−|L|)−(10−|L|)=3 are complete
to neither P nor Q. Choose one. In each low clique a missed low vertex
has at most two common neighbors with it, so it sees at most two members
and misses at least two. At most one edge crosses between P and Q. Thus
this high vertex misses a nonadjacent low pair and belongs to its S′,
contradicting S′⊆S.
This also shows
that there is no crossing edge between P,Q, since that would give a
nonadjacent low pair with a common neighbor.

### Finishing the incidence count

Write p=|P|≥q=|Q|. Then 4≤p≤5 and p+q≥7. No high vertex in R
sees both P and Q, since it would be a common neighbor across them.
For x∈P and y∈Q the set S(x,y)=R−N[x]−N[y] has size five.

Fix y∈Q and put X=R−N[y]. This 12-set contains P, and all its other
vertices are high. Let U consist of the high vertices of R complete to
P. They belong to X and form a clique by codegree, so u=|U|≤5−p.
Set W=X−(P∪U). Then |W|=12−p−u≥7, and each w∈W sees at most two
members of P by codegree with a missed member. Every neighbor of P in
R outside P misses y. Since the lows in R also miss A and B,

```text
e(P,W) = p(7−p−u) > 12−p−u = |W|.
```

Indeed (p,u)=(5,0),(4,0),(4,1) give 10>7, 12>8, 8>7 respectively.
Choose z∈W with two neighbors in P.

There cannot be six distinct other high vertices of R each sharing
some S(x′,y′) with z, even if the low pair varies. If all six see z,
it has degree at least eight. Otherwise each nonneighbor among them
must see the complement of z's triple in the same clique, by the complementary triples argument above.
There are at most two such nonneighbors by capacity and z cannot see
triples in both cliques. Then z sees two lows, at least four of the six
and three clique members, again impossible.

If p=5, each other w∈W misses some common x∈P with z, so both lie
in S(x,y). This gives the prohibited six vertices. Hence p=4.
If q=4, fix x∈P missed by z and interchange the construction. Remove
Q and its at most one complete high neighbor from R−N[x]. At least
seven high vertices remain, including z since it misses all of Q. Each
other one misses some y′∈Q and shares S(x,y′) with z. This again
gives six. Consequently q=3.

There are now exactly seven lows in R. By D(G)≥9 and [Part 3](#part-3), A and B must each contain one low. A nonedge in an S(x,y)
would force one of A,B to be entirely high by [Part 1](#part-1).
Hence **every S(x,y) is a five-clique**.

Each w∈W seeing two members of P sees four more vertices in S(x,y)
for a missed x∈P. Each w seeing at most one is adjacent to every
other w′∈W, since they miss some common x∈P and share S(x,y).
Either way w has at least six neighbors in R. Thus vertices of W
send at most one edge each to A∪B, those of P send none and the
possible single member of U sends at most three.

By [Part 5](#part-5) the K6-free 12-set X contains an independent triple.
It sends at most 3+1+1=5 edges to A∪B, leaving at least seven choices
in total and at least one in each clique. Pick from the smaller list
first. The larger has at least four vertices and loses at most two.
The two representatives, y and the triple give six independent vertices.

The four cases at order 31 exhaust the possible numbers of six-cliques. The minimal obstruction would have $t\ge6$ and hence at least 37 vertices, as claimed.
