# Excluding eighteen noncenters at degree seven

In the notation of [BOUND](PROOF.md), the estimate in [SEVEN](SEVEN.md) improves to
$$
                         28\le C(7,2)\le31 .
$$
It suffices to rule out $b=18$. Then $q_x\le10$ and at least $q_x-k_x-3$ blocks through $x$ have size two. We refer to a vertex of degree $i$ in $H$ by its number $i$ in words. All degrees and neighborhoods below are in $H$ unless otherwise indicated.

## Simplicity

Suppose $D_{xy}=\mu\ge2$. Neither endpoint has an opposite row, so
$$
                 \sum_{a\sim i}(k_a-2)=q_i-k_i\le3,\qquad i=x,y.
$$
Any common neighbor gives $k_x+k_y\le12$. A common neighbor of degree two has positive entries precisely at the other common neighbors and, if $xy$ is an edge, also at $x$ and $y$. Each of these entries is one.

First suppose $xy$ is an edge. Both degrees are at most five. For $\mu=2$, if the two common neighbors together contribute at least two units above degree two, then $k_x,k_y\le3$. This contradicts $s_x\ge2(7-k_y)\ge8$ and $s_x\le q_x\le6$. Otherwise one common neighbor is a two with mass three and has a positive partner of degree at most three, again impossible by (3) of BOUND. For $\mu\ge3$ we have $s_i\le q_i\le8$ at both endpoints, so $k_x=k_y=5$ and all common neighbors are twos. A common neighbor has mass $\mu+1$ and another two as positive partner, forcing $\mu=4$. Each of these four twos has $q=8$ and hence three distinct opposite rows at least. The four classes of rows up to sign are distinct because the twos are pairwise positive. The support of each such row contains the other three whole classes by symmetry. This requires at least twelve places, although the support has size ten.

Now suppose $xy$ is a nonedge. There are $\mu+1$ common neighbors. If one is a two, its mass is $\mu$ and all the other $\mu$ have degree at least $7-\mu$. For $\mu=2,3$ this contradicts the budget of three units above degree two. For $\mu\ge4$ at least two common neighbors are twos, forcing $\mu\ge5$. Thus both endpoints have degree six and $\mu=5$. At least three common neighbors are twos with $q=10$ and hence at least five opposite rows each. Again the support of size ten cannot contain two other such classes.

This leaves only a nonedge of multiplicity two with three common neighbors all of degree three. Apart from them the endpoints have only two-neighbors. Some endpoint $x$ has degree above three since otherwise $s_x\ge8>q_x$. Choose a two-neighbor of $x$. The preceding cases show that the two neighbors of any two cannot have a multiple entry between them. If the two lies on a triangle it has mass two, so both triangle partners have degree at least five. Otherwise it has just one positive partner, the opposite vertex on a quadrangle, of degree at least six. In either case $x$ has a neighbor of degree at least five, impossible. Thus all rows are simple.

## The minimum degree

If a two belongs to a triangle, each of the other two vertices has degree at least five. At one such endpoint $a$, the other contributes at least three to $q_a-k_a\le5$. There is another two-neighbor of $a$, and it cannot be in a triangle since the only possible edge to another high-degree neighbor at $a$ is already in a triangle. Thus the presence of a two would give a two outside triangles.

Its opposite on a quadrangle is a vertex $y$ of degree at least six. Every vertex of degree at least six has a two-neighbor by $q\le10$. This forces a neighbor $h$ of degree at least five, by the triangle or quadrangle through that two. Beyond $h$, at most one unit remains in $q_y-k_y$. There is therefore a two-neighbor of $y$ outside triangles, since at most one such triangle can use $yh$. Its opposite must be $h$. Thus $k_h,k_y\ge6$, which forces both to equal six and all their other neighbors to be twos. The same reasoning applies starting at any vertex of degree at least six.

Apart from at most one common neighbor, the other neighbors of $y,h$ must pair off in paths of length three between them by the required quadrangles. Their component has eleven or twelve vertices. Take a two on one of the paths with opposite $y$. Its defect row has the form $e_y-e_z$ for a missing vertex $z$. Block balance gives identical sets of center neighbors at $y,z$, hence $k_z=6$. But $z$ cannot be $h$, which the two reaches, and another component of at least eleven vertices cannot fit. This proves $k_x\ge3$ throughout.

## Small supports

We have $3\le k_x\le5$ by $2k_x\le q_x$. A five has only three-neighbors. Every four has at least one opposite row and every five has at least two, since $q_x-k_x-3\ge k_x-3$.

For a set $S$ of $m$ vertices in $B$, write $K=\sum_{y\in S}k_y$. Suppose $D[S,S]=0$ and every block meeting $S$ contains at least two of its vertices. Then
$$
                     b\ge 4m+K/2-\binom m2 .                              \tag{1}
$$
Indeed, let $e$ count the edges inside $S$, let $R$ count its pairs sharing a center, and put $a_v=|N_H(v)\cap S|$. Each pair in $S$ has exactly one path of length one or two. Therefore
$$
             R\ge(7m-K)/2,\qquad \sum_{v\in B}\binom{a_v}2=\binom m2-e-R .
$$
The first inequality counts incidences using the hypothesis on blocks. Outside $S$, the number of neighbors of $S$ is at least $\sum_{v\notin S}(a_v-\binom{a_v}2)$. Hence
$$
 b\ge m+K-e+R-\binom m2+\sum_{v\in S}\binom{a_v}2 .
$$
Since $2e=\sum_{v\in S}a_v$ and $a/2-\binom a2\le1/2$ for nonnegative integers, (1) follows.

Now take $S$ to be the support of row $x$ with $s_x\le3$. Both versions of (3) in BOUND give $k_y\ge7-s_x$ for $y\in S$, so $s_x\ge2$. Block balance gives the hypothesis on blocks. The support is a union of whole classes of rows up to sign, and each has both signs. Entries within a class vanish. A class consisting entirely of fives has at least four elements, since both signs need at least two representatives. Thus at most one such class occurs in $S$.

If $s_x=2$, all four vertices are fives, so $D[S,S]=0$. If $s_x=3$ and $y$ is a four in $S$, its three blocks each use a different vertex of $S$ with sign opposite to $D_{xy}$, exhausting all three. Thus $D_{yz}=0$ at every such vertex $z$. Every other class in $S$ contains one of these vertices, so the whole class of $y$ is unlinked to all others. This again gives $D[S,S]=0$. For $m=4,K\ge20$ and for $m=6,K\ge24$, inequality (1) gives respectively $b\ge20$ and $b\ge21$. Therefore every row has mass at least four.

## The prism obstruction

Every three lies in a triangle and has mass four. Indeed each of the three pairs of neighbors gives at most one positive partner through a repeated two-step path if nonadjacent, or two triangle partners if adjacent. Simplicity permits at most one adjacent pair.

Suppose a three has only three-neighbors. Its triangle consists of three threes. The three remaining neighbors, one per triangle vertex, are distinct by simplicity. For each vertex of the triangle, the two nonadjacent pairs in its neighborhood must both yield a repeated two-step path. Consequently the three remaining neighbors also form a triangle. We have a triangular prism $F$.

Each vertex of the first triangle has four missing partners outside $F$, whose internal diameter is two. The three sets of missing partners are disjoint. Indeed for distinct $i,j$ of this triangle the four blocks through $j$ need four distinct missing partners of $i$, since $D_{ij}=1$. Thus every missing partner of $i$ shares a center with $j$. The three sets partition the twelve outside noncenters. Every outside noncenter must therefore be missing from one triangle vertex and share a center with the other two. None can be adjacent to the second triangle, as that would give a path in $H$ of length two from the first triangle. Hence $F$ is a component of $H$.

Every center touches at most one prism vertex. The centers touching it form a set $Y$ of size $6\cdot4=24$ and the remaining centers a set $Z$ of size eight. Each $z\in Z$ needs six distinct neighbors in $Y$ to reach the prism. The seventh neighbor must be in $Z$, since another in $Y$ would give duplicate paths and a single noncenter neighbor violates block balance. Thus $Z$ induces a perfect matching, with adjacency matrix $M$. Every center in $Y$ reaches four prism vertices through its own attachment, including the attachment itself. The other two require exactly two neighbors in $Y$, so $Y$ induces cycles of length at least five.

Along such a cycle let $E_i$ be the incidence vector in $Z$ of neighbors of vertex $i$. Counting the unique paths of length one or two from this vertex to $Z$ gives
$$
                E_{i-1}+E_{i+1}+(I+M)E_i=\mathbf1 .
$$
Multiplying by $I-M$ yields $(I-M)E_{i+2}=-(I-M)E_i$. The difference vector determines $E_i$, since it cannot select both endpoints of a matching edge. Thus $E_{i+4}=E_i$. The average number of selected endpoints over $Y$ is $6\cdot8/24=2$, so some two distinct centers four steps apart share at least two neighbors, impossible.

It follows that every three has a higher-degree neighbor, so $q_x-k_x-3\ge1$ at each three. Now every row has an opposite.

## Block sizes

First suppose there is no block of size three. At a three there are four blocks and at most three extra places beyond size two, by $q\ge7$ and (1) of BOUND. Thus at least three blocks have size two. At a four there are three blocks and at most two extra places, giving at least two pairs. At a five both blocks are pairs. Every class therefore has size at least four. In a class of size four the signs split two and two. Such a class cannot contain a three. Its fours must have $q=8$ to avoid three pair blocks. Thus every member has only three-neighbors.

There is a three since $q\le10$ forbids minimum degree four. This three has a triangle, whose vertices are in three pairwise linked classes. Its own support has size eight and contains both other classes. These must have size four each. But then neither can be adjacent to the other, contradicting the triangle.

Finally suppose there is a block of size three. Its rows are in distinct classes, since opposite rows would force a zero row and equal rows would force a multiple entry. Each occupied column contains one of each sign. Thus the union of the three supports has size $s_1+s_2+s_3\ge12$ and avoids the three classes of the block. Each class has size at least two. Equality follows throughout, so every triple has masses $4,4,4$ and uses classes of size two.

Every vertex of such a class has exactly one pair block, with its unique opposite. It is either a three with $q=7$ or a four with $q=8$, by the bound on pair blocks. Counting the other members by (1) of BOUND shows that its remaining blocks are all triples, numbering three or two respectively.

Fix a triple of classes $X,Y,Z'$. The twelve outside vertices split into three groups of four according to which of $X,Y,Z'$ they are unlinked to, since each occupied column has exactly two nonzero entries and each row has eight. A second triple through the same vertex of $X$ cannot reuse $Y$ or $Z'$. With the same signs the same pair of vertices would recur. Reversing the sign of a reused class would force a third row with an entry of magnitude two at a column shared by the two original rows. Thus a second triple through the vertex in $X$ uses two new classes of size two, exhausting the four outside vertices unlinked to $X$. In particular there is no third triple through this vertex. This applies to every vertex occurring in a triple, so each is a four. Yet each has only three-neighbors, and the second triples for $X,Y,Z'$ together put every class in a triple, a contradiction. This rules out $b=18$.
