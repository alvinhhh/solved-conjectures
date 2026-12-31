# Nineteen noncenters are impossible at degree seven

We strengthen [EIGHTEEN](EIGHTEEN.md) to
$$
                           28\le C(7,2)\le30 .
$$
It remains to exclude $b=19$. We first reduce to simple rows of mass at least four. This forces a triangle at every vertex of degree three in the graph $H$ induced by the noncenters. Studying the edges of those triangles gives two opposite copies of every row. We finish by counting the sizes of the classes of equal rows up to sign.

Take $d=7,b=19$ and use [BOUND](PROOF.md), (1)–(4). All degrees and adjacency below refer to $H$. Write $r_x=q_x-k_x=\sum_{a\sim x}(k_a-2)$. We have $q_x\le11$ and at least $r_x-4$ pair blocks through $x$. A multiple entry forces $r\le4$ at both ends. For a multiple pair $x,y$ a common neighbor gives $k_x+k_y\le13$.

Group rows equal up to sign into classes. A vertex has class size at least $1+\max(0,r_x-4)$ by the distinct partners in pair blocks. By symmetry the support of any row contains whole classes, and vertices positive to one another belong to different classes by the zero diagonal. A simple row has support size $2s$.

## Multiple entries

Let $D_{xy}=m\ge2$. A common neighbor of degree two (a two) is simple and positive precisely to the other common neighbors and, for an edge $xy$, also to $x,y$. Its mass is $m$ for a nonedge and $m+1$ for an edge. Any common neighbor $a$ has $r_a\ge k_x+k_y-4$.

**Nonedge with a common two.** There are $m+1$ common neighbors. By (3) the other $m$ have degrees at least $7-m$. For $m=2,3$ they alone exceed $r_x\le4$. For $m\ge4$ each endpoint has degree at least $m+1$, so $m\le5$ and every common neighbor has class size at least $2m-5$. The two's support must contain $m$ such distinct classes (the other common neighbors are pairwise positive via $x,y$), impossible since $m(2m-5)>2m$.

**Edge.** Each endpoint has degree at most six since it contributes to the other's $r$. Thus $s_i\le q_i\le10$ at either end. For $m\ge4$, both degrees are at least five by (3), and $m\le5$. At most one unit of $r_x$ remains after counting $y$, so there is a common two. All common neighbors have class size at least three. The two's support needs at least $3(m-1)+2$ places including $x,y$, more than $2(m+1)$. For $m=3$, both degrees are at least four by (3), leaving at most two units, hence again a common two. Its mass four forces both other common neighbors to have degree at least three, forcing both endpoints down to four. Then $s_x\ge9>q_x$.

For $m=2$ with a common two, its mass three forces $x,y$ and the other common neighbor $w$ to have degrees at least four. The budgets at $x,y$ force all three degrees to be four. Consider the blocks through $x,y$. Each has $q=8$, so its three blocks have six other members in total by (1), and all are triples since neither row has an opposite. In each triple through $x$ both other members are negative to $y$ by balance. The same holds with $x,y$ exchanged.

To finish this case, let $t$ be the fourth neighbor of $x$, necessarily a two. If outside triangles it has exactly one positive partner since we excluded nonedges with a common two and a multiple entry. This partner would be a neighbor of $x$ of degree at least six by (3), impossible. Thus $t$ forms a triangle with $x,w$ since $xy$ already has its two common neighbors and the common two is saturated. Likewise the fourth neighbor of $y$ forms a triangle with $y,w$. Hence $D_{xw}=D_{yw}=2$ and $w$ also has three triple blocks. The three sets of six other members for $x,y,w$ are pairwise disjoint, since each member is zero to its own endpoint and negative to the other two. They avoid all three endpoints, requiring $18+3>19$ vertices.

We now know that a two on a triangle has mass two and both partners have degree at least five. A two outside triangles has a single positive partner of degree at least six, adjacent to both its neighbors.

For $m=2$ on an edge with neither common neighbor a two, both endpoints have degree at most four by the budgets. If $k_x=3$ then $s_y\ge8$ forces $k_y=4$ and $q_y=8$. The common neighbors have degree three by the budget at $x$. The fourth neighbor of $y$ must also have degree three since $q_y=8$. Equality $s_y=q_y$ requires every nonreturning two-step path from $y$ to end at a neighbor of $y$. Thus its fourth neighbor links to both common neighbors, as it cannot link to $x$. This gives a component consisting of $y$ joined to a four-cycle. Each cycle vertex has mass six (two at $y$, two at the opposite cycle vertex and one at each adjacent cycle vertex). The three blocks through $y$ are triples by (1) and nonsimplicity. Their six other members are negative to every cycle vertex by balance, exhausting all four negative sets. But a block through $x$ contains none of these six members, since all its other members are zero to $x$. It therefore cannot balance the positive entry at $x$ in the row of an adjacent cycle vertex. This excludes either endpoint of degree three. If both have degree four, both common neighbors have degree three and the remaining neighbor of $x$ is a two, impossible since $x$ has no neighbor of degree at least five.

**Nonedge without a common two.** Here $m+1\le4$. Neither endpoint has a two-neighbor since the common neighbors use at least three units of its budget and no neighbor can have degree five or more. Thus both endpoints have degree at most four. For $m=3$ this gives $s_x\ge9>q_x$. For $m=2$ an endpoint of degree three would force mass at least eight at the other endpoint, impossible since at least one path to the nonadjacent endpoint is lost in counting excess from $q\le8$. Thus both have degree four and all their neighbors have degree three.

Write $a,b,c$ for the common neighbors and $u,v$ for the extra neighbors of $x,y$ respectively. Of the eight paths from $x$, three reach $y$ and the other five must give at least four units of excess. Hence at most one further nonadjacent endpoint occurs. Among the neighbors of $x$ no two common neighbors can be adjacent (their edge would be multiple via $x,y$), and at most one can link to $u$ (otherwise $xu$ is multiple). Thus at most two of the five paths end at neighbors. At most three can reach one nonadjacent endpoint by the exclusion of multiplicity three or higher. Consequently there is exactly one edge, say $au$, and the remaining paths through $b,c,u$ reach a single vertex $z$. Likewise $v$ must link to exactly one common neighbor. It cannot link to $a$, already saturated, so $v=z$, making it adjacent to both $b,c$, a contradiction. All rows are simple.

## Minimum degree

In this section only, call degree at least six high. Each high vertex $p$ has a two-neighbor since $q_p\le11$. Therefore it has a neighbor $h$ of degree at least five. This neighbor is unique since $r_p\le5$. There must be at least two two-neighbors, since after counting $h$ at most two units remain for at least five neighbors. At most one two can form a triangle at $p$, since it must use $ph$ and this edge is simple. Thus some two is outside triangles and its positive partner must be $h$. In particular $h$ is high. High vertices consequently form disjoint adjacent pairs, each vertex having, besides its partner, only twos and at most one three.

Two such pairs cannot fit. The four high vertices send at least twenty edges to twos and threes, say $j\le4$ to threes. A two adjacent to two high vertices must join partners, since otherwise its unique positive partner would be high and adjacent to both, impossible. Each pair shares at most one two by simplicity. Thus we need at least
$$
4+(20-j-2)+\lceil j/3\rceil\ge20
$$
vertices.

Now a two $a$ outside triangles has row $e_y-e_z$ with $y$ high and $z$ its unique missing vertex. For each center $c$, block balance in column $a$ gives $1_{c\sim y}=1_{c\sim z}$ in the full graph. Hence $k_z=k_y\ge6$, including the case of empty center neighborhoods. Both neighbors of $a$ are adjacent to $y$. Since $y$ has at most one three, one of them is either its high partner or a two. In the latter case this two has neighbors $a,y$ and lies outside triangles, so its positive partner is high and adjacent to $a,y$, necessarily the high partner of $y$. In either case $a$ is adjacent to that partner. Thus $z$ cannot be that partner, forcing a second pair. This excludes all twos outside triangles and therefore all high vertices.

Finally suppose a two lies on a triangle with $x,y$. Both have degree five. If $x$ has another two-neighbor it requires a second degree-five partner, exhausting $r_x\le6$. The fifth neighbor of $x$ is then also a two, with neither partner available for another triangle. So the other three neighbors of $x$ all have degree at least three and $r_x=6$. Likewise $r_y=6$. The original two has support size four, yet it contains two distinct classes of size at least three. This excludes the last two.

## Small supports

We next show that every nonzero row has mass at least four.

Use (1)–(4) of BOUND. Since $2k\le q\le11$, degrees are three to five. A five has an opposite by (2). A four without an opposite has $q=8$, only three-neighbors, and exactly three blocks of size three by (1) and (2).

Let $S$ support a row of mass $s\le3$, with its two sign sets of size $s$. By (3), $k_y\ge7-s$ on $S$, so $s\ge2$. Blocks balance the signs. Put $m=2s$, $K=\sum_S k_y$, $T=\sum_{\{y,z\}\subset S}D_{yz}$ and $a_v=|N_H(v)\cap S|$. Let $i$ count members of $S$ isolated in $H[S]$ and $h$ count outside vertices with $a_v=0$. The small-support count of [EIGHTEEN](EIGHTEEN.md) gives
$$
 b\ge 4m+K/2-\binom m2-T+i/2+h.
$$
Indeed the number of paths of length one or two on unordered pairs is now $\binom m2+T$. In the last step of that count each isolated member saves $1/2$, and outside vertices with no neighbor in $S$ contribute separately.

For $s=2$ all four members are fives. Their two blocks exhaust the opposite sign, so entries across signs vanish. Each five has an opposite row in $S$ of the other sign, so same-sign entries vanish too. This gives $b\ge20$.

For $s=3$ each four exhausts the other sign in its three blocks, giving zero across signs at every four. Group rows in $S$ up to sign. Any four paired with a vertex whose row has an opposite gives zero, since one representative has the other sign. A four with an opposite also gives zero against an unopposed four by symmetry. Thus any class containing a four and both signs is unlinked to all of $S$. A nonzero pair involving a four must consist of two fours without opposites on the same side.

Write $u$ for the number of these unopposed fours (including those with no nonzero pair), $f$ for the number of fives. Then $i\ge u$. Among fives only classes consisting entirely of fives can contribute. Each contains both signs. Between classes the contribution is a signed entry times the product of the two sign imbalances. A size-two class has imbalance zero, so a positive total requires two triples, giving at most one and then $f=6$, impossible by the bound.

For the remaining pairs the maximum contribution, filling a side of three first, is respectively
$$
 0,0,1,3,3,4,6\qquad(u=0,1,2,3,4,5,6).
$$
But $T\ge2+(f+u)/2+h$, leaving only $u=6$, $T\ge5+h$.

Both sides now have a vertex positive to its two side mates. Choose such vertices $y,z$ on opposite sides. They share a triple block with third member $w$ outside $S$. Writing $D_v$ for row $v$, we have $D_w=-D_y-D_z$, so row $w$ is negative at all four side mates and zero at $y,z$. The latter two share its block, so $a_w=0$. This forces $h\ge1$, hence $T=6$. Now all three choices of $z$ for fixed $y$ work, with distinct third members by block uniqueness. Thus $h\ge3$, a contradiction.

## A constraint on pairs of threes

From now on we call the fours and fives the higher vertices. A five has at most one higher neighbor, which must be a four, since $q\le11$. Every three $x$ has mass exactly four and lies in a triangle as in [EIGHTEEN](EIGHTEEN.md). More precisely, if its neighbors are $a,b,c$ with $a\sim b$, the pairs $a,c$ and $b,c$ each have another common neighbor besides $x$. These two further vertices are distinct, since otherwise $a,b$ have a second common neighbor. We will use this rule repeatedly.

Write $M_y$ for the set of negative positions in row $y$. If threes $x,y$ have $D_{xy}=1$, each of the four blocks through $y$ must use a member of $M_x$, exhausting all four. Consequently $M_x\cap M_y$ is empty. In particular,
$$
 \text{if }D_{vx}=D_{vy}=D_{xy}=1,\quad k_x=k_y=3,
 \quad\text{then row }v\text{ has no opposite}.                         \tag{5}
$$
Indeed its opposite would be negative to both threes.

### Three threes in a triangle

A triangle $T$ of threes gives a prism with opposite triangle $U$ by the rule above. The three missing sets for $T$ partition twelve of the thirteen noncenters outside the prism. Every member of these sets shares a center with each of the two other vertices of $T$. Thus at most one outside vertex $w$ can be adjacent to $U$, and it can touch at most one member of $U$ by simplicity. If there is no such vertex, the isolated prism obstruction in [EIGHTEEN](EIGHTEEN.md) applies unchanged. It uses only the order 50 and the isolated prism, since a center can touch at most one prism vertex and the number of centers touching none is then $50-b-24$, which at $b=19$ is seven. In this case the forced matching on those seven vertices is already impossible.

Suppose $w$ exists. All rows on $U$ still have mass four, since the single extra edge contributes no positive entries. Two of these vertices are threes. For any pair of members of $U$, at least one is a three. Its four blocks exhaust the four missing positions of the other, so again all three missing sets are disjoint. The vertex $w$ reaches all of $U$ in at most two steps, so these sets partition the same twelve vertices as the sets for $T$.

Let $F$ be the adjacency matrix of $H$ and $v=\mathbf1_T-\mathbf1_U$ on $B$. Then $D_{BB}v=0$. Outside the prism this follows from the two partitions and the absence of positive entries to the prism. Within the prism each row has two positive entries on each side and no negative ones there. But $Fv=v-e_w$ and $F$ commutes with $D_{BB}$ by restriction of $AD=DA$ since $D$ vanishes on centers. This makes row $w$ zero, impossible.

### Two threes in a triangle

Suppose $a,b$ are threes in a triangle with a higher vertex $z$. By (5) the row of $z$ has no opposite. Thus $z$ is a four with only three-neighbors. Write these as $a,b,c,d$. Let $p,q$ be the remaining neighbors of $a,b$ respectively. They are distinct and outside this neighborhood by simplicity. Applying the rule at $a$ and $b$ gives $p\sim q$, and each of $p,q$ touches one of $c,d$.

If both touch $c$, then $c$ has neighbors $z,p,q$. The three $d$ cannot lie on a triangle with $z$ because $a,b,c$ have their degrees filled. Its two triangle partners must therefore touch two distinct members of $a,b,c$. Only $p,q$ are available outside the neighborhood of $z$, which makes $p,q$ share both $c$ and $d$ despite being adjacent.

We can now take $p\sim c$ and $q\sim d$. If $c,d$ are nonadjacent, the third neighbor $w$ of $c$ must be adjacent to $p$ to give a triangle at $c$. It cannot be $q$, since then $z,q$ would have three common neighbors $b,c,d$. The pair $z,w$ needs a further common neighbor. The vertices $a,b$ are saturated, leaving only $d$. Now $d$ has neighbors $z,q,w$, so the required triangle at $d$ gives $q\sim w$. This is impossible since $p,w$ already have $c$ as a common neighbor.

If $c\sim d$, neither $p$ nor $q$ can be a three. For example, the three known neighbors $a,c,q$ of $p$ are independent. But $D_{pb}=D_{pd}=D_{bd}=1$ by the paths through $a,q$, through $c,q$, and through $z,q$, respectively. So (5) forbids an opposite for $p$, impossible for a higher vertex adjacent to the higher vertex $q$.

## Three-neighbors outside triangles

It follows that each three has two higher neighbors in its triangle. Thus every three now has an opposite by $r_x\ge5$. Suppose two threes $x,y$ are adjacent outside their triangles, with respective triangle partners $a,b$ and $c,d$. The four partners are distinct as $xy$ is in no triangle. By the rule at $x$ we can label them so that $a\sim c$ and $b\sim d$. Each of $a,b,c,d$ has two higher neighbors, so each is a four with $r\ge6$ and at least two opposite rows.

The positive positions of row $x$ are $a,b,c,d$. The opposites of $a$ and $b$ fill all four negative positions, in two disjoint sets since $D_{ab}=1$. Thus $c,d$ have to be copies of $a$ or $b$ with the same sign, and each of the four vertices has exactly two opposites. As $D_{bc}=1$ by the paths through $a,d$, the rows of $a,c$ agree. In particular $D_{ac}=0$. Each of the four vertices has $r=6$, so besides its two higher neighbors and one of $x,y$ it has a three as its last neighbor.

Let $x'$ be this last neighbor of $a$. It cannot lie in a triangle with $a$. The edge $ab$ is already in a triangle, $D_{ac}=0$, and $x$ is saturated. So each of the two distinct higher triangle partners of $x'$ must touch one of $b,c,x$. But the only higher vertex outside the closed neighborhood of $a$ adjacent to any of $b,c,x$ is $d$. This is impossible. Hence all neighbors of every three are higher.

## Every row has two opposites

Each three now has $r\ge6$, so its row has at least two opposites. Consider a higher vertex $v$ with at most one higher neighbor. Among its three-neighbors, at most one can use $v$ in its triangle, since that triangle must also use a higher neighbor of $v$ and no edge lies in two triangles. At least two threes must therefore use $v$ outside their triangles.

For any such three $x$, its two higher triangle partners must each touch a further neighbor of $v$, and these further neighbors must be distinct. At least one of them is a three $y$. This $y$ cannot also use $v$ outside its triangle. Otherwise the shared triangle partner $a$ of $x$ and $y$ has $D_{ax}=D_{ay}=1$, and $D_{xy}=1$ by the paths through $a,v$. By (5) the row of $a$ has no opposite, impossible since $a$ has a higher neighbor on its triangle.

Thus $y$ is the unique three using $v$ in a triangle. Its neighbor $a$ shared with $x$ must be the third neighbor outside that triangle, since the edge from $v$ to its triangle partner cannot have a second common neighbor. Applying this to two choices of $x$ would give $v,a$ at least three common neighbors, impossible.

So every higher vertex has two or more higher neighbors. This rules out fives, and all fours now have $r\ge6$, proving the assertion.

## Parity

Every class of rows up to sign has at least four vertices. Some three exists since minimum degree four would imply $q\ge12$. Its support has size eight and contains two different classes, those of its triangle partners. Both classes therefore have size four. There are at most four classes altogether, of total size nineteen. Exactly one class must then be odd, since at most two classes other than the two fours remain. But the support of a row linked to this odd class would have odd size. Such a row exists since the class has nonzero rows. This final contradiction proves the bound.
