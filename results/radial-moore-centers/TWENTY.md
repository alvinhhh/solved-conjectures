# Structural restrictions for twenty noncenters at degree seven

The bound in [NINETEEN](NINETEEN.md) leaves $b=20$ as the first undecided case. We show that in this case all positive defects are one, all internal degrees lie between three and six, and every noncenter has at least three missing vertices. These are necessary conditions only. We refer to a vertex of degree $i$ in the graph $H$ of noncenters by its number $i$ in words. An opposite of a vertex is another vertex whose defect row is the negative of its own.

## Exclusion of multiple defects

Use [BOUND](PROOF.md) with $b=20,d=7$. Degrees refer to $H$. Write $h_i=7-k_i$, $r_i=q_i-k_i$. Then $q_i\le12$. At a nonsimple vertex $i$ all $h_i$ blocks have size at least three, with total excess over three equal to $5-r_i$ by (1). Every vertex has at least $r_i-5$ distinct vertices with the opposite row from pair blocks.

Suppose $D_{xy}=m\ge2$. Write $P_i$ for all other members of blocks through $i$. Each block through $x$ needs at least two negatives of $y$, so
$$
 |P_x\cap P_y|\le L=5-\max(r_x,r_y).
$$
Thus whenever $D_{zx},D_{zy}>0$,
$$
 s_z\ge h_x D_{zx}+h_y D_{zy}-L. \tag{5}
$$
Indeed both demands on the negatives of $z$ overlap only in this intersection.

## A common two

A common neighbor of degree two is simple, positive exactly to the other common neighbors and, for an edge, both endpoints. Its mass is $m$ on a nonedge and $m+1$ on an edge. Any common neighbor has $r\ge k_x+k_y-4$, so its class of equal rows up to sign has size at least $k_x+k_y-8$. Common neighbors are pairwise positive, hence in distinct classes. A row's support contains whole classes by symmetry.

On a nonedge with a common two, for $m=2,3$ the other $m$ common neighbors each have degree at least $7-m$ by (3), exceeding the budget of five in $r_x$. For $m\ge4$ both endpoints have degree at least $m+1$, and the two's support requires $m(k_x+k_y-8)\le 2m$. Thus $m=4$ and both degrees are five. No two common neighbors can be adjacent, since such an edge would be multiple and its ends have $r\ge6$. All neighbors of $x$ are common. At most five paths from $x$ remain after counting those to $y$. If five remain, some common neighbor supplies at least two since one is a two, giving two distinct endpoints. In all cases at most three further units of mass result, contradicting $s_x\ge8$.

On an edge with a common two and $m=2$, the two forces both endpoints and the other common neighbor to have degree at least four. Hence $4\le k_x,k_y\le5$ and $r_x\ge k_y$, $r_y\ge k_x$. Now (5) gives mass at least four for the two, impossible.

For any edge with $m\ge3$, both degrees are at least $m+1$. For $m\ge4$ there is a common two by the budget, and its support requires
$$
 (m-1)(k_x+k_y-8)+2\le2(m+1).
$$
This leaves only $m=4$ with degrees $(5,5)$. At least two common neighbors are twos. Their negative sets are disjoint since each has mass five and all five negatives must share blocks with the other. But a third common neighbor has an opposite, negative to both.

For $m=3$ without a common two both degrees are four and all three common neighbors have degree three. Then $s_x\ge9=q_x$, impossible since equality means every nonreturning two-step path ends at a neighbor, so $q_x$ is even. With a common two the other two common neighbors have degree at least three, so both endpoints have degree at most five. If either degree is four, (5) gives at least five for the two since $r_x\ge k_y$, $r_y\ge k_x$. For two fives both remaining common neighbors have degree three and the extra neighbor at each end is a two. Such a two cannot lie on a triangle since $xy$ is saturated and the other possible partners have degree at most three. Outside triangles a two has just one positive partner by the nonedge result above and this partner must have degree at least six, again impossible.

## Remaining multiple edges

Consider $m=2$ without a common two. A two on a triangle now requires both partners to have degree at least five, and a two outside triangles requires a neighbor of its neighbor of degree at least six. At either endpoint the other endpoint has degree at most five, and no other neighbor can have degree at least six by the budget. If $x$ has a two-neighbor, then $k_x=5$ and $y$ has degree three (its budget includes $x$ and both common neighbors). No common neighbor can have degree five by the budget at $y$, and no extra neighbor at $x$ can have degree five by its budget. So neither endpoint has a two-neighbor.

Consequently $k_x+k_y\le8$. Two threes would require $s_x\ge8$, impossible since $q_x\le8$ and equality would confine every path of length two from $x$ to its closed neighborhood, giving $q_x\le6$. For sum seven or eight at least one common neighbor $a$ has degree three. Put $K=k_x+k_y$. Each endpoint has $r\ge K-3$ by counting the other endpoint and at least one unit for each remaining neighbor, so $L\le8-K$. If the third neighbor of $a$ links to either endpoint, then (5) gives $s_a\ge6+\min(h_x,h_y)\ge8$, impossible since $a$ is then nonsimple of degree three. Otherwise $s_a\le2+(K-4)$ since after the triangle each further excess needs a path via $x$ or $y$. By (5) equality is required and $K=8$. Both common neighbors and all extra neighbors now have degree three. Equality requires the third neighbor $t$ of $a$ to hit the other common neighbor and both extra neighbors (every endpoint reached via $x,y$ outside the triangle must also be reached via $t$). Then $D_{tx}=k_x-2$ and $D_{ty}=k_y-2$. By (5), $s_t\ge10$. Yet $t$ is nonsimple with four degree-three neighbors, and cannot have a two-neighbor since none of its neighbors can have degree five. Hence $k_t\le5$ and $s_t\le q_t-2\le8$, a contradiction.

## Multiple nonedges

The $m+1$ common neighbors are independent (multiple edges are impossible) and all have degree at least three. Neither endpoint has a two-neighbor. Indeed no neighbor can have degree at least six, and a five would use the whole budget together with two common threes, leaving only twos. At most one two could complete a triangle with the five, giving endpoint degree at most four, too small for that triangle. Thus $m+1\le k_x\le k_y\le5$ after ordering.

Two threes are impossible by $s_x\ge8>q_x-1$. For $(3,4)$ we need $s_y\ge8$, $q_y\le9$, so every two-step path from $y$ except those to $x$ ends at a neighbor. All three common neighbors would have to link to the single extra neighbor of $y$, making a multiple edge. For $(3,5)$ all common neighbors have degree three, with distinct remaining neighbors (a coincidence gives a multiple pair of threes). Thus $s_x=2<4$.

If $m\ge3$ with $k_x=4$ then $s_y\ge9$, $q_y\le10$. The same argument as for $(3,4)$ requires each common neighbor to hit an extra neighbor at $y$, impossible with at most one extra. In the remaining cases common neighbors have no further shared neighbor. Indeed they are all threes except possibly a single four when both endpoints have degree four. A further shared neighbor would therefore give a multiple pair of type $(3,3)$ or $(3,4)$, both excluded.

**Two fours, $m=2$.** At $x$ the single extra neighbor $u$ can meet at most one common neighbor directly. Here $k_u\le4$ by the budget. All excess beyond two comes from such a triangle (two units) and paths via $u$ repeating endpoints reached through common neighbors. Hence $s_x\ge6$ forces a triangle and $k_u=4$, with both other paths repeating. Likewise for the extra $v$ at $y$. All common neighbors are now threes. Name them $a,b,c$ with $a$ linked to $u$, $b$ to $v$, and $c$ to $t$. Thus $u$ links to $v,t$ and $v$ to $u,t$.

Both $x,y$ have mass six, and $P_x,P_y$ are disjoint sets of six negatives of the other endpoint by block balance. They avoid all eight displayed vertices since each is reachable from both endpoints in at most two steps. Hence there is no simultaneous negative of $x,y$. But $t$ is positive to both, so has no opposite and $r_t\le5$. Its neighbors $c,u,v$ already cost five and no two-neighbor is possible without a neighbor of degree at least five. Now $s_t=4$ (positive to $u,v,x,y$), contradicting (5).

**Two fives.** All neighbors of either endpoint have degree three. Every common neighbor has an opposite since $r\ge6$. Thus each common neighbor $a$ has
$$s_a\ge4+(m-1)=m+3.$$
Indeed four negatives must share blocks with another common neighbor $b$, and the opposites of the $m-1$ others are negative to both $a,b$.

Call the $4-m$ neighbors exclusive to either side extras on that side. The third neighbor of $a$ is either an extra or external to both neighborhoods. If external, it cannot hit another common neighbor, so it must link to at least three extras to supply the additional mass. If an extra $u$ on the $x$ side, the triangle supplies two units, and the last neighbor of $u$ must be an extra $v$ on the $y$ side (another on the same side would give a multiple edge, and another common neighbor is likewise impossible).

Now $u$ has neighbors $x,a,v$. Its positives include $x,a,y$, and it needs a fourth by (3) at $a$. Hence the last neighbor of $v$ must be adjacent to $x$. If this is another common neighbor $b$, then $s_u=4$ with positives $x,a,y,b$. The opposite of $a$ is negative to $u,b$, impossible since all negatives of $u$ must share blocks with $b$. Otherwise the last neighbor is another $x$-extra $w$. Then $v$ has neighbors $y,u,w$, independent since $u$ is full. Its mass is at most three, one from $x$ via $u,w$, one from $a$ via $u,y$, and at most one more from the last path via $w$. This contradicts positivity to $a$.

Thus all common neighbors use distinct external vertices, demanding at least $3(m+1)$ incidences at extras, more than $4(4-m)$ available.

**A four and a five.** Here $m=2$. Take $k_x=4$. Write $u$ for the extra at $x$, and $v,w$ for the extras at $y$. We have $3\le k_u\le4$, and all five neighbors of $y$ have degree three. For every such multiple pair the four has mass at most six, by the single-extra count above. Consequently
$$
 D_{zx}>0,\quad D_{zy}\ge2
 \quad\text{is impossible.}
$$
Indeed all other types of multiple pair are excluded, so $z$ would be a four of mass at most six, whereas (5) gives at least seven since $r_y=5$.

Suppose a common neighbor $a$ has third neighbor $t$ external to both neighborhoods. Its mass is two plus the number of extras hit by $t$, hence at least two extras must be hit by (3) applied to another common neighbor. All three are impossible by the preceding observation with $z=t$. Thus $s_a=4$. Also $k_t\ge4$. For hits on $v,w$ this follows from multiplicity with $y$. For hits on $u,v$ up to symmetry, (5) gives $s_t\ge5$, whereas a three with neighbors $a,u,v$ has mass at most four. Indeed the paths via $a$ reach $x,y$, those via $u,v$ repeat these, and $uv$ gives two more units if present. Without $uv$ there are at most three remaining paths, none ending at neighbors, giving at most two further units.

It follows that $r_a\ge6$, so $a$ has an opposite. Each other common neighbor $b$ now has mass at least five, since it needs four negatives sharing blocks with the third common neighbor and the opposite of $a$ is negative to both. Thus at most one common neighbor uses an external vertex.

At most one common neighbor can link to each extra by edge simplicity. If there is an external choice, some other common neighbor $b$ therefore links to a $y$-extra, say $v$. To have mass at least five, after its two common-neighbor positives and the triangle, $b$ needs the last neighbor of $v$ to be $u$ (a link to $w$ makes $yv$ multiple). But now $v$ is positive to $x,y$ and needs mass at least five by (5). Through $y,b,u$ it gains two from the triangle and one from $x$, so $u$ must use two further links to neighbors of $y$. Together with $v$ these give $D_{uy}\ge2$, and one of the two must be a common neighbor, giving $D_{ux}>0$, impossible.

Finally if there is no external choice, write $a,b,c$ for the common neighbors linked respectively to $u,v,w$. The last neighbor $l$ of $v$ beyond $y,b$ cannot be a neighbor of $y$ by edge simplicity. It is not $x$, since $v$ is exclusive to $y$. To give $s_v\ge4$ by (3) at $b$, it must hit at least two of $x,a,c,w$. If $l\ne u$ then it can hit none of $x,a,c$, because their neighborhoods are $\{a,b,c,u\}$, $\{x,y,u\}$ and $\{x,y,w\}$ respectively, with $l$ neither $x,y$ nor a neighbor of $y$. Thus $l=u$. Exchanging $v,w$ and $b,c$ forces $wu$ as well. Now $u$ meets $a,v,w$, giving $D_{uy}\ge2$ and $D_{ux}>0$ as required for a contradiction.

This proves simplicity.

## The minimum degree

Use [BOUND](PROOF.md), (1)–(4), with $b=20,d=7$. Write $F$ for the adjacency matrix of $H$, restrict $D$ to the noncenters and use row notation. Then $FD=DF$, since the deleted rows and columns of $D$ vanish. We have $q_i\le12$ and at least $r_i-5$ distinct vertices with the opposite row from pair blocks, where $r_i=q_i-k_i=\sum_{j\sim i}(k_j-2)$. Call degrees at least six high. All adjacency below is in $H$ unless centers are specified.

A two on a triangle has just its two neighbors as positive positions. A two off triangles has just one positive position, the other common neighbor of its neighbors. These facts follow from simplicity and the short cycle through each noncenter. By (3) the triangle partners have degrees at least five, and the lone positive position off triangles is high.

## High pairs

If a two $a$ lies on a triangle with high vertices $p,h$, write its row as $e_p+e_h-e_z-e_t$. Commutation gives
$$D_p+D_h=F_p+F_h-F_z-F_t.$$
Each opposite of $a$ is negative to both $p,h$, so at its coordinate the left side is $-2$. It must therefore be adjacent to both $z,t$. There are at least $r_a-5\ge3$ such vertices, contradicting simplicity.

A high vertex $p$ with a two-neighbor must have a neighbor of degree at least five (the other triangle partner or the lone positive position of that two). Since $r_p\le6$, two such neighbors would both be fives, leaving all other neighbors twos. At most two twos could use those edges for triangles and none could be off triangles. Thus there is exactly one such neighbor $h$. At least two neighbors are twos since at most three units remain for the other neighbors. At most one two uses $ph$ for a triangle, so $h$ is high. By the preceding paragraph no two at $p$ lies on a triangle. Also $h$ has two-neighbors by the same budget. Thus these high vertices form disjoint pairs. At either end, besides the partner, there are only twos and at most two threes, or twos and one four.

Each of the at least three twos at $p$ has lone positive position $h$, so its other neighbor is adjacent to $h$. These other neighbors are distinct, since two twos sharing the same other neighbor would be positive to one another. At most two of the other neighbors can have degree above two. Thus there is a square $p,a,u,h,p$ with $a,u$ twos. Write
$$D_a=e_h-e_z,\qquad D_u=e_p-e_t.$$
Here $z,t$ are high by (3) and outside the pair because missing positions cannot be neighbors. Commuting at $a$ gives
$$D_p=F_h-e_p-F_z+e_t. \tag{1}$$
At coordinate $h$ this implies $D_{ph}=0$ since the edge gives a nonnegative entry. At $t$ it gives $D_{pt}=1-F_{zt}$ since $h$ has no other high neighbor.

Suppose there is only one high pair. Then $t$ has no two-neighbors and hence is a six with only three-neighbors by $q_t\le12$. It has $r_t=6$ and therefore an opposite, necessarily $p$ by column $u$. But then $D_{pt}=0$, forcing $t\sim z$ by (1), impossible.

Two pairs would send at least twenty edges to lower vertices. A two cannot meet two of these high vertices, since its lone positive position would have to be the partner of both. A three or four meets at most two high vertices by $q\le12$. Thus at most four edges can be saved in counting distinct lower neighbors, since at most eight edges go to threes and fours. Equality is necessary for order twenty. All four high vertices are sixes with two three-neighbors each, every such three meets two highs, and all remaining vertices are twos.

Now $p,h$ both have $r=6$, so by columns $u,a$ their opposites must be $t,z$ respectively. These are distinct by (1) at $t$, and form the second pair. All entries between the two pairs vanish by opposition and $D_{ph}=0$. Furthermore $p,t$ share a pair block since $p$ has one and $t$ is its only opposite. Likewise $h,z$ share a pair block. Consequently a three at $p$ cannot also meet $t$, nor can it meet $h$ since $D_{ph}=0$. Both threes at $p$ must therefore meet $z$, contradicting $D_{pz}=0$. This excludes all high pairs.

## Remaining twos

Any remaining high vertex is a six with only three-neighbors. Suppose a two $a$ off triangles has lone positive position $y$. Its neighbors $x,w$ are therefore threes adjacent to $y$, and $D_{xw}=1$. Thus $s_x\ge4$ by (3). At a three there are at most three positive nonneighbors, one per pair of neighbors. If there is a triangle, its pair cannot give a positive nonneighbor by simplicity, so reaching four requires a triangle and a further common neighbor for each of the two remaining pairs. At $x$ the triangle must use $y$ and its third neighbor $v$, since $a$ is off triangles. The pair $a,v$ then needs a common neighbor besides $x$, necessarily $w$. This gives the edge $yv$ two common neighbors $x,w$, impossible.

Finally a two on a triangle now has two degree-five partners $x,y$. If $x$ has no further two-neighbor then $r_x\ge3+3=6$. Otherwise the further two requires a different degree-five triangle partner at $x$ by simplicity, again giving $r_x\ge6$. Thus $x$ has an opposite $z$, one of the two negative positions in the original two's row. Since $D_{zy}=-D_{xy}=-1$, neither block through $y$ can contain $z$. Both must therefore contain the other negative position by balance, contradicting block uniqueness. No cases remain.

## Small row mass

Since $3\le k_x$ implies $2k_x\le q_x\le12$, we have $3\le k_x\le6$. A six has only three-neighbors and its sole block is a pair by (1).

Fix a row $x$ of mass two. Let $S$ consist of its two positive and two negative positions. Write $T=\sum_{\{y,z\}\subset S}D_{yz}$, $K=\sum_{y\in S}k_y$, let $i$ count members isolated in $H[S]$, and let $h$ count vertices outside $S$ having no neighbor in $S$. Every block meeting $S$ balances the signs. By the small-support count of [NINETEEN](NINETEEN.md) we have
$$
 20\ge 16+K/2-6-T+i/2+h .
$$
By (3) of BOUND including its negative version, members of $S$ are fives and sixes. Each five exhausts the other sign and hence has zero entry against any member with an opposite. A five with an opposite also has zero entry against any unopposed five by the same argument at the latter. Every five without an opposite has $q=10$ by (2), so is isolated in $H[S]$. With $r$ sixes and $u$ unopposed fives we have $K=20+r$ and $i\ge r+u$. The six-only classes have both signs and give total zero between them (at most two classes, necessarily balanced if two). Hence
$$
 u/2\ge T\ge r/2+i/2+h
$$
since each unopposed five has only one side mate. Thus $r=h=0$. In particular $x$ sees a member of $S$. Its triangle edges come in pairs, so both positive members are adjacent to $x$ and to each other. They give a positive pair and therefore are unopposed fives, contradicting isolation.

## Mass one at twenty

If $s_x=1$, the positive and negative members $y,z$ must be sixes. Their unique pair blocks coincide by balance, so $D_y=-D_z$. Their respective neighborhoods $U,V$ in $H$ are disjoint sets of six threes. Let $W$ be the remaining six vertices after deleting $y,z,U,V$. Each vertex other than $y,z$ has exactly two paths in total to $y,z$ of length one or two in $H$, by the opposite rows and the unique common block. Thus $U\cup V$ induces a perfect matching, each of its vertices has one neighbor in $W$, and each vertex of $W$ has two neighbors in $U\cup V$.

The vertex $x$ is in no triangle since one triangle gives two positive entries. Thus $x$ is outside $U$ and $V$ (adjacency to $z$ is impossible), and its two neighbors in $U\cup V$ are both in $U$, say $a,b$. They give $D_{ab}=1$ by their two common neighbors $x,y$, so $s_a\ge4$ by (3). Let $c$ be the matching mate of $a$, and let $w$ be the unique neighbor of $c$ in $W$. We have $w\ne x$ since $c=b$ would violate simplicity. Also $w$ is not adjacent to $x$, since then $x,c$ would have two common neighbors $a,w$. But the three branches of length two at $a$ end respectively in
$$
 U\setminus\{a\},\quad \{y\text{ or }z,w\},\quad \{b\}\cup N_{H[W]}(x).
$$
The only overlap is $b$, and only $c,y$ can also be direct neighbors among those endpoints. Thus $s_a\le3$, a contradiction. Together the two exclusions give $s_x\ge3$ at twenty.
