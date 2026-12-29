# A sharp bound for trees with paths of cubic supports

Fix $k\ge9$, $D=k-4$, $q=k-1$. A path is simple and is oriented with vertex degrees nondecreasing. Saturation means there is no such path of order $k$, but inserting any nonedge produces one, with both endpoint degrees updated. Readiness means that raising any single degree label by one, without changing edges, produces a path of order $q$ ending at the raised vertex or a path of order $k$ anywhere.

Consider a finite nonempty simple graph with the following partition.

* The degree-four vertices induce a forest, with at least two vertices in each tree. Tree leaves have no hub neighbors.
* Hubs are independent, have degree at least five and see only tree vertices.
* Each cubic support sees exactly one tree vertex. Its other two neighbors are supports or lows. Each low has degree two and sees only supports.

There are no restrictions on the number, shapes or relative sizes of the trees, the placement of the supports within or between them, or the incidence pattern of the hubs beyond these conditions.

Write
\[
 L(2a)=3\cdot 2^{a-1},\qquad L(2a+1)=2^{a+1},\qquad
 L=L(D),\qquad r=\frac{60L-25}{41L-12}.
\]
**Claim.** Every ready saturated graph in this class has $|E|/|V|\ge r$. This gives $455/316$ at $k=9$. Equality forces full trees of diameter $D$, no edges between supports and every hub of degree five. The equal-depth example of [Trees with equal leaf depths](PROOF.md) attains the ratio. Only that attainment and the choice of target use the cited construction. The lower bound below is independent of its verification.

In particular, degree-two positions in a tree may have an additional support or a second hub. Arbitrarily long support paths, even those shared by trees of different diameters, are allowed. The result leaves open isolated degree-four positions, hubs on leaves, chains of lows, and supports with zero or multiple tree neighbors. It gives no universal lower bound for the saturation problem.

## Local consequences of readiness

Every vertex of the partition belongs to a nonempty tree or is linked to one through the specified incidences. A tree vertex without a hub must end an original path of order $q$. Indeed after its raise it has no possible successor, and lowering the terminal label back to four preserves monotonicity. Such a path, once in the tree, follows a simple tree path to its end. Any unused tree neighbor there would extend it to order $k$. Thus every internal tree vertex sees a hub, has tree degree two or three, and every leaf ends an original path of order $q$. Call the first tree vertex of such a path its origin. Before the origin the path consists of supports, optionally preceded by one low, or is empty.

A tree vertex $x$ with two tree neighbors and a support $z$ has a leaf neighbor. To see this, raise $z$ to four. The only newly allowed direction is from $x$ to $z$, which must then be the last step. A path of order $q$ ending at $z$ without this step would already exist before the raise and could continue to $x$, since it lies entirely below the tree. A new path of order $k$ would need an original path of order $q$ to $x$, impossible for an internal vertex. Thus there is an original path of order $q-1$ to $x$. Continuing along any unused tree edge must reach a leaf, since one more tree edge would be forbidden.

Write $d$ for the tree diameter. Every leaf is peripheral, meaning it has eccentricity $d$. In fact it must be a farthest vertex from its origin, since otherwise one could replace the tree portion by a longer one. In a tree all farthest vertices are peripheral. For completeness, take the midpoint of a diameter, allowing a half-edge distance. Every vertex is within $d/2$ of the midpoint, since one diameter endpoint lies across the midpoint from it. The maximum distance from any vertex equals its distance to the midpoint plus $d/2$, by the same argument. This proves the assertion. Each leaf has three supports. Starting at a low and a support, or using two adjacent supports, one can precede a diameter by at least two vertices. Thus $d\le D$.

For any two nonadjacent leaves in the same tree their insertion requires an original path of order $q$ to one avoiding the other. Both raised labels are five and the only possible successor of either is the other via the new edge. Without that step any new path of order $k$ would already have existed. In particular if all origins are leaves and $d\ge2$, there are at least three distinct origins. One leaf cannot supply itself, and a pair cannot supply its own insertion.

## Charging the support edges

Let $m$ count edges between supports. A support is single if it has no support neighbor. Its two other neighbors besides its tree vertex are then lows. Call a tree short if $d\le D-2$. Set $\alpha=11/50$. Assign each support the following weight.

* A single support in a short tree has weight $\alpha$.
* A single support in any other tree has weight $-\alpha$ at an internal vertex, and zero at a leaf.
* Every support in a nonsingle component of order $j$ of the induced support graph has weight $w_j=1-(1+\alpha)/j$. In particular $w_2=0.39$ and $w_j>0.59$ for $j\ge3$.

The sum of the weights is at most $m$. For the key point, take a low $b$ adjacent to a single support $z$ of a short tree. It cannot have as its other neighbor a single support $z'$ at **any** leaf $y$. Indeed insert $by$. The raised leaf has no successor, and a path avoiding $b$ could only end at $y$ if it uses $y$, so could not be new. A path using the new edge ends $b,y$ and is too short, since the only predecessors of $b$ are single supports or their preceding lows. Otherwise a path using $b$ can have at most two vertices before it. Exiting through $z'$ can only lead on to the terminal $y$. Exiting through $z$ allows at most four vertices through $z$, followed by at most $d+1$ more in the short tree including any terminal hub. This last bound holds because exiting to a hub requires stopping at an internal vertex, and the raised leaf cannot lead on to a hub. The total is at most $4+(D-2)+1=q$, a contradiction.

Also, if both neighbors of a low are singles from short trees, raising just the low cannot give readiness. A path through it again has at most $q$ vertices and a path ending there has at most three. Consequently the two low incidences of each positive single must meet negative singles or endpoints of nonsingle support paths. A negative single absorbs at most two incidences. A nonsingle path absorbs at most two and its $j-1$ edges exceed its total weight by $\alpha$. Support cycles have no low neighbors and are also within budget. This proves the weight bound even when support components run through many trees.

## Counting

For a tree let $\ell$ count leaves, $u$ count vertices of tree degree two, and $g$ count the latter with two hubs. There are $\ell-2$ vertices of tree degree three. The numbers of tree vertices, hub incidences and supports are therefore
\[
 v=2\ell-2+u,\qquad h=\ell-2+u+g,\qquad s=3\ell+u-g.
\]
There are globally $\sum s-m$ lows, by counting low incidences. In $|E|-r|V|$ each vertex of degree $a$ contributes $a/2-r$. A hub of degree at least five thus contributes at least $1/2-r/5$ per incident edge. Write $W$ for the sum of weights of supports attached to this tree. With $\delta=r-1$, the total excess is at least the sum over trees of
\[
 (2-r)v+(1/2-r/5)h+(5/2-2r)s+\delta W
 =-M(1-\ell/L)+Uu+Cg+\delta W,
\]
where
\[
 M=5-12r/5,\quad U=5-16r/5,\quad C=9r/5-2,\quad
 M/L=12-41r/5.
\]
The following rounded bounds all follow from $455/316\le r<60/41$ and $L\ge8$:
\[
 0.439<\delta<0.464,\quad M<1.545,\quad M/L<0.194,
 \quad U>0.317,\quad C>0.591,\quad U-\alpha\delta>0.214.
\]
All decimals here are rational bounds. The supplementary [arithmetic check](support.py) verifies the inequalities used below with exact fractions.

## Diameters $D$ and $D-1$

Root at the midpoint, treating the central edge as two roots in the odd case. All leaves have the prescribed full depth by peripherality. A missing child at a vertex of tree degree two costs at most $L(d)/3$ leaves in comparison with the full tree. This is the largest branch at an even center, and for an odd center the largest missing child subtree has $L(d)/4$ leaves. Missing subtrees are disjoint. A degree-two vertex with a support instead costs just one leaf, since it has a leaf neighbor and $d\ge4$ excludes a leaf neighbor at the center. Thus
\[
 L(d)-\ell\le u-g+gL(d)/3.
\]
The penalty $U-\alpha\delta$ per degree-two vertex with a support covers $M/L$, even after paying for negative single weights. The penalty $U+C$ for a double hub covers $M/3$. This disposes of $d=D$.

For $d=D-1$ the additional deficit $M(1-L(d)/L)$ is at most $M/3$ by the two formulas for $L$. Every origin of a path of order $q$ to a leaf now needs at least three preceding vertices, hence a nonsingle support. If there are at least three origins, their weights pay at least $3(0.39)\delta$. When $D$ is even, $r\ge139/96$ and this exceeds $M/3$. When $D$ is odd the deficit is only $M/4$, also covered.

If there are fewer than three origins there must be an internal origin, by the insertion condition for two leaves. It has a support and hence a leaf neighbor. Its adjacent leaf needs a path of order $q$ from some other origin, since the leaf is not farthest from this internal origin. Thus there are at least two origins. The internal origin has a nonsingle support, so in addition to its weight it releases the $\alpha\delta$ reserved for a negative single. For two origins the amount available after the missing leaf is paid for is at least
\[
 2(0.39)\delta+U-M/L.
\]
For $D\ge6$, $M/L\le1.545/12$ and this exceeds $M/3$. For $D=5$ it exceeds $M/4$. This proves nonnegative excess in both cases.

## Short trees

Every support now pays at least $\alpha$. First take a one-edge tree $xy$. An original path of order $q$ to $y$ enters $x$ via a support $z$, with $D+1$ vertices before $x$. Insert $zy$. The raised $y$ is terminal, so a new path of order $k$ must use $z$. If it enters $z$ from below the tree, it has at most $D+1$ vertices through $z$, since originally that prefix could continue through $x,y$. At most two vertices can follow, still too few. Thus the path enters $z$ from $x$ and can only continue to $y$. It needs at least $D+1$ vertices before $x$, entering $x$ through a different support. Interchanging $x,y$ proves there are four distinct supports with component order at least $D$. Hence
\[
 \delta W\ge\delta(2\alpha+4w_D)>M(1-2/L).
\]
For $D=5$ use $w_D=0.756$, $L=8$. For $D\ge6$ use $w_D>0.796$ and the right side is below $1.545$.

Suppose henceforth $d\ge2$. Each origin needs at least $D+2-d\ge4$ preceding vertices, so one of its supports belongs to a component of order $j\ge D+1-d\ge3$ and pays over $0.37$ extra. There are always at least two such payments. Indeed, a unique origin would have to be internal and equidistant from all leaves. Its adjacent leaf forces $d=2$, and it is then the middle of a three-vertex path. The path of order $q-1$ to the middle guaranteed by readiness of its support must enter through a leaf, since it avoids that support and the middle has no other one. This gives a second support with at least $D$ vertices in its prefix including itself, thus $j\ge D-1$. More generally, for this three-vertex tree with a support in the middle, two supports always have $j\ge D-1$, by the same argument if there is only one origin.

The available amount $Uu+Cg+\delta W$ is bounded below by
\[
  0.317u+(0.591-0.464\alpha)g+
  0.439\big(\alpha(3\ell+u)+0.37 b\big),
\]
where $b=2$ in general and $b=3$ if every origin is a leaf. This exceeds $1.545$ in each of the following cases, by substitution at the smallest indicated parameters.

* $\ell\ge4$ and $u=0$ (use $b=3$).
* $\ell\ge3$ and $u\ge1$.
* $\ell=2$ and $u\ge2$.
* $\ell=2$, $u=g=1$.

For the remaining two cases the diameter is two. Put $w=1-1.22/(D-1)$.

* If $\ell=3$ and $u=0$, all three leaves are origins, so the available amount is at least $\delta(6\alpha+3w)$.
* If $\ell=2$, $u=1$ and $g=0$, the amount is at least $U+\delta(5\alpha+2w)$ by the two long supports found above.

For the first expression, $D\ge6$ gives $w\ge0.756$, so even $0.439(6\alpha+3w)>1.545$. At $D=5$ the target is only $5M/8$. For the second expression, $D\ge8$ gives $w\ge1-1.22/7$ and $\delta\ge139/96-1$, so the amount exceeds $1.545$. For $5\le D\le7$ it is at least $0.317+0.439(5\alpha+2\cdot0.695)>7M/8$, sufficient since $L\le16$.

Thus every tree contributes nonnegative excess after the common support-edge budget is distributed. The estimates are strict for every shorter tree and for a tree of diameter $D$ with any degree-two position. With only full trees left there are no negative weights, and every nonsingle support has positive weight. Any hub of degree greater than five also gives strict excess in the incidence estimate. This proves the claim.
