# Exact equality orders in the two tree classes

Use the notation and the equal-depth trees of [the construction](PROOF.md). For $k\ge9$ put $D=k-4$, let $L$ be its number of leaves, $t=L-2$, $A=60t+95$ and $B=41t+70$. In either restricted class of [the forest and cycle bounds](CYCLES.md) and [the support path bound](SUPPORT.md), the possible orders $n\ge3$ attaining density $A/B$ are precisely
\[
     n=\frac{uB}{5},\qquad u\ge2,\quad 5\mid ut .
\]
In the first class all degree-three vertices are supports. The second class includes the stated readiness assumption. No necessity statement for general saturated graphs is intended. The examples are ready saturated, so the upper bounds apply without restrictions.

The cited equality conditions force a positive number $u$ of full trees. Every internal vertex has a single hub, every leaf has three supports, every support has two low neighbors, and every hub has degree five with only internal tree neighbors. There are $ut/5$ hubs. Counting vertices and edges gives $n=uB/5$ and $uA/5$ edges. If $5$ does not divide $t$, the five-tree construction and disjoint repetitions suffice. Henceforth put $t=5m$. Since $t$ is even, $m$ is even and at least two.

## One tree does not work

For even $D=2a$ insert the missing edge from the center $c$ to a hub other than its own. A nondecreasing degree path has at most two vertices below degree four. Its fours lie in one component of the tree minus $c$, of diameter $2a-2$, so number at most $D-1$. There are at most three higher vertices, since the high subgraph consists of a path on three vertices and isolated hubs. To reach $k=D+4$ the segment of fours must span a diameter of one of those components and continue to a higher vertex. That diameter ends at a leaf with no such neighbor.

For odd $D=2a+1$ choose one central endpoint $c$ and a support $z$ in its own half. Insert $cz$. At most two vertices of degree below four and at most two vertices above four can occur on a path, the only high edge being from $c$ to its hub. The four graph consists of the tree minus $c$ with $z$ attached to its leaf. The components in the half of $c$ have diameter at most $2a-1$ even with the extra leaf $z$. The intact opposite half allows $D$ fours, but attaining this requires a diameter ending at a leaf with no higher neighbor. Thus saturation fails in either parity, regardless of the wiring.

## A ring of any number of trees

Use $u\ge2$ full trees in cyclic order. On each directed step introduce $m$ new hubs, each with three incident positions in the departing tree and two in the arriving tree. For $u=2$ the opposite steps have distinct sets of hubs. Each tree now has $m$ outgoing and $m$ incoming hubs with $5m=t$ slots together. Join corresponding supports cyclically through a new low per step as in the five-tree construction. At $u=2$ each pair of corresponding supports has two distinct common lows. The resulting graph is simple.

We fill each tree's positions bijectively into its slots. At every incident hub reserve one position in this tree for a parent of leaves. We require that every internal nonparent other than an even-diameter center has a reserved parent at its hub in the same tree but in a different central branch for even $D$, or the opposite half for odd $D$. Even-diameter centers must use outgoing hubs.

* If $D=2a$, put $b=2^{a-2}$, so each of the three branches has $b$ parents and $b-1$ other internal positions. Then $5m=6b-2$ and $m\ge b$. Choose any $2m$ distinct parents as reserves, possible since $2m\le3b$. Place the center in an extra slot of an outgoing hub. Each set of $b-1$ remaining nonparents in one branch has at least $2m-b-1\ge b-1$ allowed slots because at most $b$ reserved parents are in that branch. The union of allowed slots for any two branches contains every remaining slot. Since $3m-1\ge3(b-1)$, Hall's theorem assigns the nonparents, and the spare parents fill all remaining slots.
* If $D=2a+1$, write $b=2^{a-1}$. Each half has $b$ parents and $b-1$ other internal positions including its root, and $5m=4b-2$. At half the outgoing and half the incoming hubs use a reserve from the first half, and at the remaining hubs from the second half. Each half supplies $m\le b$ reserves. For nonparents in one half there are $3m/2\ge b-1$ extra slots with opposite reserves, disjoint from those used for nonparents in the other half. Fill the spare slots with unused parents.

## Insertion and readiness

As in the original construction all unchanged paths have at most $q=D+3$ vertices. Each low sees two supports from different trees and every hub has a parent in each of two trees. These properties give all single raises and the same insertion witnesses as in the original proof except possibly when **both** endpoints are internal. In particular, for one raised internal vertex use a path of order $q-1$ to a parent of its hub in another tree, then the hub and the raised vertex. For a second changed support or leaf this prefix can avoid it, and a second changed hub is different from the one used.

For internal endpoints $c,d$ in one tree we can again use the other tree at the hub of $c$. Suppose they lie in different trees. If either is a parent, say $c$, reach it by an order-$(q-1)$ path and append $d$ and the hub of $d$. The last three labels are five. If one is a noncentral nonparent, use its reserved parent in the same tree. There is a path of order $q-1$ ending there avoiding the changed vertex. In the even case start the tree segment at a leaf in the third branch. In the odd case choose a leaf in the half of the changed vertex but below the other child of that half's root. Append the hub and the changed vertex.

It remains to take two centers. For even $D$ their hubs are different since each center uses its outgoing step. Within the branch of the reserved parent at the hub of $c$, take a leaf at tree distance $D-3$ from that parent, using the opposite child of the branch root. Prepend a low and a support at this leaf. This gives $D$ vertices avoiding $c,d$. Append the hub of $c$, then $c,d$ and the hub of $d$. For odd $D$ the reserved parent is in the intact half opposite $c$. Reach it from a leaf there at distance $D-2$, again starting with a low and a support. Append the hub of $c$, then $c,d$. Both paths have $D+4$ distinct vertices in nondecreasing degree order. This completes the construction.

The [ring checker](rings.py) tests all raises and missing-edge insertions with two and three trees at $k=10,13$. The [slot checker](slots.py) verifies the affine capacity margins and the deletion distances in these two examples.
