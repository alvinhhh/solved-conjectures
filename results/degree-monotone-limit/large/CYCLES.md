# Cyclic components of the fours

Use finite simple undirected graphs saturated for nondecreasing degree paths on $k\ge9$ vertices. Thus there is no such simple path, but each single nonedge insertion creates one with the updated degrees. Assume every degree-two vertex (low) has two cubic neighbors, every vertex of degree three (support) has two low neighbors and one four, and vertices of degree at least five (hubs) see only fours. Write
\[
 q=k-1,\quad D=k-4,\quad L=\begin{cases}3\cdot2^{a-1}&D=2a,\\2^{a+1}&D=2a+1,\end{cases}
 \qquad t=L-2,\qquad \rho=\frac{60t+95}{41t+70}.
\]
**Claim.** Every cyclic component of the fours contributes strictly positively to the lower bound at density $\rho$ with the hub allocation below. In particular, equality in the restricted graph bound requires that the fours induce a forest.

The comparison is to [Trees with equal leaf depths](PROOF.md). For the problem see Žarko Ranđelović, Problem 15, cited there. The peak tests below also appear in [the large-order bound](LOWER.md). The hub tests and completion of a tree at its center are shared with [the forest case](FOREST.md). We give direct proofs here.

## Accounting with a hub

Assume until the final section that a hub exists. There are no isolates or leaves. Inserting their edge to a hub cannot yield a new long path. The raised hub is terminal, and the other changed label is at most two, with any old neighbor either a four or a leaf. Only the new edge or the edge from a leaf could help, giving at most three vertices in the leaf-pair case and no long prefix into the new edge otherwise.

Let $F$ be a connected component of the graph induced by the fours, containing at least one cycle. Write $n,m$ for its order and size, $E$ for its number of hub incidences, and $Z=4n-2m-E$ for its supports. Use the allocations
\[
 V=n+2Z+E/5,\qquad M=(4n+5Z+E)/2.
\]
Summed over all components, including trees, these majorize the order and give the exact size, since lows and supports are equinumerous and the number of hubs is at most their total degree divided by five. In particular
\[
 J=41M-60V=26E+35m-48n,\qquad
 41(M-\rho V)=J+305V/(41t+70).
\]
A peak is a four without a hub. Put $r=m-n+1$, $B=$ the number of nonpeaks in $F$, $x=E-B$, and $h=\sum_{v\text{ nonpeak}}(3-d_F(v))$. All three of $B,x,h$ are nonnegative. By the degree sum,
\[
 J=61(r-1)+26x+13h-13S,\qquad S=\sum_{v\text{ peak}}(d_F(v)-1).                 \tag{1}
\]

## Paths at peaks

Every peak ends an original $q$-vertex nondecreasing path. Insert its edge to a hub. Only the new edge can enable a new step, necessarily last, and deleting the hub suffices. For two nonadjacent peaks, one ends such a path avoiding the other by inserting their edge, also necessarily last. A path of this order to a peak must include every four-neighbor of the peak by extension. Its segment of fours lies in $F$ and contains at least $q-2=D+1$ vertices. In particular a peak cannot be a cut vertex of $F$.

If the ending peak has a support, reversing the four segment and prepending a low and support gives a path with at most $q$ vertices. Hence the original prefix had exactly two lower vertices, the four segment has $D$ edges, and the first four is also a peak (otherwise append its hub after reversal). In particular the first four has a support. We also use path rotation. If $u$ is a four-neighbor of the final peak but not penultimate, go from $u$ straight to the final peak and reverse the intervening tail. The new end is the old successor of $u$ and is a peak, since otherwise one could append its hub.

A witness means an original nondecreasing path of order $q$ ending at the specified peak. A block here is a maximal 2-connected subgraph containing a cycle. Every peak of degree at least two in $F$ belongs to exactly one block containing all its edges, since it is not a cut vertex. The final portion in this block of any path as above contains all its block neighbors. Indeed a simple path cannot leave and reenter a block because an exterior path between distinct block vertices would enlarge it.

## Cycle blocks and the unicyclic bound

If a block is a cycle and contains a peak, the final portion must run through the whole cycle to include both neighbors. Rotation at the first cycle vertex gives another peak on the cycle. Two peaks on the cycle must be adjacent by the avoidance test. Thus the two ends of the spanning cycle path after and before rotation, which are the two neighbors of its first vertex, are adjacent. This forces a triangle. All three vertices cannot be peaks since the block would then be the entire component, too small. Thus the block is a terminal triangle with two peaks and one attachment vertex. Its contribution to $S$ is two. In particular when all blocks are cycles, $S\le 2r$, so $J\ge35r-61>0$ for $r\ge2$.

Suppose $r=1$. By (1) a negative $J$ requires just such a terminal triangle, $x=0$ and $h\in\{0,1\}$. Write the triangle as $z,u,v$ with $z$ its attachment vertex. It has degree three in $F$ and exactly one hub. Every leaf is a peak since a nonpeak leaf would cost two in $h$. All other vertices outside the triangle are nonpeaks of degree three except for exactly $h$ vertices of degree two.

Delete $zv$ to form a tree $T$. Its leaves are the original leaves and $v$. Distances between leaves represent the longest simple paths between the corresponding ends in $F$, treating either triangle peak as $v$ and always using both triangle peaks when going to the triangle. Every leaf pair therefore has distance at most $D$ by the low and support prefix. Conversely every leaf is at distance $D$ from another leaf. Indeed each corresponding peak has a path of order $q$ from another supported peak as above, and the two triangle peaks alone as endpoints could give at most two edges in $F$. Thus the diameter is $D$ and every leaf is peripheral.

Root at the central vertex for even diameter or root both halves at the endpoints of the central edge for odd diameter. Every leaf has depth $a$ because a fixed diameter has endpoints on opposite sides at depth $a$, so no greater depth is possible and a smaller depth cannot realize distance $D$. Completing to the tree of the comparison construction gives $L$ leaves. The degree-two vertices $u,z$ of $T$ have depths $a-1,a-2$ and lack one child each, losing one and two leaves. This includes $D=5$ with $z$ at a root. Each further degree-two vertex loses at most $2^{a-1}\le L/3$ leaves, even at the root (capacity three at a single center, two in each half otherwise). The missing child subtrees are disjoint. Hence the leaf count $l$ satisfies
\[
 l\ge L-3-hL/3,\qquad B=l-1+h\ge t-2+h(1-L/3),
\]
since $T$ has $l-2$ degree-three vertices and $h+2$ degree-two vertices, of which only $u$ is a peak.

Here $n=2B+2-h$, $E=B$, $V=41B/5+10-5h$, $J=-13(2-h)$. We obtain
\[
 305V\ge 61[41(t-2+h(1-L/3))+50-25h]
    >13(2-h)(41t+70).
\]
For the strict inequality the difference is affine in $t$ with positive slope for either $h$ and positive at $t=6$. This proves $M>\rho V$ even in the exceptional unicyclic cases.

## Blocks with overlapping cycles

For a block $H$ of rank $r_H=|E(H)|-|V(H)|+1\ge2$, write $S_H$ for its part of $S$. We show
\[
                 26 S_H\le122(r_H-1)                         \tag{2}
\]
except for a diamond ($K_4$ minus an edge) with three peaks and one nonpeak of block degree two. All degrees in the block argument are **block degrees**, unless stated otherwise. A branch vertex has degree three or four, and the other vertices have degree two. A degree-three vertex has no exterior edges in $F$ since a fourth edge to another four would make it both a peak and a cut vertex. A degree-four vertex is a peak. A triangle with two degree-two vertices cannot occur, since its third vertex would separate them from the rest of the block.

Say that a neighbor $b$ of a peak $p$ is forced to be a pivot for $p$ if it is never penultimate in a witness for $p$. The following facts control the count.

1. Peaks sharing a degree-two neighbor must be adjacent. A witness to one avoiding the other would have to enter the block at the common neighbor and go straight to the endpoint, missing another required neighbor. Thus if a degree-two neighbor of a peak is not penultimate, its other neighbor is a peak adjacent to the endpoint, by rotation.
2. Two peaks of degree at most three for which the same degree-three vertex $b$ is forced to be a pivot must be adjacent. Otherwise take a witness to one avoiding the other. At $b$ the surviving neighbors other than the endpoint number only one, so $b$ must start the block segment. It has no exterior four-neighbor. But the avoided vertex has a support, so starting instead with a low, support and that avoided vertex before $b$ gives a longer path, impossible. This argument only needs the avoided vertex to have a support.
3. A peak of degree two has at least one branch neighbor by fact 1 applied at its nonpenultimate neighbor. Call it single if it has just one branch neighbor and double if it has two. For a single peak $x$ the branch neighbor $u$ is forced to be a pivot, again by fact 1 and the exclusion of a triangle with two degree-two vertices. If $u$ is a peak, $x$ must be penultimate in every witness to $u$ by the same exclusion. A degree-three vertex sees at most one single peak by fact 2, since two such adjacent neighbors would form the excluded triangle.
4. If a branch peak $u$ sees a degree-two peak $x$, then either $x$ is penultimate or the four segment starts at $x$ and continues to a branch peak $v$ adjacent to $u$. Indeed if $x$ is not penultimate, it must start the block segment and has no exterior neighbor in $F$, and fact 1 applies. Call $x$ paired when its two neighbors are peaks, necessarily adjacent. Thus at most two degree-two peaks can touch $u$, and if two do, at least one is paired. In degree three at most one can touch $u$. Otherwise its witness starts at one, goes next to $v$, and ends via the other. The four segment closes to a cycle of length $D+1$ since $u$ has a support. Both cycle neighbors of every supported cycle vertex must be peaks. To see this, start there after a low and support and traverse the cycle ending at either neighbor. Hence the other neighbor of the penultimate degree-two peak is also a peak, necessarily adjacent to $u$ and therefore equal to $v$. This leaves only four vertices on the cycle.

Here are details for the two configurations where a degree-three peak needs additional weight.

**A degree-three peak $u$ seeing a single peak $x$.** Write $b,c$ for the other neighbors of $u$. Every witness to $x$ includes both $b,c$ since the pivot $u$ must use both other edges unless it starts the four segment, in which case reversal requires both as well. Therefore if $b$ is a peak it must have a witness avoiding $x$ (they are nonadjacent), necessarily ending $c,u,b$. Indeed $u$ must occur and avoiding $x$ leaves just those two edges at $u$. It cannot start the four segment because the omitted $x$ has a support and could precede it along with a low and support.

* Both $b,c$ are branch vertices. To see this, suppose $b$ has degree two. In a witness to $u$ the penultimate vertex is $x$, so by rotation at $b$ its other neighbor is $c$, a peak. The witness to $c$ avoiding $x$ must end $b,u,c$ by the same argument with $b,c$ exchanged. The vertices $b,u$ have no connections in the block after omitting $x$ except to each other and $c$. Thus the block segment can contain no other neighbor of $c$, which has degree at least three.
* If $b$ is a degree-three peak it cannot have a degree-two peak neighbor $y$. Indeed, in the witness to $b$ avoiding $x$ and ending $c,u,b$, this $y$ would not be penultimate. Fact 4 gives a four segment $y,\ldots,c,u,b$ of $D+1$ vertices, since $b$ has a support. Prepend a low and a support at $b$ to the new segment $b,y,\ldots,c,u,x$. Avoidance of $x$ in the witness makes this path simple. Its $D+4=k$ vertices have nondecreasing degrees, a contradiction.
* If $b$ is a degree-four peak, any degree-two peak neighbor of $b$ must be paired by fact 4 applied to the witness ending $c,u,b$.

**A paired peak $x$ between two degree-three peaks $u,v$.** Write $b,c$ for the third neighbors at $u,v$, respectively. If $b=c$, the block is a diamond since $b$ would otherwise be a cut vertex within the block. In this case $b$ cannot be a peak since four fours are too few. Otherwise $b$ is a nonpeak. Indeed a witness to $v$ cannot avoid $b$, since it must contain $u,x$, then attached only at $v$ and with no exterior four-neighbors. A witness to $b$ cannot avoid $v$ either, since it must contain $u$ and can reach it only from $x$ or start there, giving at most three fours. Thus if $b$ were a peak it would see $v$, contrary to $b\ne c$. Now $b$ has degree three. If it had degree two, in a witness to $u$ either rotation at $b$ would force its other neighbor to be $v$ by fact 1, or $b$ would be penultimate. In the latter case fact 4 forces the start $x,v$, giving a cycle of length $D+1$ in which the supported $u$ neighbors the nonpeak $b$, impossible as before. The same applies to $c$.

### Counting in a block

Give each branch vertex $61(d_H-2)$ units, totaling $122(r_H-1)$. A branch peak pays $26(d_H-1)$ for itself, leaving nine at a degree-three peak and 44 at a degree-four peak. A degree-three nonpeak retains 61. We need to pay 26 per degree-two peak.

Charge 26 for a single peak to its unique branch neighbor and 13 for a double peak to each branch neighbor. Exclude the exceptional diamond described above. We transfer funds to cover the charges at degree-three peaks as follows.

* A degree-three peak seeing a single peak receives nine from each of its two other neighbors.
* For a degree-three peak seeing a double peak, let $w$ be the other branch neighbor of the double peak. If $w$ is a nonpeak or has degree four, it sends four to the degree-three peak. In the remaining case the double peak is paired between degree-three peaks, and each of these receives four from its own third neighbor, a degree-three nonpeak.

This suffices at each receiving vertex by fact 4. The senders have the following capacities.

* A degree-three nonpeak pays at most 26 on at most one incident edge (to a single peak), at most 17 on each edge to a double peak, and at most nine on any other edge. Thus the total is at most 60.
* A degree-three peak sending nine has no degree-two peak neighbor by the single-peak analysis. It cannot send twice because the two recipients would both require the sender as pivot, hence be adjacent by fact 2. Yet neither can have a degree-three peak neighbor having a degree-two peak neighbor, by that same analysis.
* At a degree-four peak with no single peak neighbor, each incident edge costs at most nine except for edges to double peaks costing at most 17. With zero or one such edge this costs at most 44. With two such edges, one is paired by fact 4. Its other branch neighbor is adjacent to the sender and cannot require a payment of nine, since a degree-three peak seeing a double peak cannot also see a single peak. The total is at most $34+9=43$. With a single peak neighbor the sender cannot be asked for nine by the single-peak analysis. It has at most one other degree-two peak neighbor by fact 4, so pays at most $26+17=43$.

This proves (2). In the exceptional diamond $S_H=5$ and $r_H=2$.

## Combining blocks

Ranks add over blocks, since bridges contribute zero and gluing at a single vertex adds ranks. The quantity $61r_H-13S_H$ is at least 35 for a cycle block, at least 61 in (2), and 57 for the exceptional diamond. By (1) the presence of at least two blocks, or one satisfying (2), gives $J\ge0$.

The only remaining negative case has just the exceptional diamond, $h=x=0$ and $J=-4$. All nonpeaks have degree three. The diamond has a unique attachment vertex $z$ and a spanning path from $z$ ending at any specified one of the other three vertices. Replace it by one such path. As for the terminal triangle, the resulting tree has diameter $D$ and all leaves peripheral. Indeed a witness between two diamond peaks could only use the four vertices of the block as fours, too few. A path between an exterior leaf and a diamond peak can use the entire block, and any longer route than that in a witness is impossible by the path bound.

Here the tree has exactly three degree-two vertices, all on the terminal three-edge path from $z$ to its new leaf. Completing at the center loses at most seven leaves. For $a\ge3$ the missing subtrees have one, two and four leaves, and for $D=5$ each loss is at most two. Thus $l\ge L-7$, $B=l-1\ge t-6$, $n=2B+3$ and $V=41B/5+11$. We have
\[
 305V\ge 61[41(t-6)+55]>4(41t+70)
\]
for $t\ge6$, as required.

**Conclusion.** In the presence of a hub every cyclic component satisfies $M>\rho V$. The only possible negative values of $J$ are $-26,-13$ at a terminal triangle as the sole block, and $-4$ at the specified diamond as the sole block. These are necessary conditions for a deficit, without an existence assertion. The comparison uses no assumptions on how lows pair supports across components or how hubs are shared.

## Without hubs

Suppose there is no hub but there is a cyclic component of fours. There are at least three fours. Inserting an edge to a nonadjacent four excludes isolates and leaves by the same argument as for a hub. Consequently the allocations above still apply with $E=0$. We show that for any cyclic component $F$ one even has $2m\ge3n$.

Every four is a peak. We still have the avoidance test on two nonadjacent peaks, but no longer assume an individual witness for each peak. Instead, if a four $p$ has a support $s$, then for **every** other four $w$ there is an original nondecreasing path of order at least $q-1$ ending at $p$ and avoiding $w$. Insert $sw$. The raised $w$ is terminal. The only newly possible steps are $s,w$ and $p,s$, since raising $s$ to four preserves the old step into $p$. To get a long path via $s,w$ one must enter $s$ from $p$, as a low has no predecessor. The step $p,s$ can only be followed by $w$ or be final. In either case the required prefix follows. It contains at least $q-3\ge5$ fours.

Use degrees within $F$ for the rest of the proof. Every vertex has degree at least two, since a leaf has a support and cannot attain that prefix avoiding its only neighbor. If a degree-two vertex $x$ has neighbors $u,v$, they must be adjacent by the avoidance test. Otherwise a witness ending at one avoiding the other must contain $x$, allowing just two fours. Neither neighbor can itself have degree two, since then deleting the other traps $x$ in a pair. Each degree-three vertex sees at most one degree-two vertex, and each degree-four vertex at most two. Otherwise all but at most one of its neighbors have degree two. Each such neighbor must also see the same one remaining neighbor, by adjacency and the exclusion of adjacent degree-two vertices. Deleting that remaining neighbor traps each in a star with paths of at most three fours, again impossible.

Finally $u,v$ cannot both have degree three. Let $b$ be the third neighbor of $u$ beside $v,x$. If $b$ misses $v$, a witness to $v$ avoiding $b$ must include $u,x$, attached only through $v$ after omitting $b$. A witness to $b$ avoiding $v$ must include $u$, approachable only from $x$ if it has a four predecessor. Both give at most three fours. Thus $b$ sees $v$, and if $v$ also has degree three, deleting $b$ traps $x$ in a triangle.

In fact whenever a degree-four vertex sees two degree-two vertices, **both** have degree-four opposite neighbors. For if one has opposite neighbor $u$ of degree three, the preceding argument forces the third neighbor $b$ of $u$ to see this same degree-four vertex $v$. Here $b\ne y$, since otherwise $u$ would have two degree-two neighbors, $x$ and $y$, contrary to the degree-three bound above. The four neighbors of $v$ are now $u,x,b$ and the second degree-two vertex $y$. The other neighbor of $y$ must be $b$ since $u$ already sees $x$. Deleting $b$ traps $x$ among $u,v,x,y$, too few fours. We may therefore charge each degree-two vertex to a degree-four neighbor, splitting equally if there are two. No degree-four vertex receives more than one unit. This gives $2m\ge3n$, as claimed, and $J\ge9n/2>0$.

Thus the strict cyclic-component inequality holds also without hubs. Combined with the tree argument of [the forest case](FOREST.md) this gives the restricted graph bound for order at least three. In a graph with a hub its tree accounting applies componentwise. In a graph with no hub but with a cyclic component the same support insertion excludes any tree component, including a singleton. The case without any cyclic component belongs entirely to the forest argument. No unrestricted lower bound is asserted.

The [arithmetic check](cycles.py) tests the margins in the exceptional cases and the transfer bounds.
