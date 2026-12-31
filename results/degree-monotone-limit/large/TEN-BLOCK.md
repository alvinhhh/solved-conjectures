# A block of density 9710/6707 at order ten

We use finite simple graphs. An increasing path is simple and has nondecreasing ambient degrees. Saturation at order ten means no increasing path on ten vertices, but such a path after the insertion of any missing edge, with degrees updated at both endpoints. Readiness at a vertex means that raising just its degree label by one gives an increasing path on nine vertices ending there or an increasing path on ten vertices anywhere.

**Proposition.** A finite ready saturated graph of density \(9710/6707\) exists, where density means the number of edges divided by the number of vertices.

We use the tree idea of [Trees with equal leaf depths](PROOF.md) and the reduction in [A reduction to repeatable graphs](../PROOF.md). The purpose of the other components is to supply exactly three longer entrances to each of the new trees. The construction uses no asymptotic approximation.

## Blocks and connections

A block is a connected component of vertices of one degree in the construction. We first specify the blocks and how ports between blocks are paired. At this stage the graph on blocks can have parallel edges. Before using it we take a finite cover, preserving every block with its distinguished ports, so the graph on blocks is simple and has girth greater than six. All counts below are before this common multiplication.

Start with 60 **rows**, each a path on six cubic vertices numbered from one end. Each row end has one low neighbor. These 120 low vertices of degree two come in 60 adjacent pairs. Each vertex of a row has one neighbor of degree four. Add 15 cycles of eight cubic vertices, each vertex again with one neighbor of degree four.

The first three kinds of degree-four block are as follows.

* 60 isolated vertices of type \(I\), each joined to two row ends.
* 120 isolated vertices of type \(J\), each joined to one cycle vertex and one row vertex in position 2 or 5.
* 40 stars \(K_{1,3}\), each leaf joined to a row vertex in position 3 or 4. The center will have a hub neighbor.

All row and cycle ports are now used exactly once. At each \(I,J\) and each star leaf attach two new cubic singletons. There are 600 of these **short supports**, each still needing two low neighbors.

Take 400 more degree-four blocks \(D\). Each is a tree with a central edge, two children called parents at each end of that edge, and two leaves at each parent. The six internal vertices will each have a hub neighbor. Select one leaf on one side of the central edge and two distinct leaves on the other. At each selected leaf allocate one cubic neighbor of type \(Y\). Pair up these 1200 vertices \(Y\) to form 600 cubic edges. At every leaf complete the three cubic neighbors by attaching new cubic singletons called **long supports**. There are \(400(24-3)=8400\) long supports.

Insert 1200 isolated lows, each joining one \(Y\) to one short support. Each \(Y\) has one such low and each short support has two. Insert another 8400 isolated lows, each adjacent to two long supports, using each long support twice. These are called mixed and ordinary lows, respectively. All lows have degree two.

Finally add 488 independent hubs of degree five for the \(400\cdot6+40=2440\) ports at the internal vertices of the \(D\)'s and the star centers. Use at least three parents or star centers at each hub, possible since \(400\cdot4+40=1640\ge3\cdot488\). The remaining connections of each prescribed type can be made by arbitrary bijections of ports.

**Separation of blocks.** In the loopless multigraph on blocks replace every block by copies indexed by binary vectors with one coordinate per edge of the multigraph. An edge \(e\) connects each copy at one end to the copy at the other end obtained by toggling coordinate \(e\). A cycle in the new multigraph projects to a closed walk with no immediate reversal, also at its joining point. It must use each edge an even number of times. A closed walk with no immediate reversal contains a cycle, counting parallel pairs as cycles of length two. Thus the new girth is at least twice the old girth. Repeat once, giving girth at least eight. Acyclic graphs require no change. Retain the prescribed internal graph and all individual ports in each block. The resulting finite graph is simple, with all required degrees, and two paths of length at most three from one block to the same other block cannot have distinct simple routes.

The degree counts before lifting are
\[
 (n_2,n_3,n_4,n_5)=(9720,10680,5940,488).
\]
Their sum is \(26828=4\cdot6707\), and their degree sum is \(77680=8\cdot9710\).

## Paths before the changes

Every path visits each degree in one segment, within a single block at that degree. At a row the largest prefix orders at positions 1 through 6 are \(8,7,6,6,7,8\), obtained starting with the low pair at the farther end. At a cycle vertex the order is eight. A support has prefix order two and a \(Y\) has order three, via its partner's low.

An increasing path encountering \(I,J\) can use just that degree-four vertex. In a star at most six vertices precede the star, followed by at most three vertices including a possible hub. At a \(D\) at most three precede the tree, followed by at most six including a possible hub, since to use a hub one must leave at an internal vertex. These bounds and the bounds at smaller degrees exclude order ten.

Call \(I,J\), every star leaf and every \(D\) leaf the **peaks of degree four**. Each has a nine-vertex prefix, as does each hub.

* For \(I\) use either incident row end. For \(J\) use the cycle.
* For a star leaf use the length-six prefix (six vertices) at a different leaf's row neighbor, then that leaf, the center and the target. At the center itself this gives eight.
* For a \(D\) leaf use a selected leaf across the central edge, with its three-vertex prefix via the \(Y\)-pair, then follow the six-vertex diameter. For its parent stop one vertex earlier to get eight. One can also obtain eight at a leaf using any opposite leaf with a long support and its low.
* For a hub use a parent or a star center with its eight-vertex prefix. There are at least three choices in distinct blocks. Their prefixes are disjoint, since each uses a simple route of length at most three in the block graph starting at the hub, with distinct first edges. Hence a prefix to the hub can avoid any one other specified vertex.

## Readiness and insertions

All degrees in the witnesses below incorporate the stated raises. An unchanged prefix keeps its old order when only its final label is raised. Prefixes and suffixes at distinct old degrees are disjoint. Where a degree block is used more than once, the named vertices on the path are distinct.

**Internal vertices.** Raising any internal vertex of \(D\) or a star center permits a nine-vertex prefix to its hub followed by the raised vertex. Choose the prefix to avoid its block and, in an insertion, the other endpoint. There are at least three disjoint choices as above. The other endpoint cannot be its hub. This covers every insertion involving an internal vertex.

**Isolated lows.** At an ordinary low \(x\) with long supports \(z,z'\), use the other low of \(z\), then \(z,x,z'\), then a diameter from the leaf at \(z'\). At a mixed low \(x\) with short support \(z\) and neighbor \(y\) of type \(Y\), use the other low of \(z\), then \(z,x,y\), followed either immediately by a diameter at \(y\)'s leaf or by the partner of \(y\) and a diameter at that partner's leaf. This gives ten or eleven vertices. In both cases the two possible trees are distinct by separation of blocks. In an insertion the other endpoint cannot be a neighbor of \(x\). Choose a route avoiding it in the trees and, if it is the partner of \(y\), use the immediate route. If the first low is also raised, its new label three still works. These witnesses also give single-raise readiness.

**Paired lows.** A paired low \(x\) meets an end of a row \(R\). Starting with the low pair at the other end of \(R\), traverse \(R\) to the neighbor of \(x\), then use the raised \(x\). This gives nine vertices. In an insertion append the other endpoint if outside this prefix. For another paired low \(x'\), the only obstruction is when \(x'\) belongs to the opposite low pair. If \(x'\) touches a different row, interchange roles. Mutual obstruction would make a four-cycle of two row blocks and two low pairs. If \(x'\) touches the opposite end of \(R\), start at the mate of \(x\), use \(x,x'\), traverse all six row vertices from the \(x'\)-end, then append the \(I\) at the other end. If the other endpoint is on \(R\) itself, use the row-vertex witness in the next paragraph.

**Cubic single raises.** A raised row vertex can follow a nine-vertex prefix at its degree-four neighbor avoiding its entire row and both incident low pairs. At \(I\) use the other row, at \(J\) the cycle, and at a star leaf one of the other leaf entrances. Distinct incident row blocks cannot share a low pair by separation. This also handles the deferred insertion with a paired low. A raised cycle vertex follows the eight-vertex prefix at its \(J\) via the row (seven plus one). A raised short support can follow the ordinary nine-vertex prefix at its peak. A raised long support or \(Y\) can follow at least eight vertices at its leaf via an opposite long support. In the cases giving just nine vertices in total, the last vertex is the raised one.

**Cubic insertions still outstanding.** The second endpoint is cubic, a peak of degree four or a hub. It suffices to have eight vertices ending at the first cubic vertex's peak, avoiding both endpoints. Append the raised cubic vertex, then the other endpoint across the new edge. When a cyclic or row prefix used below is longer than needed, keep its last eight vertices.

* With a long support or \(Y\), use any opposite leaf with a long support and a low. There are four opposite leaves and at least two long supports at each, so the other endpoint can be avoided.
* With a short support use the nine-vertex prefix at its peak. At a star there are two other entrances. At \(I\) there are two rows. At \(J\) use the cycle or the eight-vertex route through the row. These choices avoid the other endpoint, which cannot be the incident peak. The same choices give an eight-vertex route for any row or cycle vertex when the other endpoint is a peak or a hub, using an entrance different from the one containing that cubic vertex.
* For two row or cycle vertices at the same degree-four block, if it is a star, use a third leaf entrance avoiding both. If it is \(I\) or \(J\), one of the two vertices has its own eight-vertex prefix from the row end or cycle. Use this prefix ending at that raised vertex, then the other raised vertex, then the common peak. They have label four at the end, and the cubic blocks are distinct.
* For two row or cycle vertices at different degree-four blocks, take for the first an alternate entrance as for its single raise. It fails to avoid the second vertex only if the latter lies in that alternate cubic block. If necessary interchange roles. Failure both ways would give two distinct cubic blocks incident to both degree-four blocks, a forbidden four-cycle.

**Peaks and hubs.** Single raises at these vertices preserve their nine-vertex prefixes. For an insertion between a peak and a hub, or between two hubs, use the nine-vertex prefix at the endpoint of smaller original degree (either in a tie), avoiding the other endpoint, and append that endpoint. For two degree-four peaks in different blocks the ordinary nine-vertex prefix avoids the other. In one star use the third leaf. In one \(D\), for targets on the same side start across the central edge. For opposite targets choose the direction having two selected starting leaves, so that one avoids the other endpoint. This exhausts the missing edges.

Thus the lifted graph is ready and saturated. The reduction to repeatable graphs gives the asserted upper bound on the limit.
