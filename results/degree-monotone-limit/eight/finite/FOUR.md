# A gap above the degree-four bound for paths of order eight

Let a finite simple graph have no simple path on eight vertices with nondecreasing degrees. Suppose every missing edge creates such a path when both endpoint degrees are recomputed. Put \(L=7e-10n\), with \(e\) the size and \(n\) the order.

**Claim.** If the maximum degree is four and at least three vertices have degree four, then either \(L=0\) or \(L\ge4\). In particular \(L=2\) is impossible at every order, including \(39,46,\ldots,151\), and the same gap excludes \(L=3\).

The problem is [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). The [finite reduction](PROOF.md) credits [Akbar Davoodi, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3) for low-degree structure. We extend the [order-156 argument](SHARP.md) using the row reductions and local accounting of the [order-eight proof](../PROOF.md).

## Reductions and weights

Count path order in vertices. A peak has no higher neighbor. Write \(g(v),s(v)\) for the greatest nondecreasing path orders ending and starting at \(v\). A lower input of length \(j\) at a high (degree-four) vertex is a nondecreasing path on \(j\) vertices ending at a lower neighbor. It concatenates with any high path starting there, so \(j+s\le7\).

Raising a peak enables no new direction on old edges. If two peaks of equal degree are nonadjacent, one has an original seven-path ending there and avoiding the other, since on insertion the new edge must come last. Every seven-path ending at a peak contains all its equal neighbors by extension. A vertex nonadjacent to a strictly higher peak is ready, meaning that raising its label by one alone gives a seven-path ending there or an eight-path somewhere. Indeed on inserting the edge to the peak, its use must be last, and without it the raise of the peak can be undone.

We recall the local reduction of the finite reduction, sections “Removing the readiness assumption” and “At least three high peaks”. There are no vertices of degree below two. The lows (degree two) induce pairs and singletons. Every cubic has a high neighbor, so the cubic subgraph consists of paths and cycles. The last section gives the argument without an order threshold. All lows miss a maximum and hence are ready.

Each paired low must enter a cubic on its other edge. Readiness requires six vertices ending at that cubic avoiding the low, since the only possible new step comes from that cubic and stops. Thus the cubic path has at least four vertices. Starting with the mate and this low, traversing the path and appending a high bounds it by four. The six vertices require another paired low at the far end, from a different pair. These paths are **rows**. Their ends supply six vertices to their respective highs, their interiors five, and every row cubic has a unique high neighbor. All other lows are isolated in the low subgraph.

Two further insertions will be useful.

1. If a cubic \(v\) has unique high neighbor \(u\) and \(g(v)\le5\), insert \(vb\) for any other high \(b\). The raised \(b\) can only be last. The raised \(v\) can still leave along \(vu\). Without entering from \(u\), a path through \(v\) uses at most \(g(v)\) vertices up to \(v\), followed by \(b\) alone or by at most \(s(u)\) highs via \(u\). Raising \(b\) cannot enable a new direction on an old edge between highs. Both possibilities give at most seven, since a prefix at \(v\) can be concatenated with a high path from \(u\). The only way to get eight is to enter \(v\) from \(u\), requiring an original path of at least six through \(u\) avoiding \(v,b\). In particular if \(ub\) is an edge then \(g(b)=7\).
2. A high \(u\) at a row end \(d\) is isolated among highs and has a seven-path avoiding \(d\) (order-eight proof, “Two inputs at a row end's hub”). In the row \(x,a,b,c,d,y\) with low ends \(x,y\), insert \(xd\). Reaching \(x\) before the new edge gives at most its mate or three cubics before it, and at most \(d,u\) follow. The step \(a,x\) without the new edge stops too soon as well. Thus the new path ends in \(u,d\), and the prefix to \(u\) works with original degrees.

Give each vertex weight \(7d-20\), totaling \(2L\). Each high pays two per lower neighbor, keeping \(2r\) where \(r\) is its high degree. A paired low takes six from its cubic. An isolated low takes three per neighbor, so a direct high incidence still needs one. A cubic with \(h,i,p\) high, isolated low and paired low neighbors respectively has balance
\[
 1+2h-3i-6p .
\]
Rows balance. A singleton with two lows (\(Z\)) needs \(3/2\) per low. A cubic pair with one low at each end (\(Y\)) balances. The other, ordinary, components pay the remaining cost on the opposite side of each incident low, namely \(3/2\) for \(Z\), one for a direct high and zero otherwise. This is affordable. A singleton with one or no low has two or seven units respectively. A path of order \(m\ge2\) has \(3(m-2)\) plus five per end without a low. A cycle has \(3m\).

Here are the remaining charges to highs. A low between two highs cannot be ready. Two \(Y\) sides require no payment. For the other cases raise the intervening low \(x\). Its ending order is at most four. A new eight-path needs an incoming cubic step and must continue through the other side.

* For \(Z\) or \(Y\) opposite a direct high, charge that high \(5/2\) or one respectively via \(x\). Its required \(s\) is at least five or four respectively.
* For two \(Z\)'s charge \(3/2\) at each of their highs, both requiring \(s\ge4\).
* For \(Z\) opposite \(y\in Y\), charge \(3/4\) to each of two distinct qualifying highs via the corresponding cubic. The highs of \(Z,y\) and the partner of \(y\) need \(s\ge3,4,3\) respectively to qualify.

Indeed in the last two cases these are the possible first highs by counting the at most four, or respectively five, four and five, vertices before them. If just one distinct high qualifies, insert its edge to \(x\). Using that edge is too short. Entering the high first gives a high suffix of just one. Any different first high would still qualify in the original labels, a contradiction.

Each lower position at a high thus costs at most three, at most \(3/2\) for \(s=3\), and zero for \(s\le2\). A \(Z\) can be charged via its two lows, a \(Y\) vertex via the two lows of its pair, and a direct charge uses only its own low. Each charged neighbor has original \(g\le3\).

## The high graph when \(2L\le6\)

There is no charge at \(r=0,1\). For \(r=1\) with neighbor \(b\), a seven-path ending at \(b\) would use this vertex penultimately, with no preceding highs. Hence \(b\) would have no other high neighbors and \(s=2\) here. If \(g(b)<7\), test 1 excludes \(Z,Y\) neighbors. A charged direct low \(x\) is also impossible by inserting \(xb\). There are at most four vertices through \(x\), and then at most the two highs. The new edge or a new step into \(x\) is necessary.

**At \(r=2\), the vertex lies on a triangle or is the center of an isolated three-vertex path in the high graph.** If its high neighbors are nonadjacent, an avoiding seven-path to one must contain the vertex penultimately, preceded by five lower vertices. Hence \(s\le2\), so both neighbors are leaves in the high graph. This path component retains eight, since no vertex in it incurs charges by the preceding paragraph and the bound for \(s=2\).

If two vertices of a triangle have \(r=2\) and the third \(b\) has \(r\ge3\), then \(g(b)<7\). A seven-path to \(b\) must contain both others, which attach outside their pair only at \(b\), leaving no room for another high neighbor on the path. Neither of the pair incurs any charge. Test 1 excludes \(Z,Y\), and inserting \(xb\) from a charged direct low gives at most four vertices through \(x\), then at most three highs. The two vertices thus retain eight in total.

A triangle component retains at least one per vertex by \(s=3\). Hence a deficit can occur only at a vertex of high degree two whose neighbors are adjacent and both have high degree at least three. Transfer one from each such neighbor to each deficient vertex. This covers any deficit, of size at most two, and we retain any overpayment. All balances are nonnegative. At \(r=3,4\) the initial balance after charges is at least three, eight respectively, and at most \(r-1\) transfers go out, as every recipient requires another adjacent donor. The retained amounts are thus at least one, five respectively. Neither of the eight-unit cases above can occur when \(2L\le6\).

Assume henceforth \(2L\le6\). A vertex with \(r=4\) must make at least two transfers. The only possible other donor is a single vertex with \(r=3\), by the retained amounts. The former must then retain just five, requiring three transfers. All three recipients would have to meet the latter, in addition to its edge to the first donor. This is impossible.

With \(r\le3\), a vertex of high degree three has at most one neighbor of high degree two. Otherwise the two neighbors of degree two in the high graph must both use the remaining neighbor as second donor vertex (whether or not a transfer was made). This exhausts a diamond component. Each vertex in it starts a four-high path and therefore admits at most three lower vertices before entry. The nonadjacent tips fail the avoidance test since at most three highs remain when one tip is omitted.

Consequently each vertex of high degree three retains at least two. There are at most three such vertices.
* With just one, all its neighbors must have high degree one, already costing six in addition to its own balance.
* With two, each has at most one neighbor of high degree three and at most one of high degree two. Thus two distinct leaves in the high graph cost four in addition to the donors' combined minimum of four.
* With three, each must retain just two and make one transfer. The total number of transfers is even, a contradiction.

Now the high graph consists of isolated vertices, edges and triangles. If a triangle has no incident \(Z\) or \(Y\), it has no charges and costs twelve outright. Otherwise test 1 forces a seven-path at a neighboring high on that triangle. It has at most three high vertices, requiring a lower input of length four. Thus a triangle within budget has an uncharged position and costs at least \(12-5(3/2)=9/2\). There can be only one, and no edge component alongside it.

Only \(Z,Y\) cross-payments are possible on this triangle, since all \(s\le3\). Each such low needs both the high of its \(Z\) and the high of the opposite partner in its \(Y\) pair on the triangle. To charge at least six units requires at least four such lows. They need at least two \(Z\) positions and four distinct \(Y\) positions, since each partner corresponds to just one low at the other end of the pair. This leaves no position for the required four-input. Thus no triangle survives. Each edge component retains four, so at most one exists.

## If the highs have one edge

Call its vertices \(D,D'\). At most two units remain below the highs. The ordinary-component bounds exclude cycles, singletons without lows, paths with a free end (at least \(5-3/2\)), and paths of order at least four outside rows (at least \(6-3\)). Besides rows, \(Y,Z\), only a singleton with one low and a three-cubic path with a low at each end, denoted \(P_3\), remain possible.

A singleton with one low can meet only a \(P_3\) across it. Indeed, starting at the singleton gives at most \(1+1+3+2=7\) through the raised low, since there is no other low there. In reverse order, a cubic side of order at most two gives at most \(3+1+1+2=7\), and a direct high cannot precede the low. None gives seven ending at the low. A \(P_3\) opposite the singleton might give eight in reverse order, but the singleton then retains two and the \(P_3\) retains at least \(3-3/2\) because only its other end can pay anything. So the singleton is impossible.

A low between a \(P_3\) and a direct high has at most four predecessors and two successors. Thus every \(P_3\) must spend at least one of its three units on a \(Z\) side to stay within two. Every \(Z\) must in turn meet two \(P_3\) ends across its lows, as the short-side charges require \(s\ge3\).

Suppose such a \(Z\) exists. At either intervening low \(x\), raising it permits at most five vertices ending there. To reach eight one must use four predecessors from the \(P_3\) side and the \(Z\) then two highs, or two predecessors from the \(Z\) side and the whole \(P_3\) then two highs. The first highs in these two directions must be distinct members of \(\{D,D'\}\). Indeed, if only one is available insert its edge to \(x\). Using the edge gives at most six, and entering this high first cannot supply two highs. Therefore the \(Z\) and the two far ends of the paths opposite its two lows all meet the matched pair. Even if both lows meet one path those far ends are distinct.

Yet each of \(D,D'\) can accept at most one such cubic. For instance at \(D\), test 1 at such a neighbor with \(b=D'\) forces a five-input, necessarily from a row interior. Test 1 again at that interior forces a different five-input, since the first interior must be avoided. These take two of the three lower positions. Thus the three required positions do not exist.

There is now no \(Z\) or \(P_3\). A low between \(Y\) sides likewise requires both far ends to meet distinct members of the matched pair. The only possible eight-path after raising it uses three predecessors, the low, two cubics and two highs. Insertion to a sole possible first high again fails. The two \(Y\)'s cannot be the same pair by simplicity of that path. Each of the four cubic vertices in the two pairs has a low opposite another \(Y\), so applying the far-end requirement at all their lows forces all four to meet the matched pair. The same two-position bound applies by test 1, a contradiction.

Only rows would remain, with no direct lows. With \(R\) rows and \(H\) highs this gives \(4R=4H-2\), impossible.

## If the highs are independent

All high charges vanish. No cycle or singleton without lows fits. A nonrow path of order at least three with a free end retains at least \(3+5-3/2>6\). One with both low ends has order at most five, since \(3(m-2)-3\le6\). Write \(P_m\) for such a nonrow path. A two-cubic path with a free end has exactly one low if it fits.

A low from a cubic side of order at most three to \(Z\) or to a direct high cannot be ready. There are at most four predecessors before the raised low on the longer side. The forward order gives at most \(4+1+1+1=7\), and the reverse gives at most \(2+1+3+1=7\). A direct high only shortens these bounds. For a \(P_4\) opposite a direct high the bound is still \(5+1+1=7\), with at most six ending at the low. Consequently the singleton with one low retains two, the two-cubic path with one free end retains five, and \(P_3,P_4,P_5\) retain at least three, three and six respectively.

If a \(P_5\) occurs it must pay \(3/2\) at both ends and exhaust the budget. Its two opposite sides are in \(Z\), and every \(Z\) must have both incidences opposite this path. Hence there is exactly one \(Z\). No \(Y\) is possible, since it would meet another \(Y\) across a low and \(3+1+2+1=7\) is too short. There are no direct lows. Counting incidences gives \(4H=4R+5+1\), a contradiction.

Without a \(P_5\) there are no direct lows. Only row ends can supply six vertices. A high having any row end must have at least two by test 2. All highs lacking a row end have \(g<7\), so there is at most one by the avoidance test. Hence
\[
  2(H-1)\le 2R, \qquad 4H-4R\le4.
\]
There are at most four cubic-to-high edges outside rows. Each nonrow cubic takes at least one. If any isolated low occurs, raising it gives at most six vertices ending there, since at most one other low and four nonrow cubics precede it. A new eight-path must enter the raised low from a cubic. It can use only one other low, the at most four nonrow cubics, and a single terminal high besides the raised low, at most seven in total. This contradicts readiness. No nonrow components remain, so the balance is zero.

This proves the claim at every order under the stated hypotheses. In fact the number of highs is automatic throughout the requested range. Even without assuming three highs, for maximum degree four the cubic reduction below implies \(N\le4H\) for the number \(N\) of cubics. Summing degree minus two gives
\[
 6H\ge N+2H\ge2(e-n)=(6n+2L)/7 .
\]
Thus for \(L=2\) and \(n\ge39\) there are at least six highs. The argument is confined to maximum degree four.

The optional command `python3 -IBO four_gap.py` checks the numerical bounds for triangles, donors, the two orientations at raised lows, and the two incidence congruences. It does not enumerate graphs or verify the structural implications.

## Details of the low-degree reduction

For completeness here is the local argument, valid with at least one high. Every cubic peak misses a maximum, hence has \(g=7\). An isolated vertex cannot be ready. A cycle of lows is a whole component of order at most seven, impossible by an internal insertion or, for a triangle, readiness. In the remaining paths of lows an interior vertex would be a peak missing a maximum, requiring a seven-path ending there and including both low neighbors. This is impossible since the low part lies on a simple path. A leaf cannot be ready either. If its neighbor is a low, a new step into the leaf stops there with at most a leaf and two lows before it, and otherwise no new step occurs. Hence any leaf must be adjacent to every maximum and cannot precede a low or cubic. This rules out leaves under the main hypothesis and bounds every prefix below degree three by two in the cubic argument even for one maximum.

Suppose some cubic peak \(v\) touches a cubic nonpeak. No neighbor of a cubic peak can have just one cubic neighbor and itself be cubic, since it would have to occur penultimately on the seven-path with at most two predecessors. Thus follow from \(v\) the chain of cubic nonpeaks with two cubic neighbors each. Each has a high neighbor and no low neighbor. Read a seven-path to \(v\) backwards. The first chain vertex must occur, necessarily penultimately, and the path must continue backwards along this chain. It cannot begin in forward order at any such vertex, since reversing an all-cubic seven-path and appending that vertex's high neighbor gives eight. A return to \(v\) is impossible. If the chain ends at another peak, the seven-paths to either peak must contain the other. The avoidance test forces adjacency. Replace the segment from the other peak to \(v\) by their edge followed by the chain in reverse order and append a high, giving eight.

The remaining chain endpoint \(z\) is a cubic nonpeak with one cubic neighbor. Only lows may precede it. All cubic neighbors of \(v\) must occur, so this component is precisely the path from \(v\) to \(z\). Starting with a low of \(v\), traversing the path and appending a high at \(z\) bounds the path order by five. Seven ending at \(v\) forces five and a paired low \(x\) at \(z\). Insert \(xv\). The raised \(v\) is terminal. Besides the new edge the sole new step is \(z,x\), after which only the new edge can follow. Reaching \(x\) via its mate is too short. Thus at least six vertices must end at \(z\) avoiding \(x,v\), impossible with only four cubics and no low entrance.

A component of cubic peaks has minimum internal degree two by the same penultimate argument and the impossibility of a seven-path to a singleton. Suppose \(v\) has two cubic neighbors \(a,b\). They must be adjacent, else an avoiding seven-path to one would require \(v\) penultimately after five lower vertices. Both have third cubic neighbors, since otherwise a seven-path to one would be trapped in the triangle by the obligation to use both others. Write these third neighbors as \(a',b'\). If they coincide, test \(v,a'\). Avoiding \(a'\) confines a path to \(v\) to the triangle at the cubic level. Avoiding \(v\) forces a path to \(a'\) to include \(a,b\), joined outside their pair only to \(a'\) after deletion of \(v\). If distinct, test \(a,b'\). To reach \(a\) avoiding \(b'\) requires \(v,b\), joined outside their pair only to \(a\) after deletion of \(b'\). To reach \(b'\) avoiding \(a\) requires \(b\), approachable at the cubic level only via \(v\), which has no further available cubic neighbor. Each bound is at most three cubics plus two lows.

A remaining component of cubic peaks is a whole cubic component. A longest path has order seven. Its component has more vertices by internal saturation, since a complete cubic component has order four. Its ends have no outside neighbors and cannot be adjacent, else the resulting cycle extends to a longer path by connectivity. Their four extra edges consume four distinct internal free incidences. The last free incidence must lead outside, giving the unique crossing edge. From its internal attachment take four vertices along the path in the longer direction. From its external attachment greedily take four vertices outside, possible since it has two outside neighbors and each subsequent vertex has all three neighbors outside. Joining gives eight. This excludes all cubic peaks and completes the reduction.
