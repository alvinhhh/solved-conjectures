# Necessary structure at equality

Use the notation and charges in [the density proof](PROOF.md). Let \(G\) be ready and saturated with \(718e(G)=1025|G|\). The following restrictions explain the counts in the construction. They do not assert that all assignments of the edges between the parts are saturated.

**Claim.** For an integer \(m\ge0\), the counts of vertices of degrees \(2,3,4,5\) are
\[
                        m(260,310,140,8)
\]
and there are no other degrees. More precisely the following structure is forced.

* The degree-five vertices are independent, each with five degree-four neighbors.
* Among degree-four vertices there are \(20m\) disjoint six-vertex trees consisting of an edge \(wp\) with two end peaks at each of \(w,p\). Each of \(w,p\) also has one degree-five neighbor. In each tree three end peaks see two \(Z\)-vertices and one \(Y\)-vertex each. The fourth sees three \(Z\)-vertices. Of the remaining degree-four vertices, \(10m\) are isolated at that degree and \(10m\) form a matching.
* There are \(10m\) rows. The isolated degree-four vertices see two row ends and two \(Z\)-vertices each. The matched degree-four vertices see two row interiors and one \(Z\)-vertex each.
* There are \(60m\) vertices of \(Y\), in cubic pairs. The \(180m\) vertices of \(Z\) at end peaks are joined to one another via \(180m\) isolated low vertices. Each of the other \(30m\) vertices of \(Z\) is joined to two \(Y\)-vertices via isolated low vertices, one such incidence at each \(Y\)-vertex.

## Proof

All inequalities below are budget comparisons in the density proof. At equality no positive remainder can be discarded. Whole cubic components have strictly larger density. The cubic components outside rows, \(Y\) and \(Z\) all leave positive balance. In particular a three-vertex path with two low neighbors leaves \(1857+2\cdot15-2\cdot913.5=60\), and the longer paths leave positive balance even after the six-vertex refunds. A six-cycle leaves \(1857-1293\) per vertex.

Every degree at least six would leave a strict surplus. Hence degree-five vertices are peaks. At \(j\ge2\) the budget inequalities are strict. For \(j=1\) the unique equal neighbor is another peak. Any direct charge would require an isolated low vertex attached to the first peak and to \(Y\) or \(Z\). Insertion to the second peak would leave a suffix of at most two vertices starting at the first, too short. With no direct charges the budget inequality is strict. Therefore \(j=0\) and equality requires \(r=5\), since \(3075=5\cdot615\).

We examine degree-four nonpeaks. None is special since the degree-five vertices are terminal. The \(s\le2\) inequality is strict. For \(g\le5,\ s\ge3\), the comparison with (9) is strict whenever \(t\ge1\) or \(b\ge2\), using the improved comparison when \(t=m\) in the notation of (9). For \(b=1,t=0\), the only high neighbor is terminal, giving \(s=2\). Thus \(g=6,\ s\ge3\).

Any nonpeak receiving a deficient neighbor's shortfall now belongs to the adjacent six-prefix case of the density proof. There the shortfall is at most 572. All recipient comparisons are strict except \(b=t=1,\ \ell=2\) with two supplying end peaks. For vertices not receiving such a shortfall, the comparison with (6) is strict outside \(b=t=1\), including the sharpened case \(b=1,t=2,\ell=0\). Consequently every degree-four nonpeak has \(b=t=1\), and by (7) its unique equal neighbor other than end peaks is a nonpeak of the same kind. They form pairs \(w,p\). Each has \(s=3\), since from the other the only exits are to a terminal degree-five vertex or end peaks.

Each member of a pair needs a five-vertex prefix avoiding the other. This follows by removing the final vertex of the six-vertex prefix at the other member, forced through the pair edge. With no end peaks the surplus is at least 660. With one end peak either a lower neighbor supplies four vertices and is uncharged, or the end peak is supplying and costs at most 3104. The surplus is then at least 616. Neither amount can be used up, since the other member needs at most 572. Hence both members have two end peaks. Each side has a supplying end peak, and at least one side has two, by the nonadjacent peak test in the proof of (8). The budget for both sides is
\[
                       2\cdot6780=3\cdot3104+4248.
\]
There are exactly three supplying end peaks and each individual cost bound must be attained. An incidence costing 1827 at one of these peaks can only be in \(Z\), and an incidence supplying three vertices and costing 683 can only be in \(Y\). This proves the stated structure of each tree.

No degree-four peak with \(r\ge3\) is possible since \(1233r-1827(4-r)>594r\). A peak with \(r=2\) would now lie on a cycle of such peaks. Both its lower incidences must be charged to use up the budget, since \(1827<2466\), and \(s\ge4\) since \(2\cdot1129<2466\). Its two equal neighbors on the cycle are nonadjacent. A path of order seven to either avoiding the other would have to enter the given peak from a lower input of order at most three and pass immediately to its last vertex. This is impossible.

Thus the other degree-four vertices are isolated or matched at their level. Each isolated one needs two row ends, and equality forces exactly two, with the two other incidences costing 431 each. Each matched one must have exactly two row interiors and one incidence costing 431, by \(2\cdot401+431=1233\) and the two-input requirement. At \(s\le2\) the only incidence costing 431 is a \(Z\)-vertex.

There are no direct low-high edges left. The \(Z\)-vertices at end peaks each cost 1827, requiring both their low neighbors to join them to other \(Z\)-vertices at end peaks. Indeed the \(Z,Y\) rule charges at most \(215.5+349\) per incidence on the peak's \(Z\)-side, and the only candidates with \(s\ge4\) in the \(Z,Z\) rule are end peaks. A \(Z\)-vertex off the trees cannot have a \(Z\)-vertex across a low neighbor, since that would give at most one candidate, necessarily a peak. Thus all its low neighbors join it to \(Y\)-vertices. All \(Y\)-vertices receive the maximum charge 683, requiring both low incidences of each cubic pair to lead to \(Z\).

If there are \(M\) trees, there are \(2M/5\) vertices of degree five, \(3M\) members of \(Y\), \(9M\) members of \(Z\) at end peaks and \(3M/2\) others in \(Z\). For \(R\) rows we need \(R\) isolated and \(R\) matched degree-four vertices. Their \(3R\) neighbors in \(Z\) give \(R=M/2\). As \(R\) is even and \(5\mid M\), write \(M=20m\). Counting the four degrees gives the claimed vector.
