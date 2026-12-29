# The density for degree-monotone paths of order eight

Žarko Ranđelović asks for the existence and value of the limiting density in [*On the saturation number for degree-monotone paths*, Problem 15, §5, p. 12](https://arxiv.org/pdf/2612.26514#page=12). Paths are simple and their order counts vertices. Increasing means nondecreasing in the ambient vertex degrees. A graph here is saturated if it has no increasing path of order eight but adding any missing edge creates one, with degrees recomputed. Write \(h(n,8)\) for the minimum size of such a graph of order \(n\).

**Theorem.** The minimum density of a connected ready saturated graph is \(1025/718\), attained on 718 vertices. In particular
\[
                   \boxed{\displaystyle\lim_{n\to\infty}\frac{h(n,8)}n
                                       =\frac{1025}{718}} .
\]

A vertex is **ready** if raising its label alone by one without changing the edges gives an increasing path of order seven ending there or one of order eight anywhere. A graph is ready if every vertex is. The [ready-component formula](../PROOF.md) identifies the limit with the infimum of the densities of connected ready saturated graphs. We evaluate that infimum. We also prove directly, independently of the formula, that
\[
                              h(n,8)=\tfrac{1025}{718}n+O(1).
\]

More precisely, [the padding construction](PADDING.md) and the final lower bound below give
\[
 \left\lceil\frac{1025n}{718}\right\rceil\le h(n,8)
 \le\left\lceil\frac{1025n}{718}\right\rceil+1
\]
for all sufficiently large \(n\). The lower value is attained for at least 476 residue classes modulo 718, including zero. The [equality analysis](EQUALITY.md) gives necessary structural conditions for ready graphs of the extremal density.

The small difference from \(10/7\) is significant. A four-vertex cubic path with a degree-two vertex at each end and four incidences to degree-four vertices suggests \(10/7\) when each degree-two vertex is paired with another and the degree-four vertices are independent. The construction below saves five units of \(7e-10n\) by using adjacent degree-four vertices, degree-five vertices and a second kind of degree-two vertex.

## Construction

All vertices named below are distinct unless the indices identify them. Edges are precisely the ones specified. The two parts meet through the vertices \(Y_0,\ldots,Y_{59}\).

**Twenty groups.** For \(0\le i<20\) join \(w_{i,0}\) and \(w_{i,1}\). Join \(w_{i,j}\) to \(B_{(2i+j)\bmod 8}\) and to \(h_{i,2j},h_{i,2j+1}\), for \(j=0,1\). There are eight vertices \(B\) in total. For \(a=0,1,2\) join \(h_{i,a}\) to \(Y_{3i+a}\) and to \(z_{i,a,0},z_{i,a,1}\). Join \(h_{i,3}\) to \(z_{i,3,b}\) for \(b=0,1,2\). Join \(Y_t\) to \(Y_{t+30}\) for \(0\le t<30\).

List the 180 vertices \(z_{i,a,b}\) in lexicographic order of the triple \((b,a,i)\). Make a cycle on this list in that order and subdivide each cycle edge once by a new vertex \(x\).

**Ten rows.** Use row indices modulo ten. Take the paths
\[
                         r_{i,0},r_{i,1},\ldots,r_{i,5}
\]
and add the edges \(r_{i,0}r_{i+1,5}\). Add hubs \(A_i,D_i\) and vertices \(q_0,\ldots,q_{29}\). Join
\[
\begin{aligned}
 A_i&\ \text{to }r_{i,1},r_{i+1,4},q_{3i},q_{3i+1},\\
 D_i&\ \text{to }r_{i,2},r_{i-3,3},q_{3i+2}.
\end{aligned}
\]
Add the five edges \(D_{2j}D_{2j+1}\) for \(0\le j<5\). Finally, for \(0\le t<60\) add a new vertex \(y_t\) with neighbors \(q_{\lfloor t/2\rfloor},Y_t\).

The graph is connected. The degree classes are as follows.

| Degree | Vertices | Number |
|---|---|---:|
| 2 | \(x,y\) and the two ends of each row | 260 |
| 3 | \(z,Y,q\) and the four interior vertices of each row | 310 |
| 4 | \(w,h,A,D\) | 140 |
| 5 | \(B\) | 8 |

Thus its order and size are 718 and 1025. These are coprime, so no smaller graph can have this density.

For the path bound, a row gives at most two low vertices and four cubic vertices before an \(A\), or at most two low and three cubic vertices before a \(D\) and its mate. An entry through \(q\) uses at most one low vertex and \(q\) before a hub. In a group, entry to \(h_{i,a}\) via \(z\) uses at most two earlier vertices, and entry via \(Y\) at most three. The suffix starting at \(h_{i,a}\) has order at most four. It can use \(w_{i,j}\), possibly the other \(w\), and a final \(h\) or \(B\). Thus the maximum order is at most seven.

### Path witnesses

Write \(\bar t=t+30\pmod{60}\), and call \(h_{i,0},h_{i,1}\) one side of group \(i\), \(h_{i,2},h_{i,3}\) the other. Each side has its \(w\). For an \(h\) joined to \(Y_t\) the sequence
\[
                   y_{\bar t},Y_{\bar t},Y_t,h
\]
has order four. Finish it with the two \(w\)'s of the group, starting on the side of \(h\), and then any \(h'\) on the opposite side or the \(B\) adjacent to the second \(w\). These are seven-vertex paths to all \(h\)'s and \(B\)'s.

In a row write \(a_i,b_i,c_i,d_i\) for the four cubic vertices in order, and call the other low vertex in a matched pair the mate. Starting with the mate of one low end, then that end, then the four cubic vertices gives a six-vertex path to the last cubic vertex. Appending its \(A\) gives seven. Stopping one cubic vertex earlier and appending the corresponding \(D\) gives six, and its matched \(D\) gives seven. Each \(A\) has two such seven-vertex paths disjoint except for their last vertex. Each \(D\) has two such six-vertex paths disjoint except for their last vertex. Indeed the two low pairs used at \(A_i\) are the pairs containing \(r_{i,5}\) and \(r_{i+1,0}\). The ones at \(D_i\) contain \(r_{i,5}\) and \(r_{i-3,0}\). Also the two rows supplying one \(D\) and the two supplying its mate are all distinct.

The following checks take nonedges in the order listed. An internal path of order eight using only the single raise also certifies readiness. For the other vertices we specify seven-vertex ending paths. All appended edges that join the two endpoints use their raised labels.

1. **A vertex \(w\).** Take a seven-vertex path to its \(B\) from another group, then the raised \(w\). There are five possible groups for the path to this \(B\), indexed by a single residue modulo four, and the partner \(Y_{\bar t}\) comes from the group ten away modulo twenty. Thus paths from these five groups can be chosen disjoint outside \(B\). Avoid the group of \(w\) and the second endpoint. That endpoint cannot be the adjacent \(B\).
2. **A vertex \(y_t\).** Start with the other \(y\) at its \(q\), then \(q,y_t,Y_t\). One continuation is the corresponding \(h\), the two \(w\)'s and the final \(B\). Another is \(Y_{\bar t}\), its \(h\) and the two \(w\)'s in the other group. The continuations are disjoint. The two neighbors of \(y_t\) cannot be the other endpoint, and the starting \(y\) still works if raised.
3. **A vertex \(x\).** With cubic neighbors \(z,z'\), start at the other subdivision vertex at \(z\), then take \(z,x,z'\), the \(h\) at \(z'\), the two \(w\)'s and the last \(B\). Either orientation works. The groups of \(z,z'\) are distinct by the cyclic order, so choose a direction avoiding interference. A raised initial subdivision vertex or final \(B\) still works.
4. **A vertex \(v\) of type \(z\) or \(Y\).** Take a seven-vertex path as above to its \(h\) from the opposite side, then \(v\). This avoids any low end of a row. For a remaining second endpoint of degree at least three, one can instead take a six-vertex path to \(h\) starting with \(x,z'\), an opposite \(h'\) adjacent to \(z'\), both \(w\)'s and \(h\). Append \(v\) and the second endpoint. There are two choices of \(h'\) with their own \(z'\)'s. The \(w\) case was handled first, and \(h\) is adjacent to \(v\).
5. **A vertex \(q\), or a row interior \(b_i,c_i\).** Write \(U\) for its hub. Take a seven-vertex path to \(U\) and append the raised vertex. At an \(A\) use the two alternatives above. At a \(D\), the two six-vertex paths to the matched hub followed by \(D\) avoid the vertex being raised, and one avoids the second endpoint unless that endpoint is the matched hub itself. In that case take a six-vertex path to \(D\) using a row avoiding the first endpoint, then both endpoints.
6. **A low row end \(v\).** The six-vertex path through the row from its other low end can be extended to the raised \(v\) for order seven. For a remaining second endpoint outside its cubic row and of degree at least three, append that endpoint. For the nonadjacent cubic end of the same row, take a seven-vertex path from the other row at that cubic end's \(A\), then the raised cubic end. The initial low pair of this alternative avoids \(v\) by the indices of the two inputs at \(A\). For two nonadjacent low row ends \(v,u\), take the mate of \(v\), then \(v,u\), all four cubic vertices from the end at \(u\), and the final \(A\).
7. **A cubic row end.** A seven-vertex path to its \(A\) from the other row followed by this end gives eight. It works for two ends of the same row and for a remaining nonadjacent hub or group peak. For two ends of distinct rows take the original six vertices through the first end, then the second end and its \(A\).
8. **Only \(A,D,h,B\) remain.** Each ends a seven-vertex path, still valid on raising it. For a pair involving \(A\) or \(D\), append the other endpoint to that hub's path. The matched \(D\) is adjacent, so cannot interfere. For \(h,B\) use the path ending at \(h\) first, and for two \(B\)'s use either order. For two \(h\)'s choose an opposite-side starting \(h'\) avoiding the other endpoint. The only potential conflict is within a single group on opposite sides. In that case end the path on the side indexed \(2,3\), since both vertices on side \(0,1\) have \(Y\)-inputs.

These cases prove readiness and saturation.

### Finite verification

An independent finite check is given by [check.py](check.py), using only the Python standard library. Run it with Python 3. It constructs the undirected edge sets above, checks simplicity and connectedness, recomputes the degrees and checks the original maximum order by full path enumeration up to order eight. For each single raise it searches first backwards for a seven-vertex path ending there, then forwards for an eight-vertex path if necessary. For each unordered nonedge it inserts the edge in both adjacency sets and computes the lengths of **all** adjacency sets anew. It tries the stored paths, appending the other endpoint when appropriate, or searches afresh. Every accepted witness is checked vertex by vertex for simplicity, adjacency and nondecreasing modified degrees. A fresh forward search after a change may start at the vertices that can reach a changed endpoint, because a new eight-vertex path must meet one. No requirement that the inserted edge itself be used is imposed.

The check gives 478 seven-vertex ending certificates, 240 additional eight-vertex certificates and 256378 successful insertions. Here are the insertion counts by original endpoint degrees.

| Degrees | 22 | 23 | 24 | 25 | 33 | 34 | 35 | 44 | 45 | 55 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 33660 | 80100 | 36400 | 2080 | 47835 | 43090 | 2480 | 9625 | 1080 | 28 |

For the upper bound at all sufficiently large orders, take copies of this graph together with boundedly many \(K_7\)'s. The two orders are coprime, and \(K_7\) is ready and saturated. A cross-edge uses the readiness certificate at the endpoint of smaller original degree, breaking ties arbitrarily, and extends the ending certificate by the edge if necessary.

## Structure below degree four

We prove the lower bound for a ready saturated graph \(G\). Write \(g(v)\) and \(s(v)\) for the greatest orders of increasing paths ending and starting at \(v\), respectively. A terminal vertex has \(s(v)=1\). A lower input of order \(a\) at \(v\) means an increasing path on \(a\) vertices ending at a neighbor of strictly smaller degree. It can be followed by any increasing path starting at \(v\), since their label ranges are disjoint. A **peak** has no neighbor of strictly greater degree. Raising a peak enables no new step on old edges. Thus \(g(v)=7\) for every peak, and every such path contains all its equal-degree neighbors, since any omitted one could be appended. For nonadjacent peaks of the same degree at least one ends a seven-vertex path avoiding the other. Indeed insertion enables no old step, and the new edge must come last. Its prefix ending at the first endpoint works in the original graph.

We use the following further observation repeatedly. If a vertex \(v\) has exactly one strictly higher neighbor \(u\), then
\[
                          d(u)=d(v)+1,\qquad g(u)\ge6.                 \tag{1}
\]
In the original graph \(g(v)\le6\), since \(u\) could be appended. The only possible new step on raising \(v\) goes from \(u\) to \(v\), and the path then stops. Thus at least six vertices through \(u\) must precede \(v\). Moreover if \(p\ne u\) is a peak of degree \(d(u)\) and \(g(v)\le5\), there is a six-vertex path to \(u\) avoiding \(v,p\). Insert \(vp\). The raised \(p\) can only be last. Use of the new edge requires seven vertices through \(v\), and without the edge a new path must use \(u,v\) at its end. Either way the required prefix exists.

There are no isolated vertices by readiness. A cycle of vertices of degree at most two would be a whole component of order at most seven, impossible by saturation when it has a missing edge and by readiness for a triangle. So the graph on degrees one and two consists of paths. A degree-two vertex with two degree-two neighbors would be a peak whose seven-vertex path must contain both of those neighbors, impossible in a path component. A leaf could be ready only with a degree-two neighbor by (1), but no path of order six can end at such a neighbor since there are no three consecutive degree-two vertices. An edge of two leaves also fails readiness. Hence the minimum degree is two. The vertices of degree two, called **low**, induce disjoint pairs and isolated vertices. By (1) each paired vertex has a cubic neighbor. Here and below **isolated low** means isolated in the low subgraph.

Let \(C\) be the graph induced by the cubic vertices. We adapt the [order-seven cubic argument](../seven/PROOF.md). A component of \(C\) containing a peak is a whole cubic component of \(G\). Here are the details.

* A cubic peak cannot have a neighbor of degree one in \(C\). A seven-vertex path to the peak must include that neighbor, necessarily penultimate with at most two lower predecessors. A cubic nonpeak with two cubic neighbors has one higher neighbor and no lower neighbor. Call it an \(F\)-vertex. If it is adjacent to a peak it must be penultimate on a seven-vertex path to the peak. It has to occur, cannot start the path (reverse the all-cubic path and append its higher neighbor), and has only one cubic neighbor other than the terminal peak.
* If a peak \(v\) touches a cubic nonpeak, follow the resulting chain of \(F\)-vertices. The seven-vertex path to \(v\) read backwards must follow it until leaving the \(F\)-vertices, since it cannot start at any of them or repeat \(v\). If the other end is a peak \(w\), the same argument applies there. Every seven-vertex path to either contains the other, so \(v,w\) are adjacent by the peak test. But the segment \(w,f_1,\ldots,f_t,v\) may now be replaced by \(w,v,f_t,\ldots,f_1\) and the higher neighbor of \(f_1\) appended, a contradiction.
* Otherwise the chain ends at a cubic nonpeak \(z\) with one cubic neighbor. The path to \(v\) can only have low vertices before \(z\), yet must include every cubic neighbor of \(v\). Thus the component is a path of some order \(m\) from \(v\) to \(z\). Start with a low neighbor of \(v\), traverse the path and append a higher neighbor of \(z\), giving \(m\le5\). The seven-vertex path to \(v\) forces \(m=5\) and a paired low neighbor \(x\) at \(z\). Applying the avoidance part of (1) to \(x,z,v\) requires six vertices through \(z\) avoiding \(x,v\), impossible with only four cubic vertices and no low entry.
* A component containing a peak therefore consists entirely of peaks. Each has at least two cubic neighbors. If \(v\) has just two, say \(a,b\), they must be adjacent. Otherwise a seven-vertex path to either avoiding the other must have \(v\) penultimate with at most two lower predecessors. Both \(a,b\) have third cubic neighbors. If \(a\) did not, a path to \(b\) would have to include both \(v,a\), which attach to the rest of \(C\) only at \(b\), giving order at most five. Likewise for \(b\).
* Call the third neighbors \(a',b'\). If they coincide, apply the nonadjacent peak test to \(v,a'\). A path to \(v\) avoiding \(a'\) is trapped at the cubic level in the triangle. One to \(a'\) avoiding \(v\) must contain \(a,b\), which then attach to the rest only at \(a'\). If \(a'\ne b'\), apply the test to \(a,b'\). A path to \(a\) avoiding \(b'\) must include \(v,b\), which then attach only at \(a\). A path to \(b'\) avoiding \(a\) must include \(b\), approachable in \(C\) only through \(v\). In all cases the order is at most five. This excludes degree two in \(C\) and proves the claim.

Whole cubic components have density \(3/2\) and may be set aside. All other components of \(C\) are paths and cycles whose vertices have at least one higher neighbor. By (1), a paired low vertex \(x\) has a cubic neighbor \(v\) with a six-vertex prefix avoiding \(x\). Since at most two low vertices can precede a cubic vertex sequence, \(v\) is an end of a cubic path of order at least four. Starting with the mate and \(x\), traversing the whole path, and appending a higher neighbor gives order at most seven. Hence there are exactly four cubic vertices, and the prefix requires a different low pair at the opposite end. Call these four-vertex cubic paths **rows**. Every row vertex has exactly one higher neighbor, of degree four by (1).

A row end supplies six vertices to its higher neighbor and an interior vertex supplies five. At the higher neighbor of a row end we have \(s=1\), and at that of an interior vertex \(s\le2\). In particular the former has no neighbor of degree at least four. We need one extra fact.

**Two inputs at a row end's hub.** Write the row with its low ends as \(x,a,b,c,d,y\). If \(u\) is the higher neighbor of \(d\), then \(u\) has a seven-vertex path avoiding \(d\). Insert \(xd\), raising both labels. A path using the new edge goes from \(x\) to \(d\), then at most to \(u\). Before \(x\) one can have only its mate or a segment of \(c,b,a\), so this is too short. A new step \(a,x\) without the new edge also stops too early. Thus the new path ends with \(u,d\), and its prefix through \(u\) still works with the original labels. In particular if all cubic neighbors supplying six vertices to \(u\) come from rows, at least two such row ends are needed.

## The accounting

The transfers below are chosen to balance the construction. A degree-four vertex with four lower neighbors can send one quarter of its weight to each of them. A degree-five vertex with five degree-four neighbors can do the same with fifths. The more delicate part is sharing the cost of a low vertex between short cubic components. When a path through that low vertex needs a long continuation on one of two sides, at least one side can support a charge. If the only such side ends at a peak, insertion to the peak gives a contradiction. This lets us divide the cost in the cases where a peak would otherwise be overloaded.

Put \(n=|G|\), \(e=e(G)\). Give each vertex of degree \(d\) initial weight \(12(359d-1025)\), so the total is \(12(718e-1025n)\). We show it is nonnegative. Vertices of degree at least four are **high**. A high vertex of degree \(d\) with \(r\) high neighbors transfers 1233 to each lower neighbor, leaving
\[
                          B=3075(d-4)+1233r.                        \tag{2}
\]
A paired low vertex costs 3684 at its cubic neighbor. An isolated low vertex costs 1842 at each neighbor. Thus a high neighbor of such a vertex still owes \(1842-1233=609\). The cubic balance is
\[
                624+1233h-1842i-3684p,                             \tag{3}
\]
where \(h,i,p\) count high, isolated low and paired low neighbors.

### The cubic balances

On each row the sum of (3) is \(4\cdot1857-2\cdot3684=60\). Let the higher neighbor of each interior vertex pay **401** extra, and refund **431** to the higher neighbor of each end. This balances the row. To see the choice of constants, write \(I\) for the interior payment and \(P\) for the end refund. The row requires \(2P-2I=60\). The matched hubs of the construction have two interior neighbors and one further lower neighbor charged \(P\), so \(2I+P=1233\). This gives \(I=401,\ P=431\). For the rest of the cubic graph define two classes.

* \(Z\) consists of singleton cubic components with two low neighbors and one high neighbor. Each has balance \(-1827\), a cost of \(913.5\) per low incidence.
* \(Y\) consists of the vertices in two-vertex cubic components with one low neighbor at each end. Each vertex has balance \(15\). Its unique higher neighbor receives the 15, used to reduce any charge at that incidence down to a minimum of zero. We may discard any unused part.

All other cubic components can pay \(913.5\) per isolated low incidence after (3). In addition, whenever a vertex in one of these components supplies a six-vertex increasing path ending there, it can refund **1293** to each of its higher neighbors. Here are the details. Outside the rows a singleton with at most one low neighbor has balance at least \(624+2\cdot1233-1842=1248\). On a nonsingleton path the ends have balance 15 or 3090 according as they have a low neighbor or not. Each internal vertex and each cycle vertex has balance 1857. A two-vertex path outside \(Y\) has at least one end with balance 3090. A longer path has at least one internal vertex, enough with the ends to cover both low costs. For the six-vertex refunds, an increasing path ending at a cubic vertex can have at most one low predecessor off the rows. A cubic path or cycle has order at most six by appending a higher neighbor. A path of order five can supply six vertices only at an end. Its three internal vertices alone have \(5571\) units, enough for both low costs and one 1293 refund at each end. An end with two higher neighbors covers the extra refund itself. A path of order six has no low entrance and its ends can each pay two refunds. A cycle of order six has sufficient balance at every vertex. This proves all the stated allocations.

An isolated low vertex \(x\) has at least one cubic neighbor by readiness. If it has a cubic neighbor outside \(Z\cup Y\), the \(913.5\) available there covers any outstanding cost at its other neighbor. Two \(Y\)-neighbors require no payment. This leaves \(Z,Z\), \(Z,Y\), \(Z,\text{high}\) and \(Y,\text{high}\).

### Assigning the remaining costs to high vertices

For \(v\in Z\cup Y\) write \(U(v)\) for its unique high neighbor. By (1) it has degree four and \(g(U(v))\ge6\). For \(v\in Y\) let \(\bar v\) denote its cubic partner.

Upon raising just \(x\) in any remaining case, an increasing path ending at \(x\) has order at most four. A new path of order eight has to enter \(x\) from a cubic neighbor, then leave through the other neighbor. There are at most two vertices through a member of \(Z\) and three through a member of \(Y\) before \(x\).

1. **One high neighbor \(u\).** For \(x\) between \(Z\) and \(u\), necessarily \(s(u)\ge5\). Charge \(215.5\) to the high neighbor of its \(Z\)-vertex and \(609+913.5-215.5=1307\) to \(u\). For \(x\) between \(Y\) and \(u\), necessarily \(s(u)\ge4\), and charge 609 to \(u\).
2. **Two neighbors \(v,v'\) in \(Z\).** The possible high vertices are \(U(v),U(v')\) with \(s\ge4\). Call these candidates, counted as distinct vertices. At least one exists. If there are two, charge \(913.5\) on each side. If just one, charge \(1611.5\) on a candidate side and \(215.5\) on the other.
3. **Neighbors \(v\in Z\) and \(y\in Y\).** The candidates are \(U(v)\) with \(s\ge3\), \(U(y)\) with \(s\ge4\), and \(U(\bar y)\) with \(s\ge3\). At least one exists, since after \(x\) the path can use \(v\), or \(y\), or \(y,\bar y\) before entering the high vertices. Charge \(215.5\) at \(U(v)\) and assign the remaining \(698\) to the candidates. If there are at least two distinct candidates, use any two distinct ones, charging 349 each. Otherwise charge 698 to the only one. Use one qualifying cubic incidence for each assignment.

In cases 2 and 3, **a unique candidate cannot be a peak**. Otherwise insert the edge from \(x\) to that peak. The raised peak can only be last, and the new edge used last gives order at most five. Off the new edge the path still needs the step into \(x\), followed by a continuation through a candidate. Any continuation beginning at the raised peak now has only one vertex. A continuation beginning at a different high vertex could be used with the original high labels, so would imply a second candidate. This proves the assertion even when two of the listed incidences refer to the same high vertex.

Here and below, charges at \(U(v)\) assigned via \(v\) are counted at its incidence with \(v\). The following bounds are per lower neighbor, including the row payments. Refunds at row ends and other long inputs are separate.

| Condition on the high vertex \(u\) | Upper bound per lower neighbor |
|---|---:|
| \(s(u)\le2\) | 431 |
| \(s(u)=3\), peak | 1129 |
| \(s(u)=3\), nonpeak | 1827 |
| \(s(u)\ge4\), peak | 1827 |
| \(s(u)\ge4\), nonpeak | 3223 |

Indeed at a \(Z\)-neighbor there are two incidences. With \(s\le2\) each costs at most \(215.5\). At \(s=3\) the most per incidence is \(215.5+349\) for a peak and \(215.5+698\) otherwise. For \(s\ge4\) the maxima are \(913.5\) and \(1611.5\), respectively. A \(Y\)-neighbor can receive charges from the low neighbors of both cubic partners. At a peak this costs at most \(2\cdot349-15=683\), and otherwise at most \(2\cdot698-15=1381\). A direct low neighbor costs at most 1307 and only if \(s\ge4\).

For \(s(u)\ge3\), every increasing path ending at a positively charged lower neighbor has order **at most three**. Indeed it is low, in \(Z\) or in \(Y\), since row interiors require \(s\le2\). At a peak with \(s\ge3\), a lower neighbor supplying at least three vertices can incur a positive charge only if it belongs to \(Y\). Thus it costs at most **683**. When \(g(u)\le5\), neither \(Z\) nor \(Y\) can occur by (1). These restrictions on the individual costs will be used in addition to the table.

## Paying the high-vertex costs

### Degrees at least five

Only direct low neighbors of a vertex of degree at least five can incur a charge there. We show that each such vertex can also send **1848** to each degree-four neighbor, with the following exception receiving **2688** instead. Call a degree-four vertex special if it has exactly one high neighbor, that neighbor has degree at least five, and its charges at lower neighbors exceed \(1233+1848=3081\).

A special vertex \(w\) has three direct low neighbors and \(s(w)\ge5\). Indeed \(s(w)\le2\) would cost at most \(3\cdot431\). If \(s(w)\ge3\), its unique high neighbor \(u\) has \(s(u)\ge2\), so \(g(w)\le5\) by appending \(u\) and one more vertex. Thus only direct low charges are possible, at most 609 each when \(s(w)=4\) and at most 1307 each otherwise. The claimed three direct low neighbors and \(s(w)\ge5\) follow. By (1) the neighbor \(u\) has degree five with \(g(u)\ge6\). To see that \(u\) is a nonpeak, suppose otherwise. Inserting \(xu\) for one of these low neighbors \(x\) of \(w\) would leave at most \(w,u\) after \(x\), too few. Here \(x\) enters from \(Z\) or \(Y\), and \(u\) is not adjacent to \(x\). As \(s(u)\ge4\) and \(g(u)\ge6\), every strictly higher neighbor of \(u\) is terminal, so \(u\) also has an equal neighbor. In particular \(u\) has at least two neighbors of degree at least five.

Write \(j\) for the number of neighbors of degree at least five and \(t=r-j\) for the number of degree-four neighbors of a vertex of degree \(d\ge5\). For \(d=5\) its budget is \(3075+1233r\). If \(j=0\) there is no charge at low neighbors and no special neighbor, so \(1848r\) is affordable. Otherwise the budget less ordinary transfers and direct charges is at least
\[
          3075+1233r-1848t-1307(5-r)=692r+1848j-3460.                \tag{4}
\]
When \(j=1\) there is no special neighbor and the possible shortfall is at most 920. It requires a charge of 1307, since \(1848(r-1)+609(5-r)\le3075+1233r\) for \(1\le r\le5\). Hence \(s\ge5\). Charge this shortfall to the unique neighbor \(c\) of degree at least five.

If \(c\) has degree five, the sending vertex is a peak. To rule out a peak at \(c\), insert the edge from a low neighbor charged 1307 at the sender to \(c\). The raised \(c\) is last if used and the only continuation from the sender now has at most two vertices including the sender. The new edge used last is also too short. Thus \(c\) has a strictly higher neighbor. The sender's seven-vertex path must pass through \(c\) penultimately, giving \(g(c)\ge6\), so every strictly higher neighbor of \(c\) is terminal. For the sender to have \(s\ge5\), the vertex \(c\) must have yet another degree-five neighbor. Consequently any degree-five recipient of a shortfall has \(j\ge3\).

At \(j=2\) expression (4) covers the extra \(840t\) for special neighbors since \(692r+1848j-3460-840t=1620-148t\ge0\). At \(j\ge3\) it covers both \(840t\) and \(920j\), since \(1620j-148t-3460\ge0\) for \(t\le5-j\).

At \(d\ge6\) no neighbor is special. The vertex can afford \(1848\) per high neighbor if it has no direct charges, since \(3075(d-4)\ge615d\). Otherwise it has an increasing successor, which cannot require a transfer or a shortfall payment because those go only to degree-four or degree-five neighbors. Its total required payments are then at most
\[
             1848(r-1)+1307(d-r)\le3075(d-4)+1233r
\]
for \(d\ge6\). This completes the transfers.

### Degree-four peaks

A degree-four peak has initial high budget \(1233r\). The following list accounts for its costs or assigns them explicitly.

* At \(r=0\) it must have a cubic input of order six. If any such input is outside a row the refund 1293 suffices for the other three lower neighbors, at most 431 each. Otherwise at least two row ends are present by the two-input argument. Their two refunds of 431 suffice for the other two neighbors.
* Let \(r=1\) and call the high neighbor \(w\). If \(w\) is a peak, its path of order seven has to contain the given peak penultimately. There can be no other high vertex on the path, so \(w\) also has \(r=1\). Both have \(s=2\). At a peak \(v\) of this pair, if one lower neighbor incurs no charge the other two cost at most \(2\cdot431\). If all three incur a charge, each must be in \(Z\) or a row interior. A path to \(w\) needs a five-vertex input at \(v\), so there must be a row interior. To see why a second one is necessary, apply the avoidance part of (1) to the first interior, its higher neighbor \(v\) and the peak \(w\). The six-vertex path to \(v\) avoiding the first interior and \(w\) needs a different five-vertex input. Thus the cost is at most \(2\cdot401+431=1233\).
* A peak with \(r=1\) and a nonpeak high neighbor will be called an **end peak**. Its shortfall is assigned to that neighbor. It is at most \(3\cdot1827-1233=4248\), at most \(3\cdot1129-1233=2154\) for \(s\le3\). If a lower neighbor supplies at least three vertices and \(s\ge3\), the bound improves to \(2\cdot1827+683-1233=3104\).
* At \(r=2\) there is a possible shortfall of \(2\cdot1827-2\cdot1233=1188\). Call the peak **short** if its cost exceeds its budget. This requires \(s\ge4\) and two positively charged lower neighbors. If a high neighbor is a nonpeak, assign the shortfall to one such neighbor. Otherwise the two high neighbors \(a,b\) are peaks and must be adjacent, since a path of order seven to one avoiding the other would have to use the short peak penultimately with at most three earlier vertices. Moreover both \(a,b\) have \(r\ge3\). If \(a\) also had \(r=2\), then a path of order seven to \(b\) must include \(a\) and the short peak, which attach at the high level only via \(b\). Hence \(b\) could have no further high neighbor either, giving \(s\le3\) at the short peak. Charge 594 to each of \(a,b\).
* For \(r\ge3\), the surplus is at least \(1233r-1827(4-r)\ge594r\), enough for the preceding payments.

### Degree-four nonpeaks

For such a vertex \(w\) let \(b\ge1\) count its strictly higher neighbors, \(\ell\) its adjacent end peaks and \(t\) all its other degree-four neighbors. Thus \(r=b+\ell+t\). After the transfers its budget is at least
\[
                        3081b+1233(\ell+t).                         \tag{5}
\]
An adjacent end peak needs at most 4248, and any other degree-four neighbor can charge at most 1188 at this stage. The only further payments will be specified explicitly below.

If \(s(w)\le2\), all adjacent end peaks have \(s\le3\). The total
\[
              431(4-r)+2154\ell+1188t\le3081b+1233(\ell+t)
\]
is affordable. Here the difference is \(3512b+476t-490\ell-1724\), nonnegative since \(b\ge1,\ \ell\le3\).

Suppose now \(s(w)\ge3\). First consider \(g(w)=6\), the maximum possible for a nonpeak. Every strictly higher neighbor is terminal. Hence \(t\ge1\), since the end peaks offer no continuation beyond themselves. The upper bound on total costs is
\[
                         3223(4-r)+4248\ell+1188t.                  \tag{6}
\]
Subtracting (6) from (5) gives \(6304b+208\ell+3268t-12892\). This is nonnegative for \(b\ge2\), for \(t\ge3\), and for \(b=1,t=2,\ell=1\). At \(b=1,t=2,\ell=0\) it suffices to exclude a shortfall of 52. Such a shortfall requires both degree-four neighbors to be short peaks and the remaining lower input to be positively charged. If those peaks are nonadjacent, a seven-vertex path to either avoiding the other has to include \(w\) penultimately, with at most three vertices before it. If they are adjacent they have no further high neighbors, giving \(s(w)\le3\), so the lower cost is at most 1827. Both cases suffice.

It remains to handle \(b=t=1,\ 0\le\ell\le2\). Write \(p\) for the one equal neighbor other than end peaks. Every six-vertex path to \(w\) must use \(p\) penultimately. Indeed there is a continuation of order at least three starting at \(w\), necessarily via \(p\) and a further high vertex. A prefix avoiding \(p\) could use only lower vertices and possibly an adjacent end peak before \(w\), so this continuation would extend it to order eight. A path entering \(w\) via an end peak or directly from below cannot have visited \(p\). This proves the assertion. Moreover \(p\) is a nonpeak. Otherwise a seven-vertex path to \(p\) must contain \(w\) penultimately, as the only other equal neighbors of \(w\) are end peaks. This contradicts the assertion. Thus
\[
                             5\le g(p)\le6.                          \tag{7}
\]

Consider \(w\)'s lower charges and end-peak payments together. Call \(w\) **deficient** in this paragraph and the rest of the proof if these costs exceed its budget in this \(g=6,\ s\ge3,\ b=t=1\) case. Its shortfall is bounded as follows.

| \(\ell\) | Budget | Maximum costs | Maximum shortfall |
|---:|---:|---:|---:|
| 0 | 4314 | 6446 | 2132 |
| 1 | 5547 | 7471 | 1924 |
| 2 | 6780 | 8496 | 1716 |

Assign its shortfall to \(p\). We verify the ability to pay, including the case where \(g(p)=6\).

**Two adjacent nonpeaks with six-vertex prefixes.** Suppose \(w\) is deficient and \(g(p)=6\). Each six-vertex path ending at \(p\) contains \(w\), since otherwise we could append \(w\) and a strictly higher neighbor of \(w\). The latter cannot have occurred on the path. Thus \(w\) is penultimate, since its only other equal neighbors are end peaks. We obtain five vertices through \(w\) avoiding \(p\). Every lower position at \(w\) is positively charged. With one such position uncharged the remaining costs are at most 3223 or 4248 for \(\ell=0,1\). Hence a direct lower input cannot supply four vertices before \(w\). The path must come through an end peak \(h\) at \(w\) with a lower input of order at least three. Call such an end peak supplying.

Since an increasing path of order at least three starting at \(w\) goes via \(p\), the supplying peak has \(s(h)=1+s(w)\). Its lower input forces \(s(h)\le4\), so \(s(w)=3\). Each supplying peak needs at most 3104, saving 1144. With \(\ell=1\) the costs are now at most \(3104+1827<5547\). With \(\ell=2\), two supplying peaks would cost only \(6208<6780\). We conclude that \(\ell=2\), exactly one end peak at \(w\) is supplying, and the shortfall is at most
\[
                         3104+4248-6780=572.                        \tag{8}
\]

The vertex \(p\) has no other equal neighbor besides \(w\) and possibly end peaks, since any other such neighbor has a further increasing step to give \(s(w)\ge4\). This step cannot return to \(w\), whose equal neighbors other than \(p\) are end peaks. The higher neighbors of \(p\) are terminal. From \(p\) the path through \(w\) to a higher neighbor of \(w\) is longest, so \(s(p)=3\). Thus \(p\) has \(t=1\), and can receive just this one shortfall.

If \(p\) has at least two higher neighbors, its budget covers 572 in addition to its own costs, as is immediate from (5) with \(t=1,\ b\ge2,\ \ell\le1\) and lower costs at most 1827 each. Otherwise \(b=1\) at \(p\). With no end peak there the surplus is at least \(4314-2\cdot1827=660\). With one end peak we need five vertices through \(p\) avoiding \(w\), from the six-vertex path to \(w\). Either the lower neighbor of \(p\) supplies four and is uncharged, or the end peak is supplying. The cost is at most \(\max(4248,3104+1827)=4931\), leaving at least 616. With two end peaks at \(p\), both must be supplying. At least one is needed to give the five vertices. If there were just one, every seven-vertex path to the sole supplying peak at \(w\) would need the sole supplying peak at \(p\), and conversely. This violates the nonadjacent peak test. Therefore the surplus is at least \(6780-2\cdot3104=572\), precisely enough in (8). In each case \(p\) itself is not deficient, so there is no circular payment.

**All other nonpeaks of degree four.** It remains to consider a vertex \(p\) with \(g(p)\le5,\ s(p)\ge3\), using \(b,\ell,t\) now for its counts. There is no adjacent end peak, since its seven-vertex path would have \(p\) penultimately. Its only possible costs from below are direct low charges of at most 1307 each. Let \(m\le t\) count deficient neighbors assigning their shortfalls here. The total to cover is at most
\[
               2132m+1188(t-m)+1307(4-b-t).                         \tag{9}
\]
For \(b\ge2\), or for \(b=1,\ t\ge1,\ m<t\), the budget (5) suffices. The difference is \(4388b+1352t-944m-5228\). At \(b=1,t=0\), ordinary transfers suffice unless \(p\) is special, when the budget is instead \(1233+2688=3921=3\cdot1307\).

Finally, when \(t=m\ge1\), (7) gives \(g(p)=5\). Thus a strictly higher neighbor offers at most two vertices starting there. Every equal neighbor of \(p\) is a deficient vertex with one terminal higher neighbor and otherwise only end peaks besides \(p\). Hence \(s(p)\le3\), and no direct low cost is incurred. Now \(2132t\le3081b+1233t\) since \(t\le3\). Any vertex receiving a payment request from a deficient neighbor necessarily has \(s\ge3\) by following that neighbor and then its higher neighbor. Thus none of the earlier \(s\le2\) cases was omitted.

The high budgets cover all charged incidences. The tight case in (8) is realized by each six-vertex tree on the \(w,h\) vertices in the construction, with \(3\cdot3104+4248=2\cdot6780\). The [arithmetic check](balances.py) enumerates the finite budget comparisons independently of the graph arguments. Consequently \(12(718e-1025n)\ge0\), as required.

## Direct lower bound for arbitrary saturated graphs

Here we drop the readiness hypothesis. This part uses [Akbar Davoodi, *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1–2.2, pp. 2–3](https://arxiv.org/pdf/2612.23384#page=3). For \(n>7\) there are no isolates and each component meets the vertices of degree at least three. There is at most one leaf, adjacent to the unique maximum if it occurs, and the low vertices induce singletons and pairs.

Fix a maximum \(z\) of degree \(\Delta\). Every vertex of smaller degree not adjacent to \(z\) is ready. Insert the edge to \(z\). If the edge is used, it is last and its prefix certifies readiness. If unused, one can undo the increase of \(z\), since its new label is uniquely largest and every other label is at most \(\Delta\). Unready maximum-degree vertices form a clique by the peak test, which does not require readiness. All peaks below maximum degree are ready.

If \(\Delta=3\), the cubic components containing unready vertices have bounded total order. Indeed the unready cubic vertices form a clique, and a component at a single degree has diameter at most six. The component has maximum degree at most three. Every remaining cubic component is a whole cubic component of \(G\) by the all-peaks part of the cubic argument above. All low vertices must therefore attach to the bounded exceptional component, and there is no leaf. This gives \(e(G)\ge3n/2-O(1)\).

Let \(\Delta\ge4\). For \(\Delta=4,5\) set aside the components in the subgraph on vertices of degree \(\Delta\) containing \(z\) or an unready maximum. These are at most two components of maximum degree at most five and diameter at most six, so their total order is bounded by an absolute constant. For \(\Delta\ge6\) set aside only \(z\). We keep all vertices and edges in the graph, allowing a bounded deficit in the budgets of the vertices set aside.

Use the preceding transfers with the following changes.

1. The cubic peaks are ready. A paired low vertex whose outside neighbor is cubic is ready by nonadjacency to \(z\). One whose outside neighbor is high must be adjacent to \(z\), by (1) for ready vertices. Thus the cubic proof and the forced rows at paired cubic inputs still hold. The mate of a paired input need not itself have a cubic neighbor for these arguments. Charge each paired vertex adjacent to \(z\) directly to \(z\), at an additional cost of \(3684-1233=2451\) after the basic transfer. Charge a leaf there similarly, at cost \(7992-1233=6759\).
2. For an isolated low neighbor of \(z\), charge \(z\) the remaining 609 on its side, plus any outstanding cost at the other neighbor, at most \(913.5\) for a \(Z\)-vertex or 609 for another high vertex. This includes the possibility of two high neighbors. Every other isolated low vertex is ready, so the earlier assignment and unique-candidate test apply. In these tests the relevant high labels need only be at least four.
3. A cubic vertex with just one high neighbor is ready unless that neighbor is \(z\). Thus (1) still applies at all such incidences away from \(z\). At \(z\) the row refund and interior payment can be made just as before, as can the cost assignments via \(Z\) and \(Y\). These payments at \(z\) do not require \(g(z)\ge6\). The bounds on \(s\) from row prefixes hold by path prohibition alone. Likewise a special degree-four vertex is ready unless its unique high neighbor is \(z\). If that neighbor is \(z\), simply pay the special transfer there. Suppose \(\Delta\ge6\). When \(z\) is the unique maximum, \(s(z)=1\), so a degree-four vertex whose unique high neighbor is \(z\) has \(s\le2\) and cannot be special. The cubic cost per incidence at \(z\) in this case is at most 431. When there are several maxima, each degree-three or degree-four vertex whose sole high neighbor is \(z\) is nonadjacent to another maximum, hence ready. This is impossible by (1), since the degree jump to \(z\) is at least two. Consequently no special transfer is needed at \(z\), and there is no charged cubic incidence in this case. Such an incidence would require a row interior or a vertex in \(Z\cup Y\), each having a single high neighbor.

For \(\Delta=4\), no high edge joins a vertex set aside to another degree-four component. For \(\Delta=5\), the same holds in degree five, and all transfers to degree four are made, including any special ones. So for these two values all costs at vertices set aside are bounded in total. For \(\Delta\ge6\), the arguments at degrees four and five are unchanged away from \(z\), including the transfer to a degree-five neighbor with one higher neighbor. Any other maximum has degree at least six, where the budget argument did not use readiness. At \(z\), a payment of 1848 per high neighbor covers all required transfers. An allowance of 2451 per lower neighbor covers every lower cost, including all cubic charges by item 3, except for a possible extra \(6759-2451=4308\) at a leaf. Its remaining budget is at least
\[
       3075(\Delta-4)+1233r-1848r-2451(\Delta-r)-4308
                         =624\Delta+1836r-16608 .
\]
This is bounded below uniformly. Hence \(718e(G)-1025n\ge-O(1)\), proving the claimed asymptotic with bounded additive error.

## Removing the lower additive error for large orders

In fact
\[
                      h(n,8)\ge\left\lceil\frac{1025n}{718}\right\rceil
                               \quad\text{for all sufficiently large }n.       \tag{10}
\]
For \(\Delta\ge27\) this follows from the last displayed budget. For \(\Delta\ge5\) it also follows whenever every vertex of degree at most four is ready. Indeed in the ready proof the only appeal to readiness above degree four was the seven-vertex path to a degree-five peak sending a shortfall in (4). In that case the neighbor \(c\) must be a nonpeak by the insertion test there, regardless of readiness of the sender. Thus \(\Delta>5\), so the sender is ready after all.

This leaves bounded maximum degree at most 26. We may also suppose there are only boundedly many vertices of degree at least five. To see this if \(\Delta\ge5\), choose an unready vertex of degree at most four. Every peak of degree at least five is adjacent to it, by the same insertion argument as for a global maximum. In fact such a peak when raised can only be last if used, and when the edge is unused the peak's raise can be undone. There are at most four such peaks, and every vertex of degree at least five can reach one in at most six strictly increasing steps. Bounded degree now gives the assertion.

In this remaining regime we show \(e\ge10n/7-O(1)\), which is stronger than (10) for large \(n\). We have already handled \(\Delta=3\). For \(\Delta\ge4\) use the same cubic structure but initial weights \(7d-20\), with total \(14e-20n\). Each high vertex transfers two units per lower neighbor, retaining \(5(d-4)+2r\). Paired vertices cost six at their outside neighbors and isolated low vertices cost three per incidence. Hence a cubic vertex retains
\[
                                1+2h-3i-6p.
\]
The rows balance exactly. A \(Z\)-vertex costs three, a \(Y\)-vertex zero, and the other cubic components can pay \(1.5\) per isolated low incidence. Indeed a singleton outside \(Z\) retains at least two, a path end retains zero or five and an internal or cycle vertex retains three. There are no row payments or refunds. Low vertices adjacent to \(z\) and a possible leaf cost only \(O(1)\) altogether, using the same exceptional rules as before.

A low vertex between \(Z\) and a high vertex costs \(2.5\) at that high vertex. One between \(Y\) and a high vertex costs one there. For \(Z,Z\) or \(Z,Y\), distribute three or \(1.5\), respectively, to the earlier candidates. Split equally between two distinct candidates when possible, charging the sole candidate otherwise. A sole candidate is a nonpeak. At a degree-four peak the resulting costs per lower neighbor are zero for \(s\le2\), at most \(1.5\) for \(s=3\) and at most three for \(s\ge4\). Any positive lower charge still requires an input of order at most three.

The number of high nonpeaks is bounded, since every such vertex lies at or next to a vertex of degree at least five. Unready vertices are also bounded in number by the observation at \(z\). All costs incident to these bounded sets or to their high neighbors are bounded. For the remaining degree-four peaks, those with \(r=0,1\) have \(s\le2\) by the same penultimate-vertex argument as before. A shortfall at \(r=2\) requires \(s\ge4\) and two positively charged lower neighbors, so both high neighbors have \(r\ge3\) by the triangle argument for short peaks. Give one unit of the at most two units of shortfall to each of them. Peaks with \(r\ge3\) have at least \(2r-3(4-r)\ge r\) to spare. This proves \(14e-20n\ge-O(1)\) and hence (10). In particular \(h(718m,8)=1025m\) for all sufficiently large \(m\).
