# Small excess and the exceptional orders 29 and 39

We use the cubic components and weights of the [density argument](../seven/PROOF.md). The estimates below extend the [earlier proof for total weight at most 22](../seven/GAP.md) to total weight at most 34.

**Proposition.** Let \(G\) be saturated for paths of order seven, with minimum degree at least two and all its low and cubic vertices ready. Assume the low vertices induce isolated vertices and pairs. Suppose also that the cubic components have the structure of the density argument, in particular no cubic peak. Write \(g=23e-32n\). Then
\[
 \begin{split}
 &g\ge0,\qquad g\notin\{1,2,3,4,5,8,10,11\},\\
 &g=15\quad\Longrightarrow\quad n\ne29,\\
 &g=17\quad\Longrightarrow\quad n\ge62 .
 \end{split}
\]
The [finite reduction](REDUCTION.md) supplies the hypotheses for \(n\ge23,\ g\le11\), and also for \((n,g)=(29,15),(39,17)\). For \(g=17\) this order bound is attained.

## Accounting and two path tests

Assume \(g\le17\). High means degree at least four, low means degree two, and a peak has no strictly higher neighbor. The paired low vertices occur at the ends of three-vertex cubic paths called rows. Each vertex on a row has one high neighbor. Other cubic components have no paired low neighbors. They are paths (possibly singletons) or cycles. A path ending at a cubic vertex has order at most five, since a high neighbor can be appended. Readiness therefore requires a degree-four neighbor. For two nonadjacent peaks of the same degree, at least one must end a path of order six avoiding the other. Inserting their edge can only produce a new path ending with that edge, since raising a peak enables no new step on old edges. Write \(Z\) for the cubic vertices isolated in the cubic subgraph and having two low neighbors. By readiness each member of \(Z\) has a single high neighbor of degree four, which must end an increasing path of order five avoiding that cubic vertex.

We will use the following insertion test. Suppose a cubic vertex \(v\) has just one high neighbor \(u\), and \(w\) is a degree-four peak adjacent to \(u\). Then there is an increasing path of order five ending at \(u\) and avoiding \(v,w\). Indeed, insert \(vw\). The raised \(w\) is terminal and enables no new step on old edges. A path using the new edge needs six vertices through the raised \(v\), so it must enter from \(u\). A new path avoiding the edge likewise requires the step \(u,v\), after which it stops. In either case take the last five vertices through \(u\).

We recall the accounting explicitly to separate it from the order thresholds in the earlier proofs. Start with total weight
\[
              2g=\sum_{v\in V(G)}(23d(v)-64).
\]
Charge 18 for each paired low vertex to its cubic neighbor, and 9 per incidence for an isolated low vertex to its two neighbors. At a high vertex of degree \(d\) with \(r\) high neighbors, reserve 7 per lower neighbor. Send this amount to a cubic neighbor, or put it toward the 9 owed for a low incidence, leaving a cost of 2. This leaves the high budget \(23d-64-7(d-r)=16(d-4)+7r\). At each isolated low incidence a cubic vertex outside \(Z\) makes available 3 of its weight, and a vertex in \(Z\) needs 3. This gives the following accounts.

* A row contributes zero in total. Outside rows and \(Z\), an internal vertex with two cubic neighbors contributes 12. An endpoint with one cubic neighbor contributes 0 if its remaining neighbors are a high and a low vertex (type \(U\)), or 19 if both are high. An isolated cubic vertex outside \(Z\) contributes 7 with two high neighbors (type \(X\)), or 26 with three.
* An isolated low vertex joining two cubic vertices outside \(Z\) leaves 6. One joining a cubic vertex outside \(Z\) to a high vertex leaves 1. A link from a cubic vertex outside \(Z\) to \(Z\) leaves zero. Two high neighbors are impossible by readiness.
* A high vertex of degree \(d\) with \(r\) high neighbors starts with \(16(d-4)+7r\). It can pay 5 per adjacent low vertex joining it to \(Z\) only if an increasing path of order at least four starts there. Its payment via any adjacent member of \(Z\) is at most 6 for a peak and 12 for a nonpeak, and requires a starting path of order at least three. Such payments are made only for low vertices joining two members of \(Z\). When all high vertices are peaks, both sides of any such link must allow the starting path, and each side pays exactly 3.
* Send 10 from each vertex of degree at least five to each degree-four neighbor. Every degree-four nonpeak pays the actual shortfall, at most 11, of each adjacent degree-four peak with just one high neighbor. These are the transfer conventions of the preceding proofs.

To justify the high costs, a raised low vertex linked to \(Z\) has at most two predecessors through that side. Thus a \(Z\)-to-high link needs a high suffix of order four and costs \(3+2=5\) there. For a \(Z\)-to-\(Z\) link, at least one side must have a high suffix of order three, since one can take at most two predecessors, the raised low vertex, and the opposite cubic vertex before entering the high vertices. If both sides have such a suffix charge 3 each. Otherwise the only qualifying side must have a nonpeak as high neighbor, and it pays all 6. Indeed insertion from the low vertex to such a high neighbor if it were a peak cuts off that side's continuation, and the new edge itself can only be last and is too short. This proves the asserted costs.

We verify nonnegativity before using the total. At degree at least five the first estimate in the next section suffices when there is a neighbor of degree at least five. Otherwise there is no cost for low neighbors, and the remainder is at least \(16(d-4)-3d\ge1\). A degree-four peak with \(r\ge2\) has at least \(7r-6(4-r)\ge0\), and for \(r=0\) there is no cost. When \(r=1\) and its only high neighbor is a nonpeak, the shortfall is at most \(18-7=11\). When that neighbor is also a peak there is no cost. To see this let the two peaks be \(u,w\) with \(u\) having only \(w\) as high neighbor. If \(w\) ends an increasing path of order six, that path must contain \(u\), necessarily penultimate, since an omitted same-degree neighbor could be appended. Thus no other high vertex occurs and \(w\) has no other high neighbor. If \(w\) lacks such a path, no member of \(Z\) can meet \(u\) by the insertion test, since the resulting five vertices to \(u\) would extend to \(w\). For a low link from \(Z\) to \(u\), insert from that low vertex to \(w\). The new edge must be last and is too short, and the only new step off it leads from \(Z\) into the low vertex, followed at most by \(u,w\). This too is impossible.

A degree-four nonpeak with \(r\) high neighbors, of which \(t\) are peaks with a single high neighbor, has at least \(7r+10\) after receipts. If \(t\le r-2\), this covers \(11t+12(4-r)\). If \(t=r-1>0\), the peak path used below gives five vertices to the nonpeak, leaving no continuation past its one strictly higher neighbor. It can pay only the \(t\) shortfalls, with \(11t\le7r+10\). If \(r=1\), either a neighbor in \(Z\) forces the same five-vertex prefix and no cost, or the costs are at most \(5\cdot3\). Thus all remainders are nonnegative. In particular \(g\ge0\).

## Excluding degrees above four

For a vertex of degree \(d\ge5\) let \(a\) count its degree-four neighbors, and \(b\) its neighbors of degree at least five. For \(b\ge1\) the remainder is at least
\[
 16(d-4)+7(a+b)-10a-5(d-a-b)\ge12b-9.
\]
There is no four-vertex path in the graph induced by degrees at least five, since its vertices would retain at least \(3+15+15+3=36\). No such vertex therefore pays anything for low neighbors. Its remainder is exactly \(16(d-4)-3a+7b\ge1+10b\). Two edges induced by these vertices would cost at least \(3+40=43\), so there is at most one.

Assume a degree above four occurs. Every degree-four peak is ready, by nonadjacency to a larger peak. We show that the degree-four nonpeaks collectively retain **at least seven units per incidence with a strictly higher neighbor**. Let \(r\) be the number of high neighbors at such a nonpeak, \(k\ge1\) its strictly higher neighbors, and \(t\) its degree-four peak neighbors having just one high neighbor. Its initial budget after receipts is \(7r+10k\).

* When \(r=k\), at most three vertices can be used on a path starting there, so there is no payment at low neighbors. If it sees a member of \(Z\), the five-vertex prefix from readiness precludes two further vertices of strictly higher degree than four. Thus no payment via \(Z\) occurs either.
* If \(t=r-1>0\), the six-vertex path to one of these peaks must use the nonpeak penultimately. The resulting five-vertex prefix rules out a continuation from its strictly higher neighbor. The other high neighbors are terminal after the first step. Only the \(t\) shortfalls can cost anything, giving at least \(7r+10-11(r-1)\), sufficient for \(r=2,3\). For \(r=4\) this estimate gives 5. But that same prefix must reach the nonpeak from another of the three peak neighbors. Before that neighbor there must be three lower vertices, so it sees a cubic vertex outside \(Z\), decreasing its maximum shortfall by at least 6.
* For \(r\ge3,\ t\le r-2\) the bound \(7r+10k-11t-12(4-r)\ge7k\) suffices. For \(r=2,k=1,t=0\), the same conclusion follows if one lower neighbor is outside \(Z\), since it then costs at most 5.

The only possible deficit is at a vertex \(w\) with two neighbors in \(Z\), one strictly higher neighbor and one degree-four neighbor \(p\). There is **no** five-vertex path ending at \(p\). One avoiding \(w\) would extend through \(w\) and its higher neighbor to order seven. One using \(w\) must have it penultimate, with at most two lower predecessors. Thus \(p\) is not a peak, has no neighbor in \(Z\), and has no neighboring degree-four peak with just one high neighbor (such a peak needs a six-vertex path via \(p\)). At \(p\) we have \(r\ge2\), so it retains at least
\[
                 7r+10k-5(4-r)\ge7r.
\]
This covers seven units for each of its strictly higher neighbors and for every such \(w\) adjacent to it, without double counting. This proves the collective bound.

An edge between degrees at least five now costs at least \(2(16+7)>34\), since the contribution at each endpoint together with its allocated receipts is \(16(d-4)+4a+7b\). Thus \(b=0\) throughout. At any vertex of degree \(d\ge5\) its remaining \(d-a\) lower incidences each account for at least 7 units outside those already counted.

* Each adjacent cubic vertex has a degree-four neighbor too, so has adjusted charge at least 7 with two high neighbors, or 26 with three.
* For an adjacent low vertex, its other neighbor must be cubic. Since the degree-\(d\) vertex has no upward continuation, readiness of the low vertex demands a prefix of at least five through its cubic neighbor. Its cubic path has at least four vertices, as there are no paired neighbors there, and at most four by traversing it from the low vertex and appending a high neighbor. The two internal vertices contribute 24 for at most two such incidences, separately from the cubic charges just counted.

This gives at least
\[
             16(d-4)+4a+7(d-a)\ge20d-64\ge36,
\]
a contradiction.

## The graph of the high vertices

All high vertices now have degree four and are peaks. Write \(r\) for degree in their induced graph. At \(r=1\) the remainder is 7, including when the neighbor is a deficient peak as in the density proof. The minimum remainders for \(r=2,3,4\) are respectively 2, 15 and 28, from \(7r-6(4-r)\). In particular \(r=4\) is impossible since the four neighbors each retain at least two more.

A degree-one end \(u\) whose high neighbor \(w\) has \(r\ge2\) accounts for another \(3\cdot7/2\) units in adjusted cubic contributions. Indeed, no cubic neighbor can have just one high neighbor. The insertion test would give five vertices to \(u\) avoiding \(w\), and appending \(w\) then another of its high neighbors gives seven. Each adjacent cubic vertex thus contributes at least \(7/2\) per high incidence. For a low neighbor \(x\) insert \(xw\). At least four vertices must precede \(x\), since the only possible continuation uses at most \(u,w\) and raising the peak enables no other new step. The cubic path at the other neighbor of \(x\) must therefore have at least three vertices. An internal cubic vertex supplies 12 for at most two such end incidences, disjoint from the previous contributions. This count can be used simultaneously at all such ends.

Consequently no path on at least three high vertices occurs as a component, since its ends alone account for \(14+21>34\). A component with just one vertex of degree three needs at least one end by parity, and its other two or more vertices give a total of at least \(15+7+21/2+2+2>34\). If a component has at least two vertices of degree three, it must have exactly the degrees \(3,3,2,2\) to fit the budget. Every lower neighbor must belong to \(Z\) to attain the required full payments. But the two nonadjacent vertices of induced degree two fail the nonadjacent peak test. Avoiding one leaves at most three high and two lower vertices on a path to the other.

A cycle on \(m\ge4\) high vertices has the same obstruction. Any lower prefix has order at most \(6-m\) since it could be followed by the whole cycle. Avoiding a specified cycle vertex therefore precludes an order-six path to any other, contrary to the test for nonadjacent peaks.

### The triangle

On a high triangle no charge is made for an adjacent low vertex, since only three high vertices are available. Call a lower neighbor a supplier if an increasing prefix of order three, all below degree four, ends there. No longer lower prefix is possible at the triangle. If a triangle vertex sees a cubic vertex with just one high neighbor, **both other triangle vertices need suppliers**. Indeed, apply the insertion test avoiding either other triangle vertex. A five-vertex path to the first avoiding the second must start with three lower vertices and then use the third and first triangle vertices.

Let \(z\) count incidences from the triangle to \(Z\). If just one triangle vertex sees \(Z\), then \(z\le2\). If at least two do, every triangle vertex needs a supplier, which lies outside \(Z\), so \(z\le3\). The triangle retains at least \(42-6z\ge24\). Thus it would be the only nontrivial high component, and \(z\) is 2 or 3. At most ten units remain outside this lower bound, ruling out internal cubic vertices outside rows and endpoints with two high neighbors. Rows cannot meet the triangle, since even their middles can end lower prefixes of order four. Hence the only possible suppliers are ends of two-vertex cubic paths of type \(U,U\). Each of these has just one high neighbor, so applying the supplier rule again shows that every triangle vertex has a supplier. In particular at least two such paths exist.

A path of type \(U,U\) cannot have its two ends attached to distinct triangle vertices. If they attach at \(h,h'\), insert from the first end to the third triangle vertex. The required supplier at \(h'\) must avoid the first end, so cannot be its partner on this path. Reversing the roles, both \(h,h'\) need at least two suppliers each. Together with the third supplier and \(z\ge2\) this exceeds the six lower incidences.

Nor can a low neighbor \(x\) of a vertex \(u\) on a path \(u,u'\) of type \(U,U\) join it to a member \(v\in Z\) whose high neighbor is off the triangle. Suppose it does. Write \(h,h'\) for the high neighbors of \(u,u'\). Insert \(xh\). Through \(x,v\) there are at most \(3+1+1+1=6\) vertices. The new edge can only be last and at most three vertices can precede \(x\). Through \(x,u\) there are at most two predecessors, so a path of order seven must use \(u,u'\) followed by at least two high vertices. Thus \(h'\) is on the triangle and differs from the terminal raised \(h\). Inserting \(xh'\) instead, the route via \(u,u',h'\) now has at most six vertices. The path must leave \(u\) directly to three high vertices. Thus \(h\) also lies on the triangle, which was just excluded.

There are at least four low incidences at ends of paths of type \(U,U\). Each accounts for at least three additional units over \(42-6z\), except possibly for links to a high vertex. Indeed a low link to a cubic vertex outside \(Z\) leaves six for its two incidences, and a link to a member of \(Z\) attached to the triangle saves three from what was allowed in \(6z\). A link to a high vertex leaves one unit and must go to the triangle by readiness, since at most three vertices can precede the raised low vertex. There are at most \(6-3-z=3-z\) such links. The total is therefore at least
\[
              42-6z+12-2(3-z)\ge36.
\]
This excludes the triangle.

## The remaining integer possibilities

There are now only isolated high vertices and \(J\le2\) disjoint high edges, contributing \(14J\). No low vertex can join two members of \(Z\), or one of them to a high vertex. Off the rows let \(a\) count internal cubic vertices, \(t\) endpoints with two high neighbors, \(y\) members of \(X\), and \(i\) isolated cubic vertices with three high neighbors. Let \(m\) count low links between two cubic vertices outside \(Z\), and \(l\) low links to a high vertex. Then
\[
             2g=14J+12a+19t+7y+26i+6m+l.                       \tag{1}
\]
Two easy restrictions suffice.
\[
             y\le m,\qquad
             l\le\begin{cases}2\lfloor a/2\rfloor&J=0,\\
                                2a&J>0.
                  \end{cases}                                  \tag{2}
\]
Indeed the low neighbor of a member of \(X\) cannot link it to a high vertex or an isolated cubic vertex. Even with two high vertices available, a route between two isolated cubic vertices has at most \(2+1+3=6\) vertices. Thus each member of \(X\) uses a distinct link counted by \(m\). For a low neighbor of a high vertex, a prefix through the other neighbor must contain at least five vertices if \(J=0\), and at least four otherwise. This requires a cubic path with at least two internal vertices in the first case or one in the second, and there are only two ends per path.

For \(g\in\{1,2,3,4,5,8,10,11,15,17\}\) the complete solutions of (1)–(2) in nonnegative integers are

| \(g\) | \(J\) | \(a\) | \(t\) | \(y\) | \(i\) | \(m\) | \(l\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| 10 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| 15 | 0 | 0 | 0 | 0 | 0 | 5 | 0 |
| 15 | 0 | 1 | 0 | 0 | 0 | 3 | 0 |
| 15 | 0 | 2 | 0 | 0 | 0 | 1 | 0 |
| 17 | 1 | 1 | 0 | 0 | 0 | 1 | 2 |
| 17 | 2 | 0 | 0 | 0 | 0 | 1 | 0 |

This is a bounded integer check. Take \(0\le J,a\le2\), \(0\le t,i\le1\), \(0\le y\le4\), \(y\le m\le5\), and solve (1) for \(l\), keeping only values allowed by (2). [check.py](check.py) includes this calculation.

### Excess 15 at order 29

Suppose \(n=29,\ g=15\), so \(e=41\). In the three relevant lines all hubs are independent of degree four. Each cubic vertex sees just one hub and each hub sees four cubic vertices. Let \(N\) count cubic vertices and \(H\) count hubs. Thus \(N=4H\) and \(N+2H=2(e-n)=24\), giving four hubs, sixteen cubic vertices and nine low vertices. Besides rows the cubic components are paths and members of \(Z\), as a cycle needs at least three internal vertices. Let \(s\) count rows. Each member of \(Z\) uses two low vertices, each linking it to an end of a cubic path of order at least three. Indeed at the isolated cubic side at most two vertices are available in either direction, and at an end of a two-vertex path at most three are available, making the raised low vertex too short of both readiness tests. Consequently
\[
                9=2s+2|Z|+m,\qquad s+|Z|=2+a .
\]

There is no four-vertex cubic path. Otherwise \(a=2,m=1\), and it is the only nonrow path that can supply neighbors for \(Z\) via low links. If there is a member of \(Z\), it uses both ends, forcing the sole link counted by \(m\) to join the two ends of a single two-vertex path. If there is none, the four-vertex path is the only nonrow path and the sole link joins its ends. In either case raising that low vertex gives a cycle of order at most five followed by at most one hub, insufficient for readiness.

Hence each hub ending a path of order six must get its last step from a row end. In fact it must see ends from at least **two distinct rows**. To see this, let \(v\) be any cubic vertex of a row joined to a hub \(D\), and insert from \(v\) to a nonadjacent low vertex \(x\) in its row. The raised \(v\) blocks the route along that row into \(x\). At most two vertices precede \(x\) on a path using the new edge, and only \(D\) can follow \(v\). Off the edge a new step into \(x\) stops there and is too short. Thus the path must end with \(D,v\), with a six-vertex prefix to \(D\) avoiding \(v\). That prefix is increasing in the original graph too, since a new step into \(x\) would have to stop there. In particular no hub lacking a six-vertex path can meet a row. When \(v\) is a row end, the prefix to \(D\) must use a different row.

There is no hub \(D\) lacking such a path. For any neighbor \(v\) of this hub, readiness after raising \(v\) requires a five-vertex prefix to \(D\) avoiding \(v\). This prefix must come through all three vertices of a nonrow three-vertex cubic path, since \(D\) has no high or row neighbors. Taking \(v\) itself to be the supplying end forces a second such path. There can be just two since \(a\le2\). Now insert between supplying ends, one from each path. The raised ends and \(D\) form a terminal triangle of label four, into which at most three lower vertices can enter. Both three-vertex paths have lost an end and the other neighbors of \(D\) are outside rows. No new path reaches order seven, a contradiction.

The four hubs therefore need at least eight row ends. This gives \(s\ge4\), so \(s+|Z|=2+a\) forces \(s=4,a=2,|Z|=0\). But the two nonrow three-vertex paths would need six cubic vertices in addition to the twelve on rows, exceeding sixteen. This excludes the proposed order.

### Excesses 3, 10 and 17

If \(J=2\), each end of a high edge has three cubic neighbors, all with just one high neighbor. Applying the insertion test at each such neighbor against the opposite high endpoint requires at least two distinct neighbors each supplying a lower prefix of order four. The only possibilities are row middles, since among the other components there are only paths of type \(U,U\) and members of \(Z\), and row ends would give a forbidden path through both high vertices. Thus at least eight rows occur. Their 40 vertices together with four high vertices give \(n\ge44\), hence \(n\ge62\) since \(n\equiv5g\equiv16\pmod{23}\).

In the three other lines of this subsection, only the line with \(a=1\) contains a nonrow cubic path of order three. Its two ends must use the two low links to high vertices, since only a path with an internal vertex can support such a link. The remaining parts are paths of type \(U,U\) and members of \(Z\). Suppose \(v\in Z\). Each of its two low neighbors \(x\) must lead to an end \(u\) of such a two-vertex path \(u,u'\). Let \(H,D\) be the high neighbors of \(v,u'\). Insert \(xH\). There are at most three vertices before \(x\), so the new edge itself is too short, as is the route through \(v\) and the raised \(H\). The route through \(u,u'\) must use two high vertices, forcing \(D\) onto a high edge with \(D\ne H\). Insert \(xD\) instead. Through \(u,u',D\) there are at most \(2+1+2+1=6\) vertices, and a direct exit from \(u\) to high vertices is even shorter. Hence the path goes via \(v,H\) and a second high vertex. Thus \(J=1\) and \(D,H\) are the ends of its edge.

These two low neighbors of \(v\) are attached to distinct ends of two-vertex paths, since each end has just one slot for a low vertex. Taking the opposite end in each case forces two distinct vertices of type \(U\) at the same \(D\). Neither can supply four lower vertices. Applying the insertion test to one of them against \(H\) forces the third lower neighbor of \(D\) to supply four lower vertices. That neighbor would itself be cubic with just one high neighbor, so the same test applied to it requires another supplier at \(D\). This is impossible. Thus \(Z\) is empty, and the single link counted by \(m\) must connect both ends of one two-vertex path. Its raised triangle followed by at most two high vertices is too short. This excludes all three lines and proves the proposition.
