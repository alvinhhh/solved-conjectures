# The exact answer for sufficiently large orders at k = 7

Use the notation and transfers of [the density proof](PROOF.md). Put
\[
 r=23\left\lceil\frac{32n}{23}\right\rceil-32n\quad(0\le r\le22).
\]

**Theorem.** For \(n\ge184\),
\[
 h(n,7)=\left\lceil\frac{32n}{23}\right\rceil+
 \begin{cases}
  1 & r\in\{1,2,3,4,5,8,10,11\},\\
  0 & \text{otherwise}.
 \end{cases}
\]
Equivalently, since \(r\equiv-9n\pmod{23}\), the extra edge occurs precisely at \(n\bmod23\in\{2,4,5,9,10,15,17,20\}\).

The key restriction is that if a saturated graph is ready, or has order at least 184, its excess \(g=23e-32n\) satisfies
\[
                       g\le11\quad\Longrightarrow\quad
                       g\in\{0,6,7,9\}.                               \tag{4}
\]
When \(g=0\), all high vertices have degree four, they form an independent set, and the cubic vertices are partitioned into three-vertex paths. Each cubic vertex sees one high vertex, and each end of each path sees one paired low vertex. All low vertices belong to such pairs, joining distinct cubic paths.

## Reduction to small remainders

Suppose \(g\le11\). We can assume all low and cubic vertices are ready and there are no leaves. To justify this for an arbitrary saturated graph of order \(n\ge184\), recall the counting argument for (3) of the density proof. It excludes maximum degree at most three. If there is a leaf or an unready low vertex, it gives
\[
                  5e-7n\ge A-9,\qquad p\le1,\qquad P\le3.
\]
The same estimates hold if all low vertices are ready, there is no leaf, and a cubic vertex is unready. Indeed then \(p=0\) by the cubic component argument and \(P\le3\) by peak adjacency to the unready vertex. The counting inequalities with \(p=\ell=b=0\) use just the low-incidence count and \(B\ge H-P\), and give \(5e-7n\ge A-3P\).

In either case
\[
         55\ge5g=n+23(5e-7n)\ge n+23(A-9),
\]
so \(A\le3\). Every high nonpeak sees a vertex of degree at least five. The degree sum on those vertices is at most \(5A\), so \(H\le P+5A\le18\). Also \(D\le4H+A-2B\le2H+A+2P\le45\), and \(N\le D+p\le46\). Even dropping \(-B\) in the order estimate gives
\[
                  n\le 3N/2+3H+A/2+(5p+\ell+b)/2<129,
\]
a contradiction.

After the transfers of the density proof, the nonnegative remainders sum to \(2g\le22\). Use the following convention. Each vertex of degree at least five sends ten to each degree-four neighbor. Every degree-four nonpeak pays the actual shortfall, at most eleven, at each neighboring degree-four peak having just one high neighbor. The remainders include the adjusted cubic charges of (2), pooled on each three-vertex path with paired low neighbors, as well as any unused contributions at isolated low vertices. Call the three-vertex paths with paired low neighbors **rows**, and their central cubic vertices **middles**.

We will use two consequences of the path tests.

* A cubic vertex must have a degree-four neighbor. Its original ending paths have order at most five since it has a strictly higher neighbor. Thus readiness requires a new incoming step from degree four.
* If a cubic vertex \(v\) has just one high neighbor \(u\), and \(u\) has a neighboring degree-four peak \(w\), then there is a five-vertex path to \(u\) avoiding \(v,w\). Insert \(vw\). A path using the new edge ends with \(v,w\) and requires a new step into \(v\), necessarily from \(u\). A new path off the edge likewise uses \(u,v\) and stops at \(v\). In either case take the last five vertices through \(u\).

## No vertex has degree at least five

For a vertex of degree \(d\ge5\), let \(t\) count its degree-four neighbors and \(b\) its neighbors of degree at least five. If \(b\ge1\), its remainder is at least
\[
               16(d-4)+7(t+b)-10t-5(d-t-b)
                  =11d-64+2t+12b\ge12b-9.
\]
There is no simple path on four vertices of degrees at least five, since its vertices would retain at least \(3+15+15+3>22\). Thus no vertex of degree at least five pays anything for low neighbors. Its remainder is therefore
\[
                      16(d-4)-3t+7b\ge 1+10b.
\]
It follows that the subgraph on degrees at least five has at most one edge. If it has an edge its endpoints alone retain at least 22.

Suppose there is a vertex of degree at least five. Every degree-four peak is then ready. We claim that the degree-four nonpeaks together retain at least **five per incidence with degrees at least five**. In the following budget calculation \(r\) denotes the number of high neighbors, \(k\) the number of strictly higher neighbors, and \(t\) for the number of neighboring degree-four peaks with a single high neighbor.

A nonpeak of degree four has budget \(7r+10k\). For \(r=1\) there is no payment. Its single higher neighbor supplies at most two vertices, too few for a payment at a low neighbor. If it sees a member of \(Z\), the five-vertex prefix forced by that member cuts this continuation to one vertex. For \(t=r-1>0\), the remainder is at least \(7r+10-11(r-1)\ge5\) by the density proof. For \(r\ge3,t\le r-2\) it is at least \(7r+10k-11t-12(4-r)\ge5k\). For \(r=2,t=0\) the same bound suffices when \(k=2\), and for \(k=1\) it suffices if even one lower neighbor is outside \(Z\), since a low neighbor costs at most five.

The only type still needing a contribution is a vertex \(w\) with one strictly higher neighbor, one degree-four neighbor \(p\), and two neighbors in \(Z\). It needs at most five more units. Its forced five-vertex prefix must come through \(p\), as the lower neighbors supply only two vertices before \(w\). Thus \(p\) has a four-vertex prefix avoiding \(w\). It cannot be a peak: a six-vertex path to it must contain \(w\), necessarily penultimate with at most two lower predecessors. For each such \(w\), charge five to \(p\). We check that \(p\) can also retain its own five per higher neighbor.

* With \(r=2\) at \(p\), the four-vertex prefix avoiding \(w\) must use a cubic vertex outside \(Z\). Thus \(p\) retains at least \(24-12=12\) before the additional payment, enough for both vertices. In particular two vertices needing a contribution cannot be each other's donors.
* With \(r=3,t=0\) at \(p\), it retains at least \(31-12=19\), sufficient since there are at most three higher neighbors and recipients combined. For \(r=3,t=1\), the six-vertex path to the neighboring peak supplies five vertices to \(p\) avoiding that peak. Coming via \(w\) gives at most four. Thus the remaining lower neighbor of \(p\) is cubic outside \(Z\), and \(p\) retains at least \(31-11=20\).
* With \(r=4\) there are at most two of the specified peak neighbors because \(w\) and a strictly higher neighbor are present. The remainder \(38-11t\) suffices for at most \(4-t\) higher neighbors and recipients combined.

This proves the claim. In particular an edge on degrees at least five is impossible, since its endpoints could attain the combined bound of 22 only at degree five with four degree-four neighbors each, leaving no room for their contributions.

Finally take a vertex of degree \(d\ge5\), now with no neighbors of degree at least five. In addition to its own \(16(d-4)-3t\) and the five units per degree-four neighbor just counted, each of its \(d-t\) remaining incidences accounts for at least seven units in (2).

* An adjacent cubic vertex needs a degree-four neighbor too, so it has at least two high neighbors. With two it contributes at least seven and can meet only one vertex of degree at least five. With three it contributes 26 and can meet at most two such vertices.
* An adjacent low vertex \(x\) is isolated among low vertices. Its other neighbor is cubic. Since the high neighbor has no upward continuation, readiness of \(x\) requires at least five vertices through the cubic neighbor avoiding \(x\). Its cubic component is a path with that neighbor at one end and has no paired low neighbors. Thus the path has at least four cubic vertices, and at most four by starting at \(x\), traversing it and appending a high neighbor. Its two internal vertices contribute twelve each, enough for both end incidences. These vertices have just one high neighbor, so are separate from the preceding count.

Consequently the total is at least
\[
                   16(d-4)-3t+5t+7(d-t)\ge18d-64\ge26,
\]
a contradiction.

## The graph on high vertices

All high vertices are now degree-four peaks. A vertex of degree \(r=1\) in their induced graph retains seven units, including in the deficient-neighbor case of the finite proof. For \(r\ge2\) the remainder is at least \(7r-6(4-r)\), giving 2, 15 and 28 for \(r=2,3,4\). Thus degree four in this induced graph is excluded. A vertex of induced degree three would require a second vertex of odd degree in its component, and the other two or more vertices there would bring the total to at least \(15+7+2+2>22\). Only paths and cycles remain.

There is no cycle of order \(m\ge4\). A lower prefix entering it has order at most \(6-m\), since all \(m\) vertices can be traversed. Omitting a specified cycle vertex therefore precludes an order-six path to another, contrary to the nonadjacent peak test. On a triangle no charge is made for low neighbors, as the available order is three. If a triangle vertex \(u\) sees \(v\in Z\), apply the second insertion test above with either other triangle vertex \(w\). To get five vertices through \(u\) avoiding \(w\), the third triangle vertex must supply a prefix with three lower vertices, since a lower prefix directly to \(u\) has order at most three. Thus each of the two other triangle vertices sees a cubic vertex outside \(Z\). If just one triangle vertex sees \(Z\) there are at most two incidences with \(Z\), and if two or more do, each vertex must have a neighbor outside \(Z\) at the cubic level, allowing at most three such incidences in total. Thus the triangle retains at least \(42-3\cdot6=24\).

There is no path component on at least three high vertices. Let \(u\) be an end and \(w\) its unique high neighbor. No cubic vertex with a single high neighbor can see \(u\). Otherwise the second insertion test supplies five vertices to \(u\) avoiding \(w\). Appending \(w\) yields six, missing its other high neighbor, impossible. Each of the three lower incidences of \(u\) now accounts for at least \(7/2\) units in (2). A cubic neighbor with two or three high neighbors contributes at least seven or 26 respectively. For a low neighbor \(x\), insert \(xw\). There must be at least four original vertices before \(x\), since after it only \(u,w\) are available and the raised \(w\) cannot enable any other step. This requires at least three cubic vertices on the path component at the other neighbor of \(x\), since this component has no paired low neighbor. An internal vertex gives twelve units for at most two such end incidences. Thus the two high ends alone retain fourteen units, and the incidences of just one give at least \(21/2\) more.

We conclude that the high vertices are independent except for at most one edge, as each isolated edge retains fourteen units.

## The remaining cubic parts

Write \(J=0\) or \(1\) for the number of high edges. An increasing path from any high vertex now has order at most two. Thus no isolated low vertex can join \(Z\) to \(Z\) or \(Z\) to a high vertex. Apart from the paired rows, the only cubic components permitted by (2) and the budget 22 are as follows. Write \(U\) for a vertex with one cubic, one high and one isolated low neighbor, and \(T\) for one with one cubic and two high neighbors. Write \(X\) for a vertex with two high neighbors and one isolated low neighbor.

| Component | Adjusted contribution |
|---|---:|
| Single vertex of \(Z\) | accounted for at its low neighbors |
| Single \(X\) | 7 |
| Path \(U,U\) | 0 |
| Path \(U,T\) | 19 |
| Three-vertex path with both ends \(U\) | 12 |

Indeed two internal cubic vertices would already cost 24, and the remaining combinations exceed 22. Every isolated low vertex joining two cubic vertices outside \(Z\) leaves six additional units. One joining such a cubic vertex to a high vertex leaves one additional unit. One joining such a cubic vertex to \(Z\) leaves zero. Denote the first two counts by \(m,l\), respectively. Thus \(2g\) equals \(14J+6m+l\) plus the sum from the table, counting each component once.

If \(J=0\), an isolated low vertex cannot see a high neighbor. A prefix to its cubic neighbor avoiding it has at most four vertices, and the high neighbor has no upward continuation. Nor can an isolated low vertex join an isolated cubic vertex (in \(X\) or \(Z\)) to anything except an end of the three-vertex path in the table. Indeed at the isolated cubic vertex both incoming and outgoing orders excluding the low vertex are at most two, while in a two-vertex path they are at most three. This gives at most \(2+1+3=6\) after raising the low vertex. A vertex of type \(X\) would therefore cost at least \(7+12+6>22\) together with its connection. A path \(U,T\) requires a low connection contributing six units on top of nineteen. Hence \(2g\) is a sum of twelves and sixes. If \(2g=6\), only one low connection between ends of two-vertex paths occurs and there is no \(Z\). This forces its endpoints to be in the same two-vertex path, where the raised triangle followed by a high vertex is too short. Thus \(g\in\{0,6,9\}\). For zero, only the paired rows remain.

If \(J=1\), only eight units remain. This excludes the last two rows of the table. Again \(l=0\), since now at most three vertices precede the raised low vertex and at most two follow it on that side. A vertex \(X\) cannot connect through a low vertex to an isolated cubic vertex, as even \(2+1+3\) is too short. Any other connection costs at least \(7+6>8\). Thus only paths \(U,U\) and members of \(Z\) remain outside the paired rows.

Suppose \(v\in Z\). Each of its two isolated low neighbors \(x\) leads to an end \(u\) of a path \(u,u'\) of type \(U,U\). Let \(H,D\) be the high neighbors of \(v,u'\), respectively. Insert \(xH\). A path using the new edge is too short, as at most three vertices can precede \(x\). A path going through \(x,v,H\) has order at most \(3+1+1+1=6\) since the raised \(H\) is terminal. The other direction has at most two vertices before \(x\), so must continue from \(x\) through \(u,u'\) and two high vertices, so \(D\) lies on the unique high edge and \(D\ne H\). Similarly insert \(xD\). The path through \(x,u,u',D\) has at most \(2+1+2+1=6\) vertices. Therefore it must go via \(v,H\) and a second high vertex. Hence \(H,D\) are the two ends of the unique high edge.

This forces two distinct neighbors of \(D\) of type \(U\), one opposite each low neighbor of \(v\) on its two-vertex path. All three lower neighbors of \(D\) are cubic with a single high neighbor. The second insertion test above, applied at any one of them against \(H\), requires a five-vertex path to \(D\) avoiding that neighbor and \(H\). Its four lower vertices must enter through another neighbor. Thus at least two of the three neighbors must supply four lower vertices each, impossible with two of type \(U\).

This excludes \(Z\). At most one low connection between two-vertex paths remains, and again it cannot join two ends of the same path: the raised triangle and two high vertices are too short. Hence \(g=7\), completing (4).

## A block of excess seventeen

Here is the remaining construction. Take nine rows \(x_i,a_i,b_i,c_i,y_i\) indexed cyclically from 0 to 8, with edges \(x_i y_{i+1}\). Use nine hubs \(A,B,C,D,E,H,I,K,L\), with two edges \(HI,KL\) among them. Attach each cubic row vertex to its specified hub.

| \(i\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| \(a_i\) | A | A | B | B | C | C | D | D | E |
| \(b_i\) | H | H | I | I | I | K | K | L | L |
| \(c_i\) | B | B | C | C | D | D | E | E | A |

Add the eight-cycle
\[
              z,t_0,u_0,v_0,s,v_1,u_1,t_1,z
\]
and attach \(z,u_0,u_1,v_0,v_1\) to \(H,A,E,K,L\), respectively. All hubs have degree four. On the cycle \(s,t_0,t_1\) are low and the others cubic. There are 62 vertices, 87 edges and excess 17. A path through a hub edge uses at most two cubic vertices beforehand. A path through a single hub uses at most three. Together with at most two initial low vertices this excludes order seven.

Here are full witnesses for readiness and saturation.

* At a row low vertex use the usual ending path of order six from the two low vertices at the other end, then all three cubic vertices, then the raised vertex. This extends for a second endpoint which is a hub or a cubic vertex outside the row. For two nonadjacent row low vertices start with the mate of the first and then the two raised vertices, all three cubic vertices of the second row starting at its adjacent end, and a final hub.
* Each of \(A,\ldots,E\) ends a path of order six using two matched low vertices followed by the three cubic vertices of a row, ending at an attached cubic end. Each sees at least three such ends in distinct rows. Each of \(H,I,K,L\) ends a path of order six by taking two matched low vertices, a cubic end, its middle vertex, the partner hub, and then the given hub. There are at least two choices of middle vertex in distinct rows. These paths certify the raised hubs and extend for any two nonadjacent hubs, using no hub except the terminal one and, when needed, its partner.
* A raised cubic vertex appends to the indicated path to its hub. At an unpaired hub the three row choices allow avoidance of its own row and that of a second cubic endpoint. At a paired hub its own row, if present, cannot supply a middle vertex for the partner, so the two choices suffice to avoid any other cubic endpoint. These witnesses also work for a second low endpoint on the eight-cycle. For a row low endpoint in the very same row as the cubic endpoint, at an unpaired hub discard both that row and the one containing the low endpoint's mate. At a paired hub choose the side of approach to the source middle vertex so that the starting mate is not the other endpoint. For a nonadjacent hub endpoint the witness works unless it is the partner of the cubic vertex's hub. In that case take two matched low vertices, a cubic end and a middle vertex attached to the cubic vertex's own hub, choosing the middle vertex distinct from the cubic endpoint. Append that hub, the raised cubic vertex and the raised partner hub.
* Raising \(s\) gives \(t_0,u_0,v_0,s,v_1,u_1,E\). Raising \(t_i\) gives either of
\[
       s,v_i,u_i,t_i,z,H,I,\qquad
       t_{1-i},z,t_i,u_i,v_i,K_i,K_{1-i},
       \qquad (K_0,K_1)=(K,L).
\]
These work with any second low endpoint, since a raised starting low vertex is still allowed. With a second hub endpoint choose the displayed path whose internal hub is unaffected. All cubic endpoints were covered above.

## Conclusion

For \(n\ge184\), the density proof already gives the two consecutive possibilities and attains the lower one for
\[
           r\in\{0,6,7,9,12,13,14,15,16,18,19,20,21,22\}.
\]
For \(r=17\) use the 62-vertex block and fill the remaining vertices with the 23-vertex block, since \(n\equiv62\pmod{23}\). In every other residue, attaining the lower integer would give \(g=r\le11\) with \(r\notin\{0,6,7,9\}\), excluded by (4). This proves the formula. The cutoff \(184\) is sufficient and is not asserted to be optimal. Running `python3 -B check.py` checks all 1,804 insertions of the 62-vertex block along with the other constructions. It also compares the residue arithmetic with an independent minimum over packings of the six checked blocks at orders 184 through 206. These checks concern the upper bound. The lower bound uses the structural and counting arguments above.
