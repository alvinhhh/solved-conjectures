# The density for paths of order seven

Žarko Ranđelović asks for the limiting density in [*On the saturation number for degree-monotone paths*, Problem 15, p. 12](https://arxiv.org/pdf/2612.26514#page=12). A path is simple and increasing means nondecreasing in the ambient degrees. A graph is saturated here if it contains no increasing path of order seven, but adding any missing edge creates one when degrees are recomputed. Write \(h(n,7)\) for the minimum size of such a graph of order \(n\). A vertex is ready if raising just its label by one, without adding an edge, gives an increasing path of order six ending there or one of order seven anywhere. A graph is ready if all its vertices are ready. In path arguments we use increasing paths with the original labels unless an insertion or a raise is specified. The order of a path counts its vertices.

**Theorem.** The minimum density of a connected ready saturated graph is \(32/23\). The minimum is attained on 23 vertices. In particular the ready-component formula gives
\[
                         \lim_{n\to\infty}\frac{h(n,7)}n=\frac{32}{23}.
\]
The direct finite estimates below give
\[
 \left\lceil\frac{32n}{23}\right\rceil
 \le h(n,7)\le\left\lceil\frac{32n}{23}\right\rceil+1
 \qquad(n\ge184),
\]
with equality on the lower side in particular when \(23\mid n\).

The [excess classification](GAP.md) gives the exact answer for \(n\ge184\). The upper value occurs precisely when
\[
                    n\bmod 23\in\{2,4,5,9,10,15,17,20\}.
\]

## The 23-vertex block

Use four rows indexed by \(0,1,2,3\), each a path
\[
                         x_i,a_i,b_i,c_i,y_i.
\]
Pair the rows as \(0,1\) and \(2,3\). For each pair of rows \(i,j\) add \(x_i y_j\) and \(x_j y_i\). Write \(z'\) for the mate of a low vertex \(z\) on one of these edges. Add three hubs \(A,B,C\), assigning one hub \(H(v)\) to each cubic vertex \(v\) and joining it to that hub as follows.

| Rows | \(H(a_i)\) | \(H(b_i)\) | \(H(c_i)\) |
|---|---|---|---|
| 0, 1 | A | B | C |
| 2, 3 | B | A | C |

This is a connected graph with 23 vertices and 32 edges. The eight low vertices \(x_i,y_i\) have degree two, the twelve vertices \(a_i,b_i,c_i\) have degree three, and the hubs have degree four. An increasing path uses at most two low vertices, the three cubic vertices of one row and one hub. Call \(a_i,c_i\) the cubic ends of their row. Every hub sees cubic ends in at least two distinct rows. Either cubic end supplies a six-vertex path to its hub, for instance
\[
                  y_i',y_i,c_i,b_i,a_i,H(a_i).
\]
The path still works after raising that hub. Raising a cubic vertex \(v\) gives order seven by taking such a path to \(H(v)\) from another row and appending \(v\). Raising \(x_i\) gives the six-vertex path \(y_i',y_i,c_i,b_i,a_i,x_i\), and similarly for \(y_i\).

For saturation check the following insertions.

* Two nonadjacent low vertices \(z,w\) give the path \(z',z,w\) followed by all three cubic vertices from the end adjacent to \(w\) and then the final hub.
* For a low vertex \(z\) and a hub or a cubic vertex outside its row, append the other endpoint to the six-vertex path ending at the raised low vertex. For a cubic vertex \(v\) in the same row instead use its seven-vertex witness from another row. The only possible interference is if that witness starts at \(z\) as the mate of a low vertex of the other row. By the crossed matching and the identical hub assignments of paired rows, every six-vertex path of the displayed form starting at \(z\) goes to the hub of \(z\)'s own cubic neighbor. That hub differs from \(H(v)\), since \(zv\) was missing.
* For a cubic vertex and a nonadjacent hub use the cubic witness. For two cubic vertices in the same row use that witness as well. If the two cubic vertices are in distinct rows and one is a cubic end, first use the five-vertex path ending at that end (as above, before the hub), then the new edge, then the hub of the second vertex. For two middle vertices \(b_i,b_j\) in distinct rows, take the witness through the first one's hub, choosing a cubic end there outside both rows. This is possible because the first row contributes only its middle vertex to that hub.
* For two hubs use a six-vertex path to one followed by the other.

All these paths use the new labels. The construction is therefore ready and saturated. Since \(32\) and \(23\) are coprime, no smaller graph can have this density. The optional test in `check.py` verifies connectedness, absence of a forbidden path, all 23 readiness tests and all 221 nonedge insertions by direct simple-path search.

## Matching lower bound

Let \(G\) be a ready saturated graph. We prove
\[
                         23e(G)\ge32|G|.
\]
A **peak** is a vertex without a strictly higher neighbor. Raising a peak enables no new increasing step along old edges. Hence every peak ends an original increasing path of order six, and this path contains every neighbor of the same degree as the peak, since an omitted neighbor could be appended. For two nonadjacent peaks of the same degree at least one ends such a path avoiding the other. Indeed, insertion must use the new edge last, and the preceding five vertices together with the first endpoint give the required original path.

### Low vertices and the accounting identity

There are no isolated vertices by readiness. In the subgraph induced by the vertices of degree at most two, no component is a cycle. Such a cycle would be a whole component of order at most six, and no nonedge within it could create an increasing path of order seven. A triangle component fails readiness. Thus this subgraph consists of paths. A degree-two vertex with two degree-two neighbors would be a peak whose required six-vertex path must contain both neighbors, which is impossible in a path component. A leaf could be ready only with a degree-two neighbor, since otherwise raising it does not enable any new step or a long path ending there. But the degree-two neighbor of a leaf, if adjacent also to another vertex of degree at most two, would be a peak with no possible six-vertex path to it (there are no three consecutive degree-two vertices). If instead its other neighbor has degree at least three, raising the leaf cannot give a long path into it or a new long path through it. Thus the minimum degree is two, and the degree-two vertices, called low, induce isolated vertices and disjoint pairs.

Each paired vertex \(x\) has a cubic neighbor \(v\) outside the pair. Indeed, when \(x\) is raised, the only possible new step is from such a neighbor into \(x\), and the path must then stop. A path entering the raised vertex via its mate has order at most two. Thus there is an original increasing path of order five ending at \(v\) avoiding \(x\). More strongly, for each cubic peak \(p\ne v\) there is such a path avoiding both \(x\) and \(p\). Insert \(xp\). The raised peak must be last if used. A seven-vertex path avoiding the new edge must use the step \(v,x\) and stop at \(x\). A path using \(xp\) ends with \(v,x,p\), since the mate can supply only one vertex before \(x\). In both cases take the last five vertices through \(v\). This avoidance argument needs no readiness assumption.

Call vertices of degree at least four high. For a cubic vertex \(v\) write \(h_v,i_v,p_v\) for its numbers of high, isolated low and paired neighbors. For a high vertex \(u\) let \(r_u\) be its number of high neighbors and \(l_u\) its number of low neighbors. Set
\[
 W(v)=5+7h_v-9i_v-18p_v,\qquad
 W(u)=16(d(u)-4)+7r_u-2l_u.
\]
Then
\[
 \sum_{v\text{ cubic}}W(v)+\sum_{u\text{ high}}W(u)
                 =2(23e(G)-32|G|).                                      \tag{1}
\]
Indeed, the target contribution of a vertex of degree \(d\) is \(23d-64\). Each paired low vertex costs 18 at its cubic neighbor. Each isolated low vertex costs 9 at each neighbor. Each high vertex transfers seven units to every cubic neighbor. The resulting contribution at a high vertex is
\[
   23d-64-7(d-r-l)-9l=16(d-4)+7r-2l,
\]
as claimed.

### The cubic components

Write \(C\) for the graph induced by cubic vertices. A path ending at a cubic vertex has at most two low vertices before entering \(C\). We show that **no component of \(C\) in which all peaks are ready can contain a peak**. The argument only uses the low-vertex structure, the insertion test for a paired vertex against a peak, and the peak tests.

First, no cubic peak has a neighbor of degree one in \(C\). A six-vertex path to the peak would have to include that neighbor, necessarily penultimate with at most two lower predecessors. Call a nonpeak with two cubic neighbors an \(F\)-vertex. It has one high neighbor and no low neighbor. Any \(F\)-vertex adjacent to a peak must be penultimate on every six-vertex path ending at that peak. It must occur, cannot be first (reverse the all-cubic path and append its high neighbor), and has only one other possible cubic neighbor besides the terminal peak.

Consequently, if a peak \(v\) has a nonpeak cubic neighbor, follow its chain of \(F\)-vertices. Reading a six-vertex path to \(v\) backwards forces the whole chain, until it exits the \(F\)-vertices: such a path cannot start at any \(F\)-vertex or repeat \(v\). If the other end is a peak \(w\), every six-vertex path to either peak contains the other. Thus \(v,w\) must be adjacent by the nonadjacent peak test. But now on the path to \(v\), replace the segment \(w,f_1,\ldots,f_t,v\) by \(w,v,f_t,\ldots,f_1\), and append the high neighbor of \(f_1\), impossible.

The chain therefore ends at a nonpeak \(z\) with one cubic neighbor. Since a path to \(v\) must contain every cubic neighbor of \(v\), and can only have low vertices before \(z\), the whole component is a path of order \(m\) from \(v\) to \(z\). Starting with a low neighbor of \(v\), traversing the path and appending a high neighbor of \(z\) gives \(m\le4\). The six-vertex path to \(v\) forces \(m=4\) and a paired neighbor \(x\) at \(z\). But insertion of \(xv\) requires a five-vertex path to \(z\) avoiding \(x,v\). Only three cubic vertices remain, with no low entrance except through \(x\), impossible.

Hence a component containing a peak consists entirely of peaks. A peak with no cubic neighbor cannot end a six-vertex path, and one with exactly one cubic neighbor was excluded by applying the initial observation to that neighbor. Each therefore has at least two cubic neighbors. If \(v\) has just two, say \(a,b\), then \(a,b\) must be adjacent, since a six-vertex path to one avoiding the other must have \(v\) penultimate with at most two lower predecessors. Both \(a,b\) have degree three in \(C\). If \(a\) has degree two there, a path to \(b\) must include both \(a,v\), which attach to the rest of \(C\) only at \(b\), giving order at most five. Likewise for \(b\).

Write \(a',b'\) for the third cubic neighbors of \(a,b\). If they coincide, apply the nonadjacent peak test to \(v,a'\). A path to \(v\) avoiding \(a'\) is trapped at the cubic level in the triangle. One to \(a'\) avoiding \(v\) must include \(a,b\), which then attach to the rest only at \(a'\). Both have order at most five. If \(a'\ne b'\), apply the test to \(a,b'\). A path to \(a\) avoiding \(b'\) must include \(v,b\), which attach only at \(a\) after the deletion. A path to \(b'\) avoiding \(a\) must include \(b\), approached in \(C\) only from \(v\). Both are again too short.

Thus such a component would be cubic even inside \(C\), hence a whole component of \(G\). Take a six-vertex path \(v_1,\ldots,v_6\) in it. All neighbors of both ends lie on it. The sets of indices \(i\in\{1,\ldots,5\}\) with \(v_1v_{i+1}\) an edge and with \(v_iv_6\) an edge each have size three, so they intersect. This closes the six vertices into a cycle by traversing \(v_1,\ldots,v_i,v_6,\ldots,v_{i+1}\). If the component contains any further vertex, connectedness gives an edge into this cycle and thus a seven-vertex path. But a cubic component of order six has a missing edge, and inserting it cannot create a path of order seven. This proves the claim.

It follows that \(C\) consists of paths and cycles of nonpeaks. In particular **every paired low vertex attaches to the end of a three-vertex cubic path whose other end also sees a pair**. Indeed its cubic neighbor must end a path of order five avoiding it, so the component is a path of at least three vertices, with that cubic neighbor at one end. Starting at the mate, passing through the given low vertex, traversing the cubic path and appending a high neighbor at the other end shows that the path has at most three vertices. The five-vertex requirement now forces the second pair, distinct from the first.

Let \(Z\) consist of cubic vertices having one high neighbor and two isolated low neighbors. We get
\[
            \sum_{v\text{ cubic},\ v\notin Z}
                     (W(v)-3i_v)\ge0.                                 \tag{2}
\]
In each of the three-vertex paths just found, the adjusted charges are \(-6,12,-6\). The remaining vertices outside \(Z\) have no paired neighbors. With zero, one or two cubic neighbors their adjusted charges are, respectively, \(26\) or \(7\), \(19\) or \(0\), and \(12\).

### Paying for the isolated low vertices

For a high vertex \(u\) let \(s(u)\) be the largest order of an increasing path starting at \(u\), including \(u\). Each \(v\in Z\) has a unique high neighbor \(u(v)\) of degree **four**, and there is an increasing path of order five ending at \(u(v)\) avoiding \(v\). In fact when \(v\) is raised, any new step has to come from \(u(v)\) into \(v\), where the path then stops. Without this step a path ending at \(v\) has order at most two. This proves both assertions.

By (2) there are three units available per isolated low incidence at a cubic vertex outside \(Z\). Each \(v\in Z\) costs six, or three per low incidence. Temporarily set aside the \(-2l_u\) terms in (1), counting them instead as two units of cost per low incidence at a high vertex. An isolated low vertex cannot have two high neighbors, by readiness. If it has a cubic neighbor outside \(Z\), its available three units cover any cost at the other neighbor. This leaves the following two cases for an isolated low vertex \(x\).

1. Its neighbors are \(v\in Z\) and a high vertex \(w\). Charge five to \(w\). Necessarily \(s(w)\ge4\). Indeed after raising \(x\), a new step can only come from \(v\) to \(x\), with at most one low vertex before \(v\); the only continuation is to \(w\).
2. Its neighbors are \(v,v'\in Z\). Charge six in total. Call a side available if \(s(u(v))\ge3\), and similarly for \(v'\). At least one side is available: after raising \(x\) any new path traverses one cubic neighbor, \(x\), then the other cubic neighbor, with at most one low vertex before the first. It needs three further vertices from the high neighbor of the second. If both sides are available, charge three to each of their high neighbors. If just one is available, charge all six to its high neighbor \(u\), which must be a nonpeak. Indeed, if \(u\) is a peak insert \(xu\). The new edge can only come last and a path ending with it has order at most four. Off the new edge, raising the peak adds no increasing step and destroys all continuations after \(u\). A path made possible by raising \(x\) cannot reach seven via either side, a contradiction.

Thus we need only cover these charges from the budgets
\[
                       16(d(u)-4)+7r_u.
\]
The rules imply the following upper bounds on costs. A high vertex pays at most five per low neighbor and only if \(s(u)\ge4\). For each adjacent member of \(Z\) it pays only if \(s(u)\ge3\), at most six if it is a peak and twelve otherwise. The latter costs occur only at degree four.

Every vertex of degree at least five can send ten to each adjacent degree-four vertex while covering its own costs. Write \(d=d(u),r=r_u\), and let \(t\) count its degree-four neighbors. If \(t=r\) there is no upward continuation, and \(16(d-4)+7r\ge10r\) since \(d\ge5\). Otherwise
\[
                  10t+5(d-r)\le10(r-1)+5(d-r)\le16(d-4)+7r.
\]

Consider next degree-four peaks. If \(r\ge2\), their cost is at most \(6(4-r)\le7r\); for \(r=0\) it is zero. When \(r=1\) the only high neighbor \(w\) has degree four. If \(w\) is a peak, its order-six path must contain the given peak, necessarily penultimate because that peak has no other high neighbor. Hence the path contains no other high vertices, so \(w\) itself has no other high neighbor. Consequently \(s(u)\le2\) and there is no cost. In the remaining case \(w\) is a nonpeak. The peak \(u\) needs at most \(6\cdot3-7=11\) extra units, which we charge to \(w\).

Finally take a degree-four nonpeak \(w\) with \(r\) high neighbors, including \(t\) of the preceding degree-four peaks with only one high neighbor each. It has at least one strictly higher neighbor, so has budget at least \(7r+10\) and \(t\le r-1\). If \(t\le r-2\), its cost is bounded by
\[
                11t+12(4-r)\le7r+10 \qquad (2\le r\le4).
\]
If \(t=r-1\), the only remaining high neighbor \(b\) is strictly higher. When \(t>0\), an order-six path to one of the \(t\) peaks must contain \(w\) penultimately, so it supplies a five-vertex prefix ending at \(w\). When \(t=0\) and \(w\) sees a member of \(Z\), we also have such a prefix by readiness of that member. In either case \(b\) has no increasing continuation: the prefix has labels at most four, so two vertices from \(b\) onward would give seven. Thus \(s(w)\le2\), because the other high neighbors have no further high neighbor. Its cost is then at most \(11(r-1)\le7r+10\). The exceptional case \(t=0,r=1\) with no neighbor in \(Z\) costs at most \(5\cdot3\le7+10\). This covers all charges and proves (1) is nonnegative.

Combining with the construction and the ready-component limit formula yields
\[
                         \boxed{\displaystyle\lim_{n\to\infty}h(n,7)/n=32/23}.
\]

## A finite consequence without the limit formula

In fact
\[
     h(n,7)\ge \left\lceil\frac{32n}{23}\right\rceil
                  \quad(n\ge184),\qquad
     h(23m,7)=32m\quad(m\ge8).                                         \tag{3}
\]
We give details to separate the use of readiness from the use of saturation.

Let \(G\) now be any saturated graph with \(n\ge184\). By [Akbar Davoodi, *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1–2.2, pp. 2–3](https://arxiv.org/pdf/2612.23384#page=3), there are no isolates, there is at most one leaf (adjacent to a vertex of degree at least four), and the low vertices induce isolated vertices and disjoint pairs. In particular every component has a vertex of degree at least three. The nonadjacent peak test still holds, so for each degree the peaks without six-vertex ending paths form a clique. Call them deficient. Each unready vertex is adjacent to every peak of strictly higher degree. Indeed insertion to a nonadjacent such peak either uses the edge last, giving a readiness certificate at the smaller endpoint, or allows the peak's increase to be undone with the new edge unused, again giving readiness. In particular all peaks below maximum degree are ready.

**Maximum degree three.** Every cubic vertex is a peak. By the cubic component argument, each component of \(C\) must contain a deficient peak. Since they form a clique there is just one component. Its order is at most 14: a spanning tree has maximum degree at most three and diameter at most five, since every path in \(C\) is increasing. Centering at one edge gives at most \(2(1+2+4)\) vertices (for smaller even diameter one central vertex suffices). With \(m\le14\) cubic vertices there are at most \(3m-2(m-1)\le16\) free incidences. Each low vertex requires at least one, contradicting \(n\ge184\).

**Maximum degree at least four, with a leaf or an unready low vertex.** A leaf is unready. Write \(p,P\) for the numbers of cubic and high peaks, respectively. The peak adjacency observation gives \(P\ge1\) and \(p+P\le2\). Let \(b\) count the paired low vertices with a high neighbor. Each such vertex is unready and sees just one peak of degree at least three, so if \(b>0\) then \(p=0,P=1\). Moreover \(b\le2\): any two nonadjacent such vertices have a common unique maximum as their high neighbor. Their insertion enables no new step on old edges and gives order at most four using the new edge, since each has just its mate and the common maximum as old neighbors. The presence of a leaf also forces \(p=0,P=1\).

Let \(N,H\) count cubic and high vertices, let \(A=\sum_{u\text{ high}}(d(u)-4)\), and let \(B,D\) count high-high and cubic-high edges. Let \(\ell\) count leaves. Each nonpeak has a strictly higher neighbor, so
\[
                 B\ge H-P,\qquad N-p\le D\le4H+A-2B-\ell.
\]
Count paired low vertices once at their outside neighbor and isolated low vertices half at each neighbor. A cubic nonpeak receives at most one. Indeed, with a cubic neighbor there is at most one free slot. Without one it cannot see a paired vertex, as that vertex is ready by nonadjacency to a maximum and needs a five-vertex prefix through this cubic neighbor. A cubic peak receives at most three. High vertices together receive \((4H+A-2B-D-\ell+b)/2\). Thus for \(s=e-n\),
\[
\begin{aligned}
 n&\le 3N/2+3H+A/2-B+(5p+\ell+b)/2,\\
 2s&=N+2H+A-\ell,\\
 3s-n&\ge A+B-(5p+4\ell+b)/2,\\
 s&\le2B+A+3P-\ell+p/2.
\end{aligned}
\]
Subtract the last inequality from twice the preceding one to get
\[
 5s-2n\ge A-(11p/2+3\ell+b+3P)\ge-17/2.
\]
For the last bound, if \(p=1\) then \(P=1,\ell=b=0\); if \(P=2\) then \(p=\ell=b=0\); otherwise \(p=0,P=1\). By integrality \(5e-7n\ge-8\), sufficient for \(n\ge184\).

**Maximum degree at least four, no leaf, all low vertices ready.** All cubic peaks are ready. Thus (1), (2), and both isolated low insertion tests apply without change. Two points in the high-vertex argument require care.

* A member \(v\) of \(Z\) could be unready. Then its high neighbor \(u\) is the only high peak, hence the unique maximum, and \(s(u)=1\). This side incurs no charge for \(v\) in case 2. Consequently the degree-four and five-vertex prefix requirements on \(u\) need only be used for ready \(v\). In the final nonpeak calculation, a member of \(Z\) adjacent to a high nonpeak is necessarily ready.
* A degree-four peak \(u\) with a unique high neighbor \(w\) could have \(w\) a deficient peak. Then \(w\) also has degree four. If \(v\in Z\) is adjacent to \(u\), insert \(vw\). The raised \(w\) is last if used. A path using the new edge must reach \(v\) via \(u\), and an order-seven path avoiding the edge must use the new step \(u,v\) and stop at \(v\). Either way there is an original five-vertex path to \(u\) avoiding \(w\), which extends to \(w\), a contradiction. Nor can \(u\) receive a charge from case 1. For the low vertex \(x\) there insert \(xw\). The new edge last gives at most four vertices, and off that edge the only new step enters \(x\) from its neighbor in \(Z\), with at most one preceding vertex. After \(x\) there are at most \(u,w\), since \(w\) is now a strict peak. Thus \(u\) incurs no cost. Whenever a degree-four nonpeak is present the maximum degree is higher, so all degree-four peaks used for its five-vertex prefix are ready.

This proves the lower bound in (3). Disjoint copies of the 23-vertex block are saturated: for a cross-edge, use readiness at the endpoint of smaller original degree, extending its ending path along the new edge if necessary. This gives equality in (3).

## Filling the other orders within one edge

For a block of order \(n\) and size \(e\) call \(23e-32n\) its excess. We construct ready saturated blocks with parameters
\[
\begin{array}{c|rrr}
 & n&e&\text{excess}\\ \hline
 D_t\ (t\ge2)&15t&21t&3t\\
 R&42&59&13
\end{array}
\]

Start with \(t\) pairs of rows as in the 23-vertex construction, indexed by \(i\) modulo \(t\), with rows \(j=0,1\) in each pair. Use two hubs \(H_{i0},H_{i1}\) per pair. In both rows of pair \(i\) attach \(a,c\) to \(H_{i0},H_{i1}\), respectively. Attach the middle vertex \(b\) of row \(j\) to \(H_{i+1,j}\). As before, the three hubs of each row are distinct, the paired rows have identical assignments on their ends, and each hub sees cubic ends in two distinct rows. Each hub still needs one edge.

* For \(D_t\) add a cycle with successive triples \(z_i,u_{i0},u_{i1}\), joining \(u_{ij}\) to \(H_{ij}\). The \(z_i\) are low.
* For \(R\) use \(t=3\) and add a path of order six, matching all six vertices bijectively to the six hubs. Its two endpoints are low.

The degree counts give the displayed parameters. For the arithmetic below it also suffices to use just \(D_2,D_3\) in place of the entire family, since each integer at least two is a sum of twos and threes. An increasing path in the added part can take at most one low vertex, four cubic vertices and one hub. A path from an original row still stops at its first hub. Between original vertices all previous checks work, as they use only the row and hub properties just specified. Raising a new cubic vertex gives a seven-vertex path via an original row and its hub. If a second cubic vertex is raised, there is a choice of two original rows to avoid it. A nonadjacent hub cannot interfere. For an original low vertex and a new cubic vertex append the latter to the former's raised ending path.

Raising a new low vertex alone gives order seven. In \(D_t\) start at the preceding low vertex on the cycle, take two cubic vertices, the raised vertex, two more cubic vertices and the final hub. In \(R\) traverse the path from its other low endpoint and append the hub of the raised endpoint. These witnesses survive the simultaneous raise of any low vertex or a hub. For a new low vertex paired in an insertion with any cubic vertex, use the cubic vertex's witness via an original row. Thus both families are ready and saturated.

For \(n\ge184\) put \(r=23\lceil32n/23\rceil-32n\), so \(0\le r\le22\). Choose \(a\) copies of \(R\) and one \(D_t\), omitting the latter when \(t=0\).

| Condition, in order | \(a\) | \(t\) |
|---|---:|---:|
| \(r=0\) | 0 | 0 |
| \(r=3\) | 2 | 0 |
| \(r\in\{13,19,22\}\) | 1 | \((r-13)/3\) |
| Remaining \(r\equiv0\pmod3\) | 0 | \(r/3\) |
| Remaining \(r\equiv1\pmod3\) | 0 | \((r+23)/3\) |
| Remaining \(r\equiv2\pmod3\) | 1 | \((r+10)/3\) |

In each case \(t=0\) or \(t\ge2\), and the excess is \(r\) or \(r+23\). Thus the order \(42a+15t\) is congruent to \(n\) modulo 23. It is at most 195, so cannot exceed \(n\) by a positive multiple of 23. Fill the rest with the 23-vertex blocks. This proves the upper estimate, and gives the exact lower value whenever
\[
                  r\in\{0,6,9,12,13,15,18,19,21,22\}.
\]
The check in `check.py` also verifies \(D_2,D_3,R\) on all 393, 927 and 802 insertions respectively and tests the arithmetic for all 23 residues. The construction and estimates for general orders are independent of those finite checks.

### A pair of adjacent hubs

There is also a ready saturated block of order 35, size 49 and excess 7. Use three pairs of rows indexed by \(i\) modulo three, with the crossed matching in each pair. Use three hubs \(A_i\), attaching the two \(a\)'s of pair \(i\) to \(A_i\) and the two \(c\)'s to \(A_{i+1}\). Add two adjacent hubs \(D,E\); in each pair join the first middle vertex \(b\) to \(D\), the second to \(E\).

A path through the hub edge can use at most two cubic vertices before its first hub, so its order is at most six. All witnesses at low vertices, cubic ends and the \(A_i\)'s are unchanged. Each of \(D,E\) ends a path of order six via the other: take two matched low vertices, a cubic end, its middle vertex, and the two hubs. A raised middle vertex appends to such a path ending at its hub. The three choices of source row allow this path to avoid any one further cubic vertex in an insertion, and the same witness works for a second endpoint \(A_i\). For a middle vertex and a low vertex in another row, append the former to the raised low vertex's ending path. For a low vertex in the same row use the middle vertex's witness, choosing a source row avoiding both that row and its mate row. Inserting from a middle vertex to the opposite hub, take two matched low vertices, a cubic end and a different middle vertex attached to the first hub, then that hub, the raised middle vertex and the opposite hub. Finally insertions between nonadjacent hubs can always use the six-vertex path to an \(A_i\) followed by the new edge.

Using this block alone or with a second such block, \(D_3\), or \(R\) gives the exact lower value also for \(r=7,14,16,20\), respectively. Each order is at most 80. The test in `check.py` checks the additional block on all 546 nonedges. The separate [excess classification and final construction](GAP.md) give the exact value for every \(n\ge184\).
