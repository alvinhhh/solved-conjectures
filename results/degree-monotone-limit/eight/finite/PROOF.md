# Finite estimates for paths of order eight

For [Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12), let \(h(n,8)\) use simple paths, nondecreasing degrees and degree recomputation on insertion. Use the terminology and the proved local inequalities of the [order-eight argument](../PROOF.md). The following strengthening does not need a general limit or replacement theorem.

**Finite lower bound.** Every saturated graph of order \(n\ge69\) satisfies
\[
                          718e\ge1025n .
\]
Consequently \(h(718m,8)=1025m\) for every positive integer \(m\).

## Removing the readiness assumption

By [Akbar Davoodi, *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1 and 2.2](https://arxiv.org/pdf/2612.23384#page=3), every component contains a vertex of degree at least three, there is at most one leaf and it has a neighbor of degree at least four, and the degree-two vertices induce isolated vertices and pairs. A vertex is ready if increasing its label alone gives a seven-vertex path ending there or an eight-vertex path anywhere. An unready vertex must be adjacent to every peak of strictly greater degree. Indeed, inserting an edge to a nonadjacent such peak must either use that edge last, or give a path on which the peak's raise can be undone. Both alternatives certify readiness. In particular every peak below the maximum degree is ready.

Nonadjacent peaks of the same degree still satisfy the seven-vertex avoidance test, by inserting their edge. In particular peaks of the same degree without a seven-vertex ending path form a clique. The cubic-component argument of the order-eight proof uses readiness only at the cubic peaks and at a paired low touching the component. For the latter the needed avoidance property also follows directly by inserting its edge to the indicated cubic peak. Thus any component of the cubic subgraph whose peaks are ready either consists of nonpeaks or is a whole cubic component of the graph.

**Whole cubic components.** For a noncomplete whole cubic component internal saturation requires at least eight vertices. Take a longest path there, of order \(m\le7\). All neighbors of its ends lie on it. If \(m\le6\), the sets of indices \(i\in[1,m-1]\) with edges \(v_1v_{i+1}\) and \(v_iv_m\) respectively have size three each and must intersect. The path closes into a cycle on its vertex set, impossible as this cycle can be extended to a longer path. For \(m=7\), the two ends cannot be adjacent for the same reason. Their four extra edges go to four distinct internal vertices, since each internal vertex has only one free incidence. Connectedness forces the last free incidence to join this path to the outside. From its internal attachment there are at least four vertices including that attachment in one direction along the path. On the outside one can greedily take four distinct vertices starting at the other attachment. It has two outside neighbors, and each next vertex has degree three entirely outside and at most two predecessors so far. This gives an eight-vertex path, a contradiction.

**Maximum degree three.** All cubic vertices are peaks. Every component of the cubic subgraph contains a peak lacking a seven-vertex ending path, by the cubic-component argument and the preceding exclusion of noncomplete whole cubic components. These peaks form a clique, so there is just one cubic component. A spanning tree there has maximum degree at most three and diameter at most six. Centering at one vertex bounds its order \(m\) by \(1+3+6+12=22\). Every low vertex uses at least one of the \(3m-2(m-1)\le24\) incidences available there, and there is no leaf. Thus \(n\le46\).

Suppose henceforth that \(\Delta\ge4\). A cubic clique is impossible since its peaks are below the maximum and must be ready. Put \(F=2(718e-1025n)\). All cubic vertices have a high neighbor, where high means degree at least four. Every paired low with a cubic neighbor is ready since it misses a maximum. Its six-vertex prefix and the upper bound on a path starting with the pair force a four-cubic row and a second paired low at the opposite end, as in the order-eight proof. This observation does not require the higher neighbors of row vertices to be ready.

### At least three high peaks

In this case there is no leaf, all low vertices are ready, and every cubic vertex having just one high neighbor is ready. These facts suffice for the structural arguments through the allocation of low costs in the order-eight proof.

If \(\Delta\ge5\), all degree-four peaks are ready. The high-vertex accounting of that proof applies, with two details about the use of readiness.

* For a special degree-four vertex \(w\), its only high neighbor \(u\) is strictly higher. First use the low insertion test to exclude a peak \(u\). Indeed all three lower neighbors must be charged lows, as \(g(w)\le5\), and an insertion from one of them to a peak \(u\) leaves at most \(w,u\) in the high suffix. Thus \(w\) misses a maximum and is ready. Only now apply (1) to infer \(d(u)=5\) and \(g(u)\ge6\).
* If a degree-five sender has just one neighbor \(c\) of degree at least five and \(d(c)=5\), first exclude a peak \(c\) using the stated insertion from a charged low. Then \(\Delta>5\), so the sending peak is ready and its path gives \(g(c)\ge6\).

These are the only additional readiness uses above the cubic level apart from degree-four peaks. All the budget inequalities therefore hold unchanged.

**Maximum degree four.** Here one can prove the stronger \(7e\ge10n\), even when some high peaks lack ending paths. Give vertices weights \(7d-20\), and transfer two units from each high vertex to each lower neighbor. Its budget is \(2r\) where \(r\) is its number of high neighbors. A direct isolated low still needs one unit from it. The balance of a cubic vertex is
\[
                      1+2h-3i-6p ,
\]
with \(h,i,p\) as in the order-eight proof. A row balances exactly. A vertex of \(Z\) costs \(3/2\) per isolated low incidence and a vertex of \(Y\) balances exactly. All other cubic components cover \(3/2\) per low incidence. Indeed a singleton with one low has two units, a two-vertex path outside \(Y\) has a free end with five units, and any longer path has an internal vertex with three.

Charge a direct low between a high vertex and \(Z\) or \(Y\) respectively \(5/2\) or \(1\) at the high vertex. These charges require \(s\ge5\) or \(s\ge4\) respectively. For a low between two members of \(Z\), both high neighbors must be distinct candidates with \(s\ge4\), since a sole candidate cannot be a peak. Charge \(3/2\) to each. For a low between \(Z\) and \(Y\), use the same candidate thresholds as in the order-eight proof, charging \(3/4\) to each of two distinct candidates. All high vertices are peaks, so the two-candidate assertion again holds. Thus each lower neighbor costs at most three, at most \(3/2\) when \(s=3\), and zero when \(s\le2\). A charged lower neighbor supplies a prefix of order at most three.

A high vertex \(u\) adjacent to a high peak \(b\) lacking a seven-vertex ending path cannot have any neighbor \(v\in Z\cup Y\). Inserting \(vb\) forces a six-vertex prefix to \(u\) avoiding \(b\), by the avoidance part of (1). Appending \(b\) is impossible. This argument needs no readiness at \(b\).

For \(r=0\) there is no cost. For \(r=1\) let \(b\) be the high neighbor. If \(b\) has a seven-vertex ending path, it must include \(u\) penultimately, with no other high vertices. Thus \(b\) has no other high neighbor and \(s(u)=2\). Otherwise only direct charges are possible. For such a low \(x\), inserting \(xb\) leaves only \(u,b\) after \(x\) along the old edges, too few. The new edge used last is also too short, so there is no such charge.

A vertex with \(r=2\) can have a deficit of at most two. A deficit requires \(s\ge4\) and both lower positions charged. Its high neighbors \(a,b\) are adjacent by the nonadjacent peak test, since a seven-vertex path to either avoiding the other would have to use \(u\) penultimately with at most three earlier vertices. If \(a\) also has \(r=2\), a seven-vertex path to \(b\) would have to include \(u,a\), which attach at the high level only to \(b\) outside this pair. Then \(b\) would have no further high neighbor and \(s(u)\le3\). Thus \(b\) lacks such a path, and only direct low charges at \(u\) are possible. But inserting \(xb\) from such a low leaves at most \(u,a,b\) after \(x\), again impossible. By symmetry \(a,b\) both have at least three high neighbors. Send one unit of deficit to each. For \(r\ge3\) the surplus \(2r-3(4-r)\ge r\) covers these payments, proving the bound.

### At most two high peaks

Let \(P\in\{1,2\}\) be their number. Let \(H,N\) count high and cubic vertices, \(\ell\) count leaves, \(A=\sum_{u\ {\rm high}}(d(u)-4)\), and \(B,T,D,E\) count high-high, cubic-cubic, cubic-high and high-low edges respectively. Let \(p\) count paired low vertices and \(b\) those with a high neighbor.

An end of a pair with a high neighbor is unready, since its raise enables no new step and its mate supplies at most one vertex. Hence if \(b>0\), the high neighbor is the only high peak. Two such ends cannot be nonadjacent, since inserting their edge gives at most the mate, the two ends and that common peak. Therefore \(b\le2\). If \(P=2\), then \(b=\ell=0\), as a leaf is also unready. The row observation gives \(p-b\le2T/3\).

Choose one strictly upward edge from every high nonpeak. Put \(R=B-H+P\ge0\) for the count of unchosen high edges, and \(J=D-N\ge0\). The degree identities are
\[
\begin{aligned}
  N &=4H+A-2B-E-\ell-J,\\
  2n&=5N+6H+A-2T-2D-2B+\ell+p,\\
  2(e-n)&=N+2H+A-\ell .
\end{aligned}
\]
They imply
\[
\begin{aligned}
 F&=-198H+208A+1020R+614T+817J+203E-1020P-822\ell-307p,\\
 n&=5H+2A+4P-4R-\tfrac32 E-\ell-\tfrac52 J-T+\tfrac p2 .
\end{aligned}
\]

Let \(W\) count the high nonpeaks with a neighbor in \(Z\), and \(U=H-P-W\) the others. A member of \(Z\) adjacent to a high nonpeak misses every high peak and is ready. Thus that nonpeak has degree four and a six-vertex ending path. All its strictly higher neighbors are terminal by extension. In particular its chosen edge leads to a peak, so \(W\le A+4P\). Subtracting \(60n\) gives
\[
\begin{aligned}
 F-60n\ \ge{} &-410W-498U-2110P-762\ell-337b\\
               &+1260R+674T-337(p-b)+967J+293E.
\end{aligned}
\]

We cover \(410W+498U\) by the second line and an extra \(249\ell\). For every vertex counted by \(W\), mark the last incidence into it on a six-vertex prefix with cost 410. This is either an equal edge or a cubic neighbor supplying at least five vertices. For the \(U\) vertices there are at least \(3U\) incidences left after their chosen edges. At most \(U\) of these receive chosen edges, since chosen edges from the \(W\) vertices go to peaks. Mark \(2U\) remaining incidences with cost 249 each. They cannot go to a member of \(Z\).

* An unchosen high edge pays at most \(2\cdot410\le1260\), a high-low edge or leaf incidence at most 249. A cubic with \(h\ge2\) high neighbors pays at most \(410h\le967(h-1)\) out of \(967J\).
* For the remaining marks at cubic vertices, each vertex has only one high neighbor. A singleton would be in \(Z\). A two-vertex component pays at most \(2\cdot249\le674\), since it cannot supply five vertices. A nonrow component of order \(m\ge3\) pays at most \(410m\le674(m-1)\).
* Each row contributes three cubic edges and two paired inputs, so has \(3\cdot674-2\cdot337=1348\) available. Only the two interior inputs can receive marks of cost 410, since a higher neighbor of a row end is terminal. Thus the cost is at most \(2\cdot410+2\cdot249=1318\).

This proves \(F\ge60n-2110P-1011\ell-337b\ge60n-4220\), sufficient for \(n\ge71\). At orders 69 and 70 the largest negative possibilities for \(F\) are respectively \(-722,-1336\), below the bounds \(-80,-20\). Disjoint unions of copies of the ready 718-vertex graph give the claimed exact multiples.

## Filling all orders within one edge

For every \(n\ge70\),
\[
 \boxed{\displaystyle
 \left\lceil\frac{1025n}{718}\right\rceil\le h(n,8)\le
 \left\lceil\frac{1025n}{718}\right\rceil+1 .}
\]
For 395 of the 718 residue classes the lower value is attained. This is a sufficient list of equality cases.

Write \(E=718e-1025n\). We use the following ready saturated graphs, with complete finite certificates in [blocks.py](blocks.py).

| Order | Size | \(E\) | Insertions tested |
|---:|---:|---:|---:|
| 21 | 30 | 15 | 180 |
| 28 | 40 | 20 | 338 |
| 35 | 50 | 25 | 545 |
| 36 | 52 | 436 | 578 |
| 38 | 55 | 540 | 648 |
| 43 | 62 | 441 | 841 |
| 45 | 65 | 545 | 925 |
| 54 | 78 | 654 | 1,353 |
| 191 | 273 | 239 | 17,872 |
| 370 | 529 | 572 | 67,736 |
| 544 | 777 | 286 | 146,919 |

Use \(r\) rows \(r_{i,0},\ldots,r_{i,5}\) with successive edges and \(r_{i,0}r_{i+1,5}\), subscripts modulo \(r\). For \(r=3,4,5\) join the four cubic vertices in row \(i\), in order, to \(A_i,A_{i+1},A_{i+2},A_{i-1}\). These give the first three graphs.

For orders 36 and 38 take four rows and join the four cubic vertices of row \(i\), in order, to \(A_i,A_{i+1},D_{i\bmod 2},A_{i-1}\). Join \(D_0,D_1\). At order 36 add a six-vertex path \(v_0,\ldots,v_5\) with successive vertices assigned in order to \(D_0,A_0,A_1,A_2,A_3,D_1\). An assignment adds one edge to the specified hub. At order 38 use an eight-cycle \(v_0,\ldots,v_7\) instead. Assign \(v_{4i+1},v_{4i+2},v_{4i+3}\) to \(D_i,A_{2i},A_{2i+1}\), for \(i=0,1\).

For orders 43 and 45 use the constructions for 36 and 38 respectively with five rows and five \(A\)'s, using indices modulo five for the \(A\)'s. In the last row only, replace the assignment of the third cubic vertex to \(D_0\) by an assignment to \(A_4\). The added path or cycle keeps its previous assignments.

At order 54 take six rows, using hubs \(A_{i\bmod3},D_i,D_{i+3},A_{(i-1)\bmod3}\) in each row, with \(D\)-indices modulo six. Pair the \(D\)'s consecutively starting at zero. Add a nine-cycle \(v_0,\ldots,v_8\), assigning \(v_{3i+1},v_{3i+2}\) to \(D_{2i},D_{2i+1}\) for \(i=0,1,2\).

For the remaining graphs modify the [718-vertex construction](../PROOF.md). Use \((g,r)=(5,4),(10,6),(15,8)\) groups and rows. The number of \(B\)'s is \(2g/5\), and \(w_{i,j}\) uses \(B_{(2i+j)\bmod (2g/5)}\). The four \(h\)'s per group and the two adjacent \(w\)'s have their original incidences. Join the two interior cubic vertices of row \(i\) to \(D_i,D_{i+3}\) and pair the \(D\)'s consecutively starting at zero. The \(A\)-indices for the two cubic ends in each row are
\[
 (0,2),(1,0),(2,1),(0,1)\quad(r=4),\qquad
 (i,i-1)\quad(r=6,8).
\]
Process the \(A\)'s and then the \(D\)'s in index order. Fill all remaining slots to degree four with distinct \(q\)'s in order. Each \(q_j\) is incident to \(y_{2j},y_{2j+1}\), and \(y_t\) to \(Y_t\). The number \(M\) of \(Y\)'s is 16, 36 or 48 respectively. Pair \(Y_t\) with \(Y_{t+M/2}\) for \(0\le t<M/2\). Attach the \(Y\)'s in order to the first \(M\) entries of the list of \(h_{i,a}\) with \(a<3\) in \((i,a)\) order followed by those with \(a=3\) in \(i\) order. Fill the remaining slots at each \(h\) to degree four by distinct \(z\)'s. Link the \(z\)'s in \((b,a,i)\) order by a cycle subdivided once per edge, where \(b\) is the local zero-based index of the \(z\) at its \(h\).

The verification enumerates simple increasing paths from every original start, rejecting order eight, and checks each readiness test and every inserted edge with both endpoint degrees raised. Each accepted certificate is checked on the modified graph. A fresh search can start from the reverse-reachable set of the changed vertices because all new paths must meet that set. The script requires only the Python standard library and enabled assertions.

To see the arithmetic, put \(a=718\lceil1025n/718\rceil-1025n\). The first three blocks supply every excess \(5u\) with \(u=0\) or \(u\ge3\), since \(3,4,5\) generate every integer at least three. For \(a\bmod5=0,1,2,3,4\) respectively use the base excess
\[
                          c=0,286,572,478,239 .
\]
If \((a-c)/5=0\) or \((a-c)/5\ge3\), this realizes \(a\). These tests succeed in \(142,85,28,46,94\) residue classes respectively. Otherwise use \(a+718\), which always passes the corresponding test since \(718>572+15\).

For the order cutoff, let \(L(0)=0\) and \(L(j)=+\infty\) for \(j<0\). For \(j>0\) take
\[
                L(j)=\min_{(E_i,n_i)}(n_i+L(j-E_i)),
\]
using the eleven table entries. Choosing the excess by the preceding rule for \(a=0,\ldots,717\), the maxima of \(L\) by the chosen excess modulo five are \(787,785,783,732,786\). This recurrence up to 1435 is included in the finite check. Every realizing order is congruent to \(n\) modulo 718 since \(\gcd(1025,718)=1\). Hence for \(n\ge70\) the order cannot exceed \(n\) by a positive multiple of 718. Fill the remainder with the zero-excess block. For an insertion between different blocks, choose the endpoint of smaller degree, breaking ties arbitrarily. Its readiness witness survives unchanged, and if it has order seven it extends by the new edge. Thus the union is saturated.

### Additional exact classes

The two further blocks \(U,V\) in the [companion padding construction](../PADDING.md) have \((n,e,E)=(717,1024,307),(186,266,338)\). The last part of [blocks.py](blocks.py) independently constructs them with the stated \(Y\)-order and checks all 255,662 and 16,939 insertions respectively. Including them changes the five base excesses to
\[
                       0,\ 286,\ 307,\ 338,\ 239 .
\]
Use the same test \(a=c\) or \(a-c\ge15\) in the indicated class modulo five. It succeeds in \(142,85,81,74,94\) classes, respectively. With all thirteen blocks, the recurrence gives maximum order 1102 for these exact choices. Hence for **every \(n\ge385\)** in those **476 residue classes**, the lower value is attained. The estimate within one edge for every \(n\ge70\) remains in force. The other classes are not classified by this argument.

## Equality at the precise density

The [necessary equality structure for ready graphs](../EQUALITY.md) in fact applies to **every** saturated graph with \(718e=1025n\) and \(n>0\).

Indeed \(718\mid n\), so the cases with \(\Delta=3\), with at most two high peaks, or with \(\Delta=4\) are all excluded by the strict estimates above. In the remaining proof the same budgets hold as for ready graphs, with the two changes in the order of the readiness arguments already explained. A vertex of degree at least six leaves a strict surplus. In the absence of such vertices, maximum-degree vertices have degree five. Each has \(j=0,r=5\), since the degree-five comparisons for \(j\ge2\) are strict and a vertex with a unique equal neighbor cannot incur a direct low charge by the insertion to that neighbor. This last step does not require a seven-vertex ending path to the sender.

The degree-four comparisons in the equality argument now apply without any further readiness assumption. In particular all degree-four nonpeaks have a six-vertex ending path. Every degree-five vertex has five degree-four neighbors, necessarily nonpeaks, so appending the degree-five vertex to such a prefix proves its readiness. For completeness, there are at least two maxima. The comparisons for \(g=6\) are strict outside \(b=t=1\), including the cases of receiving another vertex's shortfall. With \(b=t=1\) the unique equal neighbor other than an end peak is a nonpeak by the forced-prefix argument. The degree-four nonpeaks therefore pair up and each has a unique degree-five neighbor. Their number is \(5n_5\), so \(n_5\) is positive and even. Each of them misses another maximum and is ready. The degree-four peaks are already ready. At equality every cubic vertex has only one high neighbor, since cubic components other than rows, \(Y\) and \(Z\) leave a strict surplus. All such vertices and all lows are ready as shown earlier for three or more high peaks. This establishes readiness, so the companion count proves the full necessary degree vector
\[
                   (n_2,n_3,n_4,n_5)=\frac n{718}(260,310,140,8).
\]
The structural restrictions do not prove sufficiency of arbitrary choices of the incidences.

[charges.py](charges.py) checks the small-degree numerical comparisons and the two linear counting identities on a basis. These computations are independent of the graph searches.
