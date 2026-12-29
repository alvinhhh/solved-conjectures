# The uniform starting order is 157

Consider Žarko Ranđelović's [Problem 15](https://arxiv.org/pdf/2612.26514#page=12). Write \(h(n,8)\) for the minimum size of a simple graph of order \(n\) without a simple nondecreasing degree path of order eight, in which every nonedge insertion creates one after recomputing degrees. Put
\[
 C=\lceil1025n/718\rceil,\quad a=718C-1025n,\quad
 (c_0,c_1,c_2,c_3,c_4)=(0,136,252,168,84).
\]
Using the local results cited below, the formula
\[
 h(n,8)=C+\mathbf 1_{a<c_{a\bmod5}}
\]
holds for **every \(n\ge157\)**. At 156 it predicts 223, but \(h(156,8)=224\).

The [full count](ALL.md) proves the formula from 364 and gives the incidence classification. The low-degree results in the [finite reduction](PROOF.md) are due to Akbar Davoodi, [Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3). We use the ordinary groups and stars of the [existing construction](STARS.md), with different arrangements of the rows, to shorten the necessary blocks. The [arithmetic argument](PROGRESSIONS.md) gives a short representative of every allowed excess and a second proof of the lower-bound calculation.

## Seven additional blocks

Here is a specification of the graphs built by [the insertion checker](small_witnesses.py). All indices start at zero. Different vertex types have disjoint labels. Use the parameters \((M,S,P,J,b,F,v)\) below and put
\[
 K=(2M+4S)/5,\qquad R=J+v,\qquad A=R-b.
\]
The last column counts missing edges. The program takes the same parameters in the order \((M,S,P,J,v,b,F)\).

| \((M,S,P,J,b,F,v)\) | Order | Size | Excess \(718e-1025n\) | Insertions |
|---|---:|---:|---:|---:|
| 1,2,0,4,1,1,0 | 139 | 199 | 407 | 9392 |
| 1,2,2,2,0,1,4 | 158 | 226 | 318 | 12177 |
| 3,1,2,2,0,1,1 | 163 | 233 | 219 | 12970 |
| 3,1,0,4,1,1,0 | 165 | 236 | 323 | 13294 |
| 3,1,2,2,0,1,2 | 170 | 243 | 224 | 14122 |
| 3,1,0,4,1,1,1 | 172 | 246 | 328 | 14460 |
| 3,1,2,2,0,1,3 | 177 | 253 | 229 | 15323 |

**Groups.** Subscripts at \(B\) are modulo \(K\). For each \(i<M\), join \(w_{i,0},w_{i,1}\) together, join each \(w_{i,j}\) to \(B_{2i+j}\), and join \(h_{i,a}\) to \(w_{i,\lfloor a/2\rfloor}\) for \(0\le a<4\). For each such peak with \(a<3\) or \(i<F\), add one neighbor \(Y_t\), indexed consecutively by \((i,a)\). Match the first half of the \(3M+F\) vertices \(Y_t\) to the second half in order.

For \(i<S\) put \(m=2M+4i\). Join \(C_i\) to \(B_m\) and to arms \(W_{i,j}\) for \(j=0,1,2\). Join each arm to \(B_{m+1+j}\) and \(h_{M+i,j}\). Its last neighbor is \(h_{M+i,j+3}\) if \(3i+j<P\), and a new \(U_{i,j}\) otherwise.

At each \(h_{i,a}\) complete the degree to four with new neighbors \(z_{i,a,k}\) numbered consecutively from zero there. Order these vertices cyclically by \((k,a,i)\), placing one new degree-two vertex between each consecutive pair.

**Rows.** Take paths \(r_{i,0},\ldots,r_{i,5}\) for \(i<R\). Join \(r_{i,0}\) to \(r_{i+1,5}\), and both \(r_{i,1},r_{i+1,4}\) to \(A_{i\bmod A}\), with row indices modulo \(R\). Match \(D_0,D_1,\ldots,D_{J-1}\) consecutively in pairs. Use the following interior assignments.

* For \(J\ge4\), join \(D_i\) to \(r_{i,2}\) and \(r_{(i-3)\bmod J,3}\). For the remaining rows in increasing order assign columns 2 then 3 to the largest index \(A_i\) still below degree four, updating after each edge.
* For \(J=2,R=3\), give \(D_0\) positions \((0,2),(1,3)\) and \(D_1\) positions \((0,3),(2,2)\). For \(J=2,R\ge4\), assign position \((i,2)\) to \(D_{\lfloor i/2\rfloor}\) for \(0\le i<4\). In both cases assign every unassigned interior in row \(i\) to \(A_{(i-2)\bmod R}\).

**Connections.** List unused slots to degree four first at the \(A_i\) and then the \(D_i\), in increasing index order within each type. Join a new \(q_j\) to each successive slot. Make a list starting with the \(Y_t\) in order and followed by each \(U_{i,j}\) twice in lexicographic order. Connect entry \(t\) to \(q_{\lfloor t/2\rfloor}\) through a fresh low \(y_t\). The list length is \(3M+F+2(3S-P)=2(3J-4b)\), twice the slot count.

**Verification.** Run `python3 -IBO small_witnesses.py`. The program constructs each simple graph and checks connectivity, the degrees and the edge count. From each start it tests every simple nondecreasing path up to order eight, rejecting any of order eight. It then raises each vertex label separately by one and records a seven-path ending at that vertex or an eight-path through it.

For each of the 91,738 missing edges the checker inserts the edge and recomputes both endpoint degrees. The certificate of an endpoint of smaller degree, choosing one in a tie, still works if the other endpoint is absent from its path. A seven-path then extends by the new edge. For interference it searches through either endpoint by growing a simple nondecreasing path backward and forward. In every case it checks that the resulting witness has eight different vertices, follows seven edges and respects the updated degree comparisons. Thus the verification uses an explicit path for each insertion, including those that can succeed without traversing the new edge.

For all \(n\ge157\), the [five progressions](PROGRESSIONS.md) now give \(h(n,8)=C\) when \(a\ge c_{a\bmod5}\). The [two adjacent bounds](CUTOFF.md) give \(C\le h(n,8)\le C+1\) for \(n\ge34\).

## Applying the converse below 364

Write \(D=718e-1025n\) and \(q_0=7e-10n\), so \(718q_0=7D-5n\). Suppose \(n\ge34\), \(e=C\) and \(a=D<c_{a\bmod5}\). Then \(1\le D\le247\) and \(q_0<0\). Indeed \(q_0=0\) gives \(5\mid D\). If \(q_0\ge1\), then \(D\equiv-q_0\pmod5\) and \(D>718q_0/7\). For \(q_0=1,2\) this exceeds respectively 84 and 168, and for \(q_0\ge3\) it exceeds 247. Thus \(5n\ge718+7D\ge725\) and \(n\ge145\).

A high vertex has degree at least four, and a peak has no strictly higher neighbor. For \(n\ge145,D\le247\), the [finite estimates](PROOF.md) exclude maximum degree at most three by \(n\le46\), and at most two high peaks by \(2D\ge60n-4220\) when the maximum degree is at least four. In the remaining case, maximum degree four gives \(q_0\ge0\), which is impossible under the strict condition above.

When the maximum degree is at least five, the structural argument in [the full count](ALL.md) applies for \(n\ge145,D\le247\). In the opening reduction of [the upper degree classification](APEX.md) replace the order-based exclusions by the two finite estimates above and the hypothesis on the maximum degree. Its remaining steps use the local budget \(12D\le2964\), including the 504 allowance in the single-six case. In [the lower reduction](LOWER.md) the order condition likewise serves to enter the accounting with at least three high peaks and maximum degree at least five. The local arguments invoked for the six use their reduced allowance. The [cubic](CUBIC.md) and [cluster](CLUSTERS.md) arguments then use these inputs and the same budget. Thus equations (1)–(6) in the full count hold with these substitutions, giving \(D\ge c_{D\bmod5}\), a contradiction.

This proves the formula for \(n\ge157\). It also forces \(h(n,8)=C+1\) at every \(n\ge34\) where \(a<c_{a\bmod5}\). Below 157 this condition occurs precisely at 145 and 152.

## The obstruction at 156

Two [ready blocks](PROOF.md) of order 36 and four of order 21 give 156 vertices and 224 edges. The representative for excess 214 above has order 874, so it cannot be used at 156.

Suppose \((n,e)=(156,223)\), so \(D=214\) and \(q_0=1\). The two finite exclusions above still hold.

### Maximum degree at least five

Use the counts and table of [the full count](ALL.md) as justified above. In their notation \(214=B+5v\). The only possible \(B\)'s are 84 and 214. The first forces \(v=26\) and is impossible since \(R\ge v\) and the rows alone take \(6R\) vertices, with high vertices still needed. Hence \(v=0\), \(S=1\), and \(T=h=b=K=0\), where here \(K\) counts triangle groups as in ALL.md. The remaining budget is
\[
 208P+1144F+1218D_p+520D_s+698d-252u=1560.
\]
With \(P\le3,F,D_p\le2,D_s\le5,d\le6,u\le d\) and the three congruences (5) of [the full count](ALL.md), [the budget check](short_orders.py) gives just
\[
 (P,F,D_p,D_s,d,u)=(2,0,0,0,2,1),\ (2,1,0,0,0,0).
\]
In both cases \(w=0,y=u\), \(Y_*=3M+1\), \(Q=3J-u\), \(d=2u\). Substituting into \(d=Y_*+2(3-P)-2Q\) yields \(2J=M+1\). Also \(5\mid 2M+4\), and \(J\) is even. Hence \(M\equiv3\pmod{20}\). Already \(M\ge23\) would give more than 156 vertices using the \(6M\) high group vertices and \(3M+1\) paired cubics. Thus \(M=3\) and \(R=A=J=2\).

There are two rows of six vertices each, two isolated high hubs \(A_i\) in the high subgraph and two matched hubs \(D_i\). Here a row has two low ends surrounding its four cubic vertices. The four cubic ends split two apiece between the \(A_i\) and the four interiors two apiece between the \(D_i\), by the two-input bounds of [the full count](ALL.md). The four lows form a matching. In each of these three splits there are only three choices up to hub names, specified by the partner of the first position. Even allowing a low pair in one row gives just 27 cases.

Run `python3 -IBO two.py` for the [local path test](two.py). Number the two row paths 0–5 and 6–11, the isolated hubs 12,13 and the matched hubs 14,15. For a missing edge among these 16 vertices, insert it, using the new row degrees and the full hub degrees four plus any raise. Any new eight-path must visit this set. It cannot leave, since the only external neighbors are cubics at hubs. Before entering through a hub it can use at most three vertices, since those cubics are singletons or members of a cubic pair, with only isolated lows below. Thus it suffices to extend from every row vertex and from every hub with three fictitious predecessors, ignoring any restrictions on that prefix. This overestimate also covers paths starting at a hub. The checker exhausts simple nondecreasing extensions up to order eight. The first insertion giving no such path in lexicographic order has the following distribution.

| Missing edge | Cases |
|---|---:|
| 0,2 | 6 |
| 0,3 | 6 |
| 0,4 | 7 |
| 0,12 | 6 |
| 2,15 | 2 |

This excludes every assignment, independently of the remaining graph.

### Maximum degree four

We strengthen the maximum-degree-four calculation of the [finite reduction](PROOF.md) just at \(q_0=1\). Recall its weights \(7d-20\), totaling \(2q_0=2\). The lows have degree two, every cubic has a high neighbor and the rows account for all paired lows. All lows are ready. Write \(r\) for the number of high neighbors at a high vertex and \(s\) for the longest increasing path order starting there.

Here are the specific charge bounds from that calculation. All cubic components and lows balance or have surplus after payments. At high vertices the budget is \(2r\) with charges per lower neighbor at most three, at most \(3/2\) for \(s=3\) and zero for \(s\le2\). For \(r=0,1\) there is no charge, including when the adjacent peak lacks an ending path of order seven. A deficit at \(r=2\) is at most two and requires two adjacent high neighbors both having \(r\ge3\). Transfer one unit from each such neighbor to the deficient vertex.

If any vertex has \(r=4\), it retains at least four even after transfers. At \(r=3\) a vertex has at least three before transfers and can make at most two transfers, since each recipient of degree two in the high subgraph needs a common neighbor with \(r\ge3\). Hence all residuals are nonnegative. To get total two with any \(r=3\), there must be transfers, at least two such vertices, and exactly two, each paying twice. They are adjacent and share the same two deficient neighbors. This high component is a diamond. Every vertex starts a four-vertex high path. Thus an increasing path entering it has at most three lower vertices before entry. A seven-path to either of the nonadjacent tips avoiding the other is impossible, since at most three high vertices remain. This contradicts the nonadjacent-peak insertion test of the [finite reduction](PROOF.md).

Now all high components are paths or cycles. A nontrivial path has two ends retaining two each. A triangle has \(s=3\) throughout and retains at least one per vertex. On a longer cycle the two neighbors of any vertex \(u\) are nonadjacent. A seven-path to one avoiding the other must include \(u\), else it extends to \(u\). It must use \(u\) penultimately, with five lower vertices before it, impossible since \(s(u)\ge3\). Thus the high vertices are independent.

For completeness, consider the remaining lower balances in this independent case. After the basic transfers each cubic has balance \(1+2h-3i-6p\) for numbers of high, isolated low and paired low neighbors \(h,i,p\). A direct high neighbor of an isolated low still owes one, and a singleton cubic with two lows (type \(Z\)) needs \(3/2\) per incidence. Rows balance. A pair with one low per end (type \(Y\)) balances. In the absence of high edges none of the low cases \(Z,Z\), \(Z,Y\), \(Z,\mathrm{high}\), \(Y,\mathrm{high}\) is possible, by the suffix requirements of the [finite reduction](PROOF.md). Two high neighbors also cannot make a low ready. Consequently every remaining cost can be paid at the other cubic component incident with that low, at most \(3/2\) per incidence. Reserving that amount even when unnecessary gives the following lower bounds.

* Every cubic cycle retains at least nine. A nonrow path with at least four vertices retains at least \(3(m-2)-3\ge3\) for order \(m\), since internal vertices have balance three and ends have zero or five. A path of two or three cubics with an end lacking a low retains at least \(5-3/2>2\). A singleton without a low retains seven. All these cases are excluded.
* A three-cubic path with a low at each end cannot meet \(Z\) across such a low. Raising that low gives at most \(4+1+1+1=7\) vertices through the path first, or \(2+1+3+1=7\) in reverse order of the two cubic sides. A direct high neighbor is also too short. In both cases a seven-path ending at the low is impossible, with at most four predecessors. These bounds use the fact that the high vertices are terminal and the only newly enabled incoming steps are from cubics. Thus no payment is needed at either end, leaving three from the middle, again impossible.
* A singleton with one low cannot make that low ready with any remaining opposite neighbor. Each cubic side has order at most two, with at most one preceding low and one terminal high, giving at most seven through the raised low, and at most four ending there. This argument also excludes any low between two remaining short cubic sides, including two \(Y\)'s.

All nonrow components with lows are now excluded. Only rows remain at the cubic level, with no isolated lows and no high edges. Their balance together with the high vertices is exactly zero, contradicting two.

Both maximum-degree cases being impossible, [the cutoff](CUTOFF.md) gives \(h(156,8)=224\). Since \(214\ge c_4\), this proves sharpness of the starting order for the stated formula. It does not classify all smaller orders.
