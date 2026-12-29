# A lower bound of 10/7 for all orders at least nine

For fixed \(k\ge9\) put \(q=k-1\). In a finite simple undirected graph, call a simple path increasing if its vertex degrees are nondecreasing. A graph is saturated here if it has no increasing path on \(k\) vertices but inserting any missing edge creates one, with both degrees updated. Write \(h(n,k)\) for its minimum number of edges at order \(n\). In the terminology of [Žarko Ranđelović, Problem 15, §5](https://arxiv.org/pdf/2612.26514#page=12), the following bounds hold.
\[
 \boxed{\quad \frac{10}{7}\le \lim_{n\to\infty}\frac{h(n,k)}{n}
                       < \frac{60}{41}\qquad (k\ge9).\quad}
\]

The lower bound follows from the stronger finite assertion \(7e(G)\ge 10|G|\) for every **ready** saturated graph at these orders. Here a vertex is ready if raising its degree label alone by one, leaving the edges unchanged, gives an increasing path on \(q\) vertices ending there or one on \(q+1\) vertices anywhere. Readiness of a graph requires this at every vertex. We use the ready-component theorem in [R] identifying the limit with the infimum of the densities of connected ready saturated graphs, and the [tree construction](PROOF.md) for the upper bound. No claim about the finite lower error for arbitrary saturated graphs is needed.

The proof adapts the cubic structure and the assignments through isolated vertices of degree two from the order-eight analysis [E]. The gain over the \(27/20\) bound of [B] uses the longer forced paths of cubic vertices, a redistribution of their surplus and a bound on the costs of high vertices with short continuations. In particular a high vertex with a continuation of order four is now cheaper than one with a longer continuation. All three internal references are identified at the end.

## Path constraints

Work in a ready saturated graph. Let \(g(v),s(v)\) be the maximum orders of increasing paths ending and starting at \(v\), respectively. A path ending at a strictly lower neighbor can be prepended to any path starting at \(v\), by disjointness of the label ranges.

A peak has no strictly higher neighbor. Its raise enables no new increasing step, so \(g(v)=q\) at each peak. Every such path contains every equal-degree neighbor of its endpoint, since an omitted one could be appended. For two nonadjacent peaks of equal degree one has a \(q\)-vertex path to one avoiding the other. Indeed the inserted edge must be used last, and its prefix works with the old labels.

If \(u\) is the only strictly higher neighbor of \(v\), then
\[
            d(u)=d(v)+1,\qquad g(u)\ge q-1.                         \tag{1}
\]
In fact \(g(v)\le q-1\), and after the raise the only possible newly enabled step is \(u,v\), necessarily last. We get \(q-1\) vertices through \(u\) avoiding \(v\). Further, if \(p\ne u\) is a peak of degree \(d(u)\), the prefix can avoid both \(v,p\). Insert \(vp\), which was missing by uniqueness. The raised peak can only occur last. If the new edge is used it needs a prefix of order \(q\) through \(v\), requiring \(u,v\). Otherwise a new step \(u,v\) is again necessary and final.

There are no isolates by readiness. A cycle on degrees at most two would be a whole component of order at most \(q\), contradicting saturation for an internal nonedge or readiness for a triangle. In the resulting paths on degrees one and two, a degree-two vertex between two degree-two vertices cannot have a path to it containing both those neighbors, contradicting the peak condition. An edge of two leaves fails readiness. Any other leaf would require a degree-two neighbor by (1), which cannot have a prefix of order \(q-1\) since three consecutive degree-two vertices are impossible. Thus the minimum degree is two. Call the degree-two vertices low. They induce pairs and isolated vertices, and each paired low vertex has a cubic neighbor by (1).

### Cubic components and rows

Let \(C\) be the graph induced by the degree-three vertices. At most two low vertices precede a cubic segment. We give the details of the peak exclusion of [E] for the present range.

* A cubic peak cannot touch a vertex of degree one in \(C\). A path of order \(q\) to the peak must include this neighbor, necessarily penultimate with at most two lower predecessors. If the peak touches a cubic nonpeak, the latter therefore has two cubic neighbors and one higher neighbor. Call a vertex of this latter type an interior vertex. A path to the peak of order \(q\) must have the adjacent interior vertex penultimate. It cannot start there, since reversing an all-cubic path and appending the higher neighbor would give order \(q+1\), and otherwise it must use both cubic edges of this interior vertex.
* Following the path backwards forces the entire chain of interior vertices by the same reasoning. If it reaches another peak, each of these peaks needs the other in every path of order \(q\) to it. They must therefore be adjacent. But now the final segment \(w,f_1,\ldots,f_t,v\) between peaks can be replaced by \(w,v,f_t,\ldots,f_1\), then extended to a higher neighbor of \(f_1\). Returning to the starting peak along the chain is impossible by simplicity.
* Otherwise the chain ends at a cubic nonpeak \(z\) with just one cubic neighbor. Only low vertices can precede \(z\), and the path must contain every cubic neighbor of the initial peak \(v\). Hence the component is a path of order \(m\) from \(v\) to \(z\). Starting with a low neighbor at \(v\) and finishing at a higher neighbor of \(z\) gives \(m+2\le q\). The path to \(v\) forces equality and a paired low neighbor \(x\) at \(z\). Now (1) for \(x,z\) with peak \(v\) requires order \(q-1\) to \(z\) avoiding \(v,x\). Only \(m-1\) cubic vertices and no low entry are available.
* Thus any component containing a peak consists only of peaks, with minimum degree at least two in \(C\) (an isolated cubic peak is also impossible). Suppose \(v\) there has just two cubic neighbors \(a,b\). They must be adjacent, since a path of order \(q\) to one avoiding the other must include \(v\) penultimately with at most two earlier vertices. Both have third cubic neighbors. Indeed if \(a\) lacked one, a path to \(b\) of order \(q\) must use \(a,v\), which attach to the rest only via \(b\), giving order at most five. Likewise for \(b\).
* If their third neighbors coincide at \(z\), apply the nonadjacent peak test to \(v,z\). Avoiding \(z\) traps the cubic segment ending at \(v\) in the triangle. Avoiding \(v\) forces \(a,b\) in the path to \(z\), again giving at most three cubic vertices. If the third neighbors differ, let \(b'\) be the one at \(b\) and test \(a,b'\). A path to \(a\) avoiding \(b'\) must include \(v,b\), which then attach only via \(a\). A path to \(b'\) avoiding \(a\) must include \(b\), approachable at the cubic level only via \(v\). Both bounds are again at most five.

Consequently whole cubic components of density \(3/2\) may be set aside. All remaining components of \(C\) are paths (including singletons) and cycles, with a higher neighbor at every vertex.

A paired low vertex \(x\) has a cubic neighbor \(a\) that must end a path of order \(q-1\) avoiding \(x\). Thus \(a\) is an endpoint of a cubic path of order at least \(q-3\). Starting with the mate and \(x\), traversing this path and appending a higher neighbor gives the reverse inequality. The prefix to \(a\) needs two lows at the opposite end, from another pair. Call such a cubic path a **row**. Its \(m=q-3\ge5\) vertices each have a unique high neighbor (high means degree at least four), of degree four by (1).

## Weights and cubic assignments

Give each vertex weight \((7d-20)/2\). The sum is \(7e-10n\). Each high vertex gives one to each neighbor below degree four, retaining
\[
                    \tfrac52(d-4)+r,                                  \tag{2}
\]
where \(r\) counts its high neighbors. Charge three for a paired low at its cubic neighbor and \(3/2\) for each isolated low incidence at either neighbor. Thus a high vertex still owes \(1/2\) at a direct isolated low incidence. A cubic vertex with \(h\) high, \(i\) isolated low and \(p\) paired low neighbors now has
\[
                    1/2+h-3i/2-3p .
\]

Each row has balance \(3m/2-6\ge3/2\). Refund \(3/4\) to the high neighbor of each end. Each such high vertex has \(s=1\), by the prefix of order \(q-1\) at the end.

Let \(Z\) denote the singleton cubic components with two low neighbors, and \(Y\) the vertices in two-vertex cubic components with a low neighbor at each end. Each \(Z\) has a deficit of \(3/2\), assigned as \(3/4\) per low incidence. Each \(Y\) balances. For \(v\in Z\cup Y\) let \(U(v)\) denote its unique high neighbor, of degree four with \(g\ge q-1\) by (1). Denote the cubic partner of \(y\in Y\) by \(\bar y\).

Every other cubic component outside rows can cover \(3/4\) per isolated low incidence to pay a possible deficit on its far side. It can also refund \(3/2\) to **each** high neighbor of each cubic vertex with \(g=q-1\). Indeed a singleton with at most one low neighbor retains at least one, and an end of a nonsingleton path retains zero with a low neighbor or \(5/2\) without one. An internal or cycle vertex retains \(3/2\). These cover the low costs, since a two-vertex path outside \(Y\) has an end without a low neighbor. For the refunds, at most one low can precede a cubic segment outside rows. Paths and cycles have order at most \(q-1\) by appending a higher neighbor. At order \(q-1\) there is no low entrance, and a cycle refunds at each vertex. On a path only the ends can supply \(q-1\), and its internal vertices cover the one extra unit needed beyond the two end balances. At order \(q-2\) only a path end can qualify. The \(q-4\ge4\) internal vertices pay at least six in total, enough for the two possible low costs and one refund at each end. An end with a second high neighbor covers the extra refund itself.

## Costs at high vertices

An isolated low \(x\) must have a cubic neighbor, since otherwise raising it enables no step and cannot give a long prefix. After the preceding payments only the following cases need consideration. In them a path through the raised \(x\) has at most four vertices up to and including \(x\), so readiness needs a continuation after entering \(x\) from a cubic neighbor. Before \(x\) there are at most two vertices via \(Z\), three via \(Y\).

1. Between \(Z\) and a high vertex \(u\), necessarily \(s(u)\ge q-2\). Charge \(1/4\) through the \(Z\) to its high neighbor and one directly to \(u\). Between \(Y\) and \(u\) we have \(s(u)\ge q-3\) and charge \(1/2\) to \(u\).
2. Between two \(Z\)'s charge \(1/4\) via each to its high neighbor. The remaining one is divided equally between the distinct qualifying high vertices on the two sides, where qualification requires \(s\ge q-3\).
3. Between \(v\in Z\) and \(y\in Y\) charge \(1/4\) through \(v\). Divide the remaining \(1/2\) equally among the distinct qualifying vertices from the following list.
\[
         U(v)\ (s\ge q-4),\qquad U(y)\ (s\ge q-3),\qquad
         U(\bar y)\ (s\ge q-4).
\]
Two \(Y\)'s require no payment.

The lists exhaust the ways to continue through the second cubic neighbor to the first high vertex, so there is a qualifying vertex whenever required. Use one qualifying incidence for each share. A sole qualifying vertex in cases 2 and 3 cannot be a peak. Insert the edge from \(x\) to that peak. It would be last if used and would give order at most five. Without this edge the path must still enter the raised \(x\) from a cubic neighbor. The raised peak cannot start the required high segment because it now has no successor. If another vertex starts the segment, undoing the peak's raise preserves the segment, contradicting uniqueness.

The following bounds are per lower neighbor, before subtracting any refunds.

| Condition | Peak | Nonpeak |
|---|---:|---:|
| \(s\le3\) | 1/2 | 1/2 |
| \(s=4\) | 1 | 3/2 |
| \(s\ge5\) | 3/2 | 5/2 |

Indeed with \(s\le3\) only the two quarter charges via a \(Z\) can occur. With \(s=4\) only case 3 can add to those, at most \(1/4\) per low for a peak and \(1/2\) otherwise. With larger \(s\), case 2 adds at most \(1/2\) or one respectively per low. A \(Y\) incidence can be charged via either partner's low, totaling at most one. Direct charges cost at most one and require \(s\ge5\). Every positively charged lower neighbor has \(g\le3\). If \(g\le q-2\) at the high vertex itself, or its degree exceeds four, only direct charges occur by (1).

## Paying the costs

### Vertices of degree at least five

Each such vertex sends \(3/2\) to each degree-four neighbor, or two instead if that neighbor has only one high neighbor and its lower charges exceed \(5/2\). Call the latter neighbor special.

A special vertex \(w\) must have \(s(w)\ge5\). Indeed its only high neighbor \(u\) has strictly higher degree, so for \(s(w)\ge3\) we have \(g(w)\le q-2\), and hence only direct charges. Smaller \(s(w)\) could not cause the stated excess. Thus there are three direct low charges. By (1), \(u\) has degree five and \(g(u)\ge q-1\). It cannot be a peak. Insert the edge from one of the directly charged lows \(x\) to \(u\). Its other neighbor besides \(w\) lies in \(Z\cup Y\). If \(u\) were a peak, the raised \(u\) could only be last. A new path would have at most four vertices through \(x\), then at most \(w,u\), impossible. Since \(s(u)\ge4\) while every strictly higher neighbor is terminal by \(g(u)\ge q-1\), it has at least one equal neighbor as well as a higher neighbor.

At a vertex of degree five let \(j\) count neighbors of degree at least five and \(t\) those of degree four, so \(r=j+t\). Its budget is \(5/2+j+t\).
* At \(j=0\) there are no direct charges or special neighbors and \(3t/2\) is affordable.
* At \(j=1\) there are no special neighbors. Costs are at most \(3t/2+4-t\), giving at most \(1/2\) shortfall, only if \(t=0\) and there is a direct charge. Pass the shortfall to the one neighbor of degree at least five. If this recipient has degree five it has \(j\ge2\), since with \(j=1\) at both vertices the sender would have \(s=2\).
* At \(j\ge2\) the total including incoming shortfalls is at most \(2t+5-j-t+j/2\), affordable since \(3j/2\ge5/2\).

At degree \(d\ge6\) there are no special neighbors, and \(3/2\) per high neighbor covers all transfers, including incoming shortfalls. Without direct charges this is affordable by (2), since \(5(d-4)\ge d\). With direct charges at least one high neighbor is an increasing successor of degree at least \(d\). It receives no transfer and cannot be a degree-five vertex passing a shortfall. Then \(3(r-1)/2+d-r\le 5(d-4)/2+r\) for \(d\ge6\).

### Degree-four peaks

The budget is \(r\) at a peak. If \(r=0\), its path of order \(q\) needs a cubic predecessor with \(g=q-1\). Outside a row that input refunds \(3/2\), enough for the remaining three slots since \(s=1\). A row-end input entails a second such input **or** an input outside rows with \(g=q-1\), as follows.

Write the row with its attached low vertices as \(x,a_1,\ldots,a_m,y\), and let \(u\) be the high neighbor of \(a_m\). Insert \(xa_m\). A path using the inserted edge has at most \(m-1\) vertices before \(x\) (the mate or a segment of \(a_{m-1},\ldots,a_1\)), then \(x,a_m,u\), too few. Without this edge the new step \(a_1,x\) also stops too early. Hence the new path ends with \(u,a_m\), and its prefix of order \(q\) through \(u\) avoids \(a_m\) and works with the old labels. Indeed the only other changed label is at \(x\), which cannot have been entered from \(a_1\). This gives the second input. Two row refunds suffice for the other two slots.

If \(r=1\) and the high neighbor is another peak, that neighbor's \(q\)-path needs the given peak penultimately, so also has no other high neighbor. Both have \(s=2\), and each needs a lower input of order \(q-2\) to supply the other peak. This input is uncharged, leaving at most two costs of \(1/2\). If the neighbor is a nonpeak, call the peak an end peak and pass its shortfall to that neighbor. It is at most \(1/2,2,7/2\) according as \(s\le3,s=4,s\ge5\).

At \(r=2\) a shortfall is at most one and needs \(s\ge5\) and both lower neighbors positively charged. Call such an overdrawn peak short. Pass the shortfall to one adjacent nonpeak if possible. Otherwise its two high neighbors \(a,b\) are peaks and must be adjacent. A path to one avoiding the other would have to use the short peak penultimately with at most three earlier vertices. Both \(a,b\) have \(r\ge3\). If \(a\) had just two high neighbors, a path of order \(q\) to \(b\) must include \(a\) and the short peak, which attach at high level only via \(b\). Then \(b\) has no further high neighbor, forcing \(s\le3\) at the short peak. Split the shortfall equally between \(a,b\). At \(r\ge3\) the surplus is at least \(r-3(4-r)/2\ge r/2\), covering all such payments.

### Degree-four nonpeaks

For a nonpeak \(w\) write \(b\ge1\) for the number of higher neighbors, \(\ell\) for adjacent end peaks, and \(t\) for the other degree-four neighbors. Thus \(r=b+\ell+t\). The budget after transfers is at least
\[
                           5b/2+\ell+t.                              \tag{3}
\]
An adjacent end peak \(h\) satisfies \(s(h)\le1+s(w)\), and its \(q\)-path forces \(g(w)=q-1\). A short peak can cost at most one per incidence.

First let \(g(w)=q-1\), so all strictly higher neighbors are terminal. For \(s(w)\le2\), the costs are at most \((4-r)/2+\ell/2+t\), covered by (3). If \(s(w)\ge3\), then \(t\ge1\) as a continuation of at least three vertices needs such a neighbor. For \(s(w)=3\), the costs are at most \((4-r)/2+2\ell+t\), still covered since \(b,t\ge1\) and \(\ell\le2\).

Suppose \(s(w)\ge4\). The worst charges are
\[
                    5(4-r)/2+7\ell/2+t.                              \tag{4}
\]
The budget (3) less this amount is \(5b+5t/2-10\). Thus only \(b=t=1\) needs discussion. Let \(p\) be the one equal neighbor other than end peaks. A continuation of order at least four must go through \(p\). Any prefix to \(w\) avoiding \(p\) comes directly from below or through an end peak, and can be concatenated with that continuation. Indeed the continuation after \(w\) cannot visit any of these end peaks, whose sole high neighbor is \(w\). Thus such a prefix has order at most \(q-3\). Moreover, any simple path of degree-four vertices from \(w\) to \(p\) must use their edge, since all the other equal neighbors of \(w\) are leaves in the degree-four graph.

Every path of order \(q-1\) to \(w\) therefore uses \(p\) penultimately. The vertex \(p\) is not a peak, for a \(q\)-path to it would need to contain \(w\) penultimately, contrary to this prefix bound. Also \(g(p)\ne q-1\), since such a path must contain \(w\) (otherwise append \(w\) and its strictly higher neighbor), again penultimately, requiring \(q-2\) through \(w\) avoiding \(p\). In both arguments \(w\) cannot occur earlier, as it has no equal neighbors except \(p\) and end peaks. Consequently
\[
                              g(p)=q-2 .
\]
In particular \(p\) is not a short peak, so it charges nothing to \(w\). Omitting the \(t=1\) cost in (4) leaves a shortfall of at most \(3/2\). Pass this to \(p\).

Finally at any nonpeak with \(g\le q-2\) there are no adjacent end peaks and only direct lower charges, at most one per incidence. Each equal neighbor costs at most \(3/2\), including the preceding shortfalls, since a neighbor sending one is not a short peak. For \(b\ge2\) or \(b=1,t\ge1\) the budget suffices by
\[
               4-b-t+3t/2\le5b/2+t.
\]
At \(b=1,t=0\) there are at most three direct charges, and the special transfer increases the budget to three whenever necessary. This exhausts all costs. Summing proves \(7e(G)\ge10|G|\).

## Checks and scope

At \(k=9\) a row has five cubic vertices and exactly \(3/2\) surplus before refunds. The threshold \(q-4=4\) allows the mixed \(Z,Y\) assignment at continuation order four, but not the two-\(Z\) assignment. These two boundary conditions are why the argument starts here.

For the five rows of cycles in the construction of [B] let \(m=q-3\). There are \(5m\) low subdivision vertices, \(5m\) cubic singletons in \(Z\), \(5m\) degree-four cycle vertices and \(m\) degree-five hubs. Thus \(7e-10n=7(25m)-10(16m)=15m\). Each degree-four vertex qualifies on both incident subdivisions via its cubic neighbor, has three high neighbors, receives \(3/2\) from its hub and pays \(3/2\) via its singleton. Its surplus is three, and the hubs balance, giving exactly the same total. The upper construction is consistent with the lower bound. The numerical limit for general \(k\ge9\) remains open here.

The optional check `python3 -B -O balances.py` verifies 1,929 local budget inequalities and 25 upper-construction identities. It includes cubic paths at \(8\le q\le32\), the degree-four and degree-five budget cases, and examples at degrees six through twelve. It checks arithmetic only. The path arguments and the unbounded ranges follow from the proof above.

## Sources

* [R] [A reduction to repeatable graphs](../PROOF.md), main claim and packing reduction.
* [B] [Bounds and a component criterion for degree-monotone path saturation](../bounds/PROOF.md), upper bounds from three or four degree levels and the general \(27/20\) lower bound. Its construction develops the cycle idea of [A. Davoodi, §5.3](https://arxiv.org/pdf/2612.23384#page=8).
* [E] [The density for degree-monotone paths of order eight](../eight/PROOF.md), structure below degree four, two inputs at a row end's hub, and the high-vertex accounting. The present proof changes the weights, refunds, continuation thresholds and shortfall estimates for larger orders.
