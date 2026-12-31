# When the order-twelve bound is attained

For positive \(n\) and \(k\ge12\),
\[
       h(n,k)=\frac{1415n}{972}
       \quad\Longleftrightarrow\quad
       k=12\ \text{ and }\ 972\mid n .
\]
At equality the degree counts in degrees two through five are
\[
                   (360,360,230,22)\frac{n}{972}.
\]
In fact the components induced by the fours are the diameter-eight trees from [the construction](PROOF.md). These necessary conditions do not assert sufficiency of arbitrary connections between the levels.

Since \(1415,972\) are coprime, equality requires \(972\mid n\). The [finite estimate](TWELVE-FINITE.md) applies, and its small-peak and maximum-degree-at-most-four cases are strict. Thus use [the allocation at order twelve](TWELVE.md) with the finite readiness substitutions. We identify the cases in which **all** balances can vanish. A strict surplus anywhere, including within a pooled set of accounts, would make the total positive.

## What can survive outside the fours

Whole cubic components, rows and ordinary paths have strict slack except possibly for singleton cubics with one low, denoted \(T\). For the rows the comparison is \(889>886\). For an ordinary path on two to four vertices with one low the least of the bounds is already \(2(43)+175+2(120)>323\). At three or four vertices with two lows, or at larger orders, the displayed comparisons in the allocation are strict. Singletons without a low have positive balance too. In particular the only cubic components left are cycles, \(T\)'s, \(Z\)'s and \(Y\)-pairs. A cycle refunds 43 per slot.

All degrees from six upward have strict slack, so all fives are peaks. There is no special transfer or shortfall to an equal, by the finite insertion argument. A five with at least two equal neighbors spends at most \(3(280)<1015\). Hence at most one equal neighbor is possible and a pair has \(s=2\), ruling out direct costs above 120 and leaving a surplus. Each five therefore pays exactly 203 per slot. Only fours can receive that much from an isolated five, since a direct bill above 120 requires a long continuation. Call the fives hubs. A nonpeak four has at least \(W=732\) to spend, strictly more if it has two higher neighbors.

## Ruling out other transfers

The small triangles have strict slack, and so do all exceptional recipients. An isolated pair of peaks also has strict slack. An isolated peak needs a lower entrance of prefix order \(q-1\). The only remaining possibility is a cycle of that order. The other necessary input of prefix order at least \(q-2\) is again from a cycle, so even \(2B-2(43)<529\) suffices. A peak with four equal neighbors has strict slack by \(210+2(142)<529\).

A triangle with a short peak between peaks of internal degree three would have four lower slots. If these all attain 400 then the triangle must charge 13 to a nonpeak. Otherwise its own balance is strictly positive. Indeed the next possible bill is at most \((283+400)/2\), losing more than 13.

Consider the nonpeaks other than branches, double attachments and centers.

1. For \(g=q-1\) all displayed estimates are strict except possibly when a constrained neighbor pays for an end and a short neighbor. This exception has exactly one short neighbor and pays no triangle charge. At a constrained neighbor equality requires the end to have at least one \(Z\), since \(311+210<W\) otherwise. The opposite side cannot be a peak of internal degree three by the constrained split argument when its lower slot is a \(Z\). With a different lower slot that peak has strict slack by \(280+210<529\).
2. For \(g\le q-2\), \(j=3\) has strict slack. At \(j=2\) without a center the only possible exact payment needs a lower refund of 244. No remaining cubic component provides this. Among the remaining cases with \(i,j,\ell\), all the estimates are strict except for \(3O=W\) at \(\ell=3\) and a possible single higher neighbor with three lower slots and \(i=j=\ell=0\). In the latter case each bill is \(280,443/2,160\) or \(120\), since a cubic with only one higher neighbor would force \(g\ge q-1\). No three of these sum to 732. Indeed with at most one 280 they total at most 723, and with two they need 172 in the remaining slot.
Consequently a nonpeak paying a triangle charge would have a strict surplus. Indeed, the edge carrying the charge is not a bridge, excluding branches, double attachments, centers and the case \(\ell=3\), and the constrained exception is impossible. So too would a nonpeak paying an ordinary short share unless constrained. A short peak cannot have two constrained sides. The opposite side of a constrained transfer cannot be another constrained vertex processing a different transfer either, since each has a unique short neighbor. The peak alternatives on the opposite side have already been excluded. Thus no constrained exception survives. A peak of internal degree three without a short neighbor has only one lower slot and a surplus. Any remaining short peak would need one of the excluded recipients.

There is no peak of internal degree two with zero deficit and zero surplus. Its lower slots would have to sum to 529. Their possible values lie in
\[
         \left\{283,\frac{683}2,400,\frac{357}2,237,
                       -43,120,280,\frac{443}2,160\right\}.
\]
For a \(Z\), a peak cannot be the only qualifier, so it can receive zero, one or two halves of 117 in addition to its base bill. The other entries cover \(Y\), cycles, \(T\) and the three remaining direct costs. The displayed set is disjoint from its reflection about \(529/2\).

## The forced tree

Two adjacent double attachments cannot occur. Each saving is at least \(489>N\), so even with capping there is a positive balance. More precisely reducing a full branch by at least 489 leaves a cost at most \(M-489\), because \(M>489\), and the resulting sum of the two branches is below \(W\). Two adjacent centers likewise have slack. A prefix through a center's own double attachment gives total savings at least \(459+163>488\) on distinct double attachments. Otherwise three supplying ends give \(489>488\). In the direct-entrance alternative one side saves at least 488 after capping, and a supply from the other side saves at least 163 more.

Every branch must now lead to a double attachment since the other cases with \(i=1\) have been excluded. Every double attachment leads to a center by the same reasoning at \(j\ge1\). A center leads to a remaining nonpeak with \(\ell=3\), called the root. Indeed the other neighbor of an unpaired center is a nonpeak, neither a branch nor a double attachment by the incidence counts. Only the root case can then balance, and all its three equal slots are taken by active centers. Thus no center is inactive. Conversely the three positive payments into each root are \(O\) apiece, the two payments to each center are both \(N\), and the two to each double attachment are both \(M\), by
\[
                  3O=W,\quad O=2N-W,\quad N=2M-W .
\]
Each branch must thus have two bills of \(F\) since \(M=2F-W\). Only ends attain \(F\), with three \(Z\)'s apiece, each at 400. There are no other vertices of degree four. This excludes all \(T\)'s, cycles and \(Y\)-pairs, and every low is between two \(Z\)'s.

For \(t\) trees we have \(t\) roots, \(3t\) centers, \(6t\) double attachments, \(12t\) branches and \(24t\) ends. There are \(72t\) supports \(Z\) and \(72t\) lows. Each of the \(22t\) internal vertices has a hub neighbor and each hub uses five such incidences. Thus \(5\mid t\), giving exactly the counts asserted above. An increasing path uses at most two vertices before reaching the fours, then at most nine fours or eight followed by a hub. The ends are ready peaks requiring order \(q\), so \(q=11\). Conversely, the graphs attaining equality are furnished for every positive multiple of 972 by the finite argument.
