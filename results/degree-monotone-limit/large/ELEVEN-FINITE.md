# Finite saturation with paths of order at least eleven

In the notation of [Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12),
\[
             h(n,k)\ge\left\lceil\frac{935n}{644}\right\rceil
             \qquad(n\ge52,\ k\ge11).
\]
In particular \(h(644m,11)=935m\) for every positive integer \(m\), by the [tree construction](PROOF.md) and disjoint union. We do not claim that the cutoff is best. We give a stronger estimate for one maximum-degree case along the way.

## Removing readiness

Put \(q=k-1\). Use the notation, path tests and cases of [the finite argument for orders nine and ten](TEN-FINITE.md). We explain the changes so that the applicability to unbounded \(q\ge10\) is explicit.

* At maximum degree three and \(n\ge52\) the unique-cubic possibility is excluded by \(n\le1+3+3\) in that case. Every contradiction in the incidence argument compares a path of order at most six to \(q\) or \(q-1\). This gives \(2e\ge3n-4\).
* With \(P\le2\) high peaks and maximum degree at least four the proof of \(2e\ge3n-5\) goes through. The sole high peak when \(P=1\) has no equal neighbor since such a neighbor at maximum degree would be a second high peak. The mark count uses \(q\ge8\) only. A row has \(q-3\) vertices with an interior vertex of prefix order below \(q-2\). On an ordinary path each interior has prefix order at most the path order, and an end has at most one extra predecessor beyond that order. The two long cases remain lengths \(q-2,q-1\). In the equality exclusion for \(P=2\), a matched pair with only singleton entrances has prefix order at most four and the raised low in the absence of a matching has at most six vertices in its path. Both are still too short.
* If \(P\ge3,\ \Delta\ge5\), apply [the order-eleven allocation](ELEVEN.md). The finite proof makes every low, every cubic with a unique higher neighbor and every degree-four peak ready. A special four still has a direct payment from a low whose other neighbor is a \(Z\) or a \(Y\). Inserting from this low to its sole higher neighbor rules out a peak there, with at most six vertices possible if it were a peak. The four therefore misses a higher peak and is ready. For the degree-five transfer to a sole equal neighbor, the transferring five has a direct payment as well. Inserting from its low to that equal neighbor rules out a peak as in the finite proof. No degree above five transfers a deficit, and the remaining peak and attachment arguments need readiness only at the indicated degrees. This proves \(644e\ge935n\) in this case.

The first two bounds are sufficient since \(31n>1610\) at \(n\ge52\), and \(322(3n-5)-935n=31n-1610\).

## Maximum degree four with at least three high peaks

In fact for **every** \(q\ge8\) under these hypotheses,
\[
                              11e\ge16n .
\]
Use the same low and cubic structure as in [the finite argument](TEN-FINITE.md), with every low ready. Give each vertex weight \(11d-32\), adding up to \(2(11e-16n)\). A low needs 10, a cubic has 1 and a four has 12. Pay 3 from each four to every lower neighbor, leaving \(3r\) when \(r\) counts its equal neighbors. A row has at least \(5\cdot4=20\), enough to pay for both its paired lows.

At cubic paths of order \(m\) with two isolated low incidences the pool is \(4m\), and with one incidence it is \(4m+3\). Hence each low receives 2 from a singleton \(Z\) with two incidences, 4 from a two-vertex path \(Y\) with two, 6 from a three-vertex path \(M\) with two, 8 from a four-vertex path with two and 7 from a singleton \(T\) with one. All other paths can give 10 per incidence. From these values one gets the following positive remainders and minimum continuation orders.
\[
\begin{array}{c|rr}
\text{inputs}&\text{remainder}&s\\\hline
 4,Z&5&6\\
 4,Y&3&5\\
 4,M&1&4\\
 Z,Z&6&5\\
 Z,Y&4&4\\
 Z,T&1&5\\
 Z,M&2&3\\
 Y,Y&2&3
\end{array}
\]
Indeed the order required after raising the low is at least nine, since it cannot end a path of order \(q\). A prefix through the raised low and the two incident components, before the fours, uses at most two plus the sum of the cubic path orders, with zero used for a direct high neighbor. This gives the last column. In the first three cases the direct four pays the remainder. In the last five cases choose two distinct qualifying fours adjacent to the cubic paths and split equally. Existence follows by insertion at a sole qualifier as in the finite proof. The raised four would be terminal, precluding it from starting the required segment of order at least three.

Thus at most 6 is needed per lower incidence, at most 4 when \(s=4\), and at most 2 when \(s\le3\). At a \(T\) at most \(1/2\) is needed. Every positive incidence has lower prefix order at most four. The unready-neighbor argument of the finite proof applies without change. At a four adjacent to an unready four \(b\), only \(T\) and direct bills can be positive. Even a direct bill is excluded when all paths of fours starting at the paying vertex, stopping at \(b\) if met, have order at most three. Inserting from the charged low to \(b\) would give at most five vertices up to the low and three thereafter.

* At \(r=0\) nothing is billed. At \(r=1\) a ready neighbor forces an isolated pair. With an unready neighbor only \(T\) bills remain, costing at most \(3/2\).
* At \(r=2\) a positive deficit needs both slots positive and \(s\ge4\). By avoidance the two equal neighbors are adjacent. They both have internal degree at least three, for if one has only the triangle neighbors then a ready other neighbor traps the component in the triangle. If instead the other is unready, every path from the deficient vertex avoiding or stopping there stays within the triangle. Only \(T\) bills can remain. This is the same structural argument in both orientations. Divide any deficit between the neighbors, at most \((2\cdot6-6)/2=3\) each.
* At \(r=4\), four shares fit exactly within 12. At \(r=3\), one share and one lower payment need at most \(3+6=9\). With two shares, their two senders have the same third vertex as common second recipient. A third share is impossible since this other recipient has internal degree at least three. If that recipient is ready then the component has order four as in the finite proof, giving at most \(6+2(4-3)=8\). If unready, the only equal steps before it are through one sender, so at most \(1/2+2\cdot3<9\) is needed.

This balances all vertices and proves the stronger estimate. Since \(16/11>935/644\), the finite bound follows. The optional [rational arithmetic check](eleven_costs.py) includes the eight remainders and the comparisons at all three cutoffs.
