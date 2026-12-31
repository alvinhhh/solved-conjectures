# Finite bounds from order twelve on

For [Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12),
\[
           h(n,k)\ge\left\lceil\frac{1415n}{972}\right\rceil
           \qquad (k\ge12,\ n\ge57).
\]
In particular \(h(972m,12)=1415m\) for every positive integer \(m\), using disjoint copies of the ready [tree construction](PROOF.md). No assertion about the best cutoff is intended.

Write \(q=k-1\ge11\). We use the notation of [the order-nine and order-ten finite argument](TEN-FINITE.md), in particular \(P\) for the number of peaks of degree at least four and \(s\) for the largest order of an increasing path starting at the indicated vertex. At maximum degree at most three, or \(P\le2\), use \(2e\ge3n-5\) as in [the order-eleven finite argument](ELEVEN-FINITE.md). Then
\[
                   972e-1415n\ge43n-2430>0 .
\]

At \(P\ge3\) and maximum degree at least five, apply [the order-twelve allocation](TWELVE.md). As before, all lows, all cubics with a unique higher neighbor and all degree-four peaks are ready. The special transfer to a four with just one higher neighbor, or a shortfall from a five to its only neighbor of equal or greater degree, requires a direct bill to the paying vertex. The low involved meets a \(Z\), a \(Y\) or a singleton cubic with one low. Inserting from this low to the special four's higher neighbor or to the five's equal neighbor rules out a peak there. Indeed the raised peak would be terminal, and at most four vertices can occur through the raised low, then at most the payer and that peak. Thus the special four misses a higher peak and is ready. The five receiving an equal transfer has a higher neighbor as needed. These are the only additional readiness issues.

## A stronger bound when all high vertices have degree four

Suppose \(\Delta=4,\ P\ge3\). We prove
\[
                              79e\ge116n .
\]
All high vertices are peaks, though some need not be ready. The low and cubic description and the avoidance test for two nonadjacent peaks still hold. An order-\(q\) path to a four must contain every equal neighbor, so a ready four cannot be a cut vertex of the graph of fours.

Give each vertex \(79d-232\), for a total of \(2(79e-116n)\). The weights in increasing degrees are \(-74,5,84\). Let \(r\) be the degree in the graph of fours. Each four pays 21 to each lower neighbor and retains \(21r\) for extras.

A row with its single high neighbor per cubic has \(26(q-3)>148\), enough for the two paired lows. As in [the order-ten finite argument](TEN-FINITE.md), a path of \(m\) cubics with two isolated low incidences has \(26m\) to pay them, and one with one incidence has \(26m+21\). Split equally for two incidences. Call the paths with two incidences and orders 1 through 4 respectively \(Z,Y,M,Q\). Denote the singleton with one incidence by \(T\). The initial contributions are
\[
\begin{array}{c|rrrrrr}
\text{input}&4&Z&Y&M&Q&T\\ \hline
\text{contribution}&21&13&26&39&52&47 .
\end{array}
\]
Here \(4\) means a direct incidence at a four. A path of order at least five with two incidences pays at least 65 per incidence, enough alongside 13. Other paths with one incidence pay at least 73. Since a low cannot meet two fours, the positive remainders are exactly as follows.
\[
\begin{array}{c|rrrrrrrrrrr}
\text{inputs}&4Z&4Y&4M&4Q&4T&ZZ&ZY&ZM&ZQ&ZT&YY\\ \hline
\text{extra}&40&27&14&1&6&48&35&22&9&14&22\\
\min s&9&8&7&6&9&8&7&6&5&8&6
\end{array}
\qquad
\begin{array}{c|rr}
\text{inputs}&YM&YT\\ \hline
\text{extra}&9&1\\
\min s&5&7
\end{array}
\]

Indeed, after raising the low, the path uses at most \(2+m_1+m_2\) vertices before the fours, where \(m_i\) are the two component orders, zero for a direct input. It must reach \(q+1\ge12\), since it cannot stop at the raised low. This proves the thresholds in the table. For a direct input the four pays the whole extra. Otherwise split the extra equally between two distinct qualifying fours adjacent to the components, using one such incidence per selected four. If only one qualified, inserting from the low to it would force a different one to qualify, since the raised four could occur only last. This is exactly the insertion argument in the order-ten finite proof.

No lower slot at a four now needs more than 48 extra. A cubic component can charge its slot for at most two incidences and in each such charge the four pays only half. A \(T\) costs at most 7. Every positive extra requires \(s\ge5\).

If a four has an unready equal neighbor \(b\), the only possible extra bills are direct or through \(T\). In fact a cubic with a unique higher neighbor there would force a prefix of order \(q-1\) avoiding \(b\), extending to order \(q\) at \(b\). Moreover, if every path of fours from the payer avoiding \(b\) or stopping at \(b\) has order at most four, even a direct extra is excluded. Inserting from the charged low to \(b\) would permit at most six vertices up to the raised low and at most four thereafter.
### Paying the extras

At \(r=0\) there are none. At \(r=1\) a ready equal neighbor forces an isolated pair, as in the order-ten finite proof. An unready neighbor leaves only \(T\)-bills, costing at most \(3(7)=21\).

Only a four \(x\) with \(r=2\) can need to pass a deficit to others. Its deficit is at most \(2(48)-42=54\), and then \(s(x)\ge5\). Write \(a,c\) for its two equal neighbors. They must be adjacent. Otherwise avoidance at \(a,c\) forces \(x\) penultimately with entrance from below, impossible since that prefix could instead continue from \(x\) for five vertices counting \(x\).

Both \(a,c\) have internal degree at least three. If \(a\) had only the triangle neighbors, a ready \(c\) would have no further neighbors at this level by non-cutness and \(s(x)\le3\). With \(c\) unready, only \(T\)-bills could remain at \(x\), also impossible.

A vertex \(a\) of internal degree three has at most one such deficient neighbor. Otherwise with two, \(x,y\), the third neighbor \(c\) is the common second recipient. If ready, \(c\) has no exit beyond \(a,x,y\) by non-cutness, contrary to \(s(x)\ge5\). If unready, a path from \(x\) stopping at or avoiding \(c\) has at most four vertices and only \(T\)-bills can remain at \(x\). A vertex of internal degree four has at most two deficient neighbors. Indeed three would require the same fourth neighbor as their common second recipient, trapping the five vertices as a whole component. When \(s\le5\) only \(ZQ,YM\) can cost extra, at most 9 per slot, insufficient for a deficit.

If the recipients both have internal degree three, their third neighbors coincide. To see this, suppose \(c\)'s third neighbor \(v\) differs from \(a\)'s. Test avoidance at \(a,v\). An order-\(q\) path to \(a\) avoiding \(v\) needs both \(x,c\), trapped immediately before \(a\) at this level. One to \(v\) avoiding \(a\) must have \(c\) immediately before \(v\), with at most \(x\) before \(c\) at this level. Both are impossible since \(s(c)\ge4\) through \(x,a\) and the third neighbor of \(a\), and \(s(x)\ge5\). The common third neighbor is unready by non-cutness, since a ready one would trap the four vertices and \(s(x)\le4\). At either recipient all paths stopping at or avoiding this unready neighbor have order at most four. Hence each pays at most 7 on its lower slot.

Divide the deficit equally between like recipients. When they differ, assign the smaller of the deficit and 15 to the vertex of internal degree three and the remainder to the other. At internal degree three the cost is at most \(\max(48+15,7+27)=63\). At degree four the cost is at most \(2(54-15)=78<84\). This proves \(79e\ge116n\). Since \(116/79>1415/972\), the finite result follows.
