# Uniform prices for the tree ratio

Use [Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). In a ready graph saturated for degree-monotone paths of order \(k\ge14\), write
\[
 q=k-1,\quad D=k-4=q-3,\qquad
 X=\begin{cases}3\cdot2^{a-1}&D=2a,\\2^{a+1}&D=2a+1.\end{cases}
\]
Thus \(q\ge13,\ X\ge48\). We seek to prove the ratio \(\rho=(60X-25)/(41X-12)\) from [the tree construction](PROOF.md). A path has nondecreasing degrees, no repeated vertices, and order equal to its number of vertices. A graph as above contains no path of order \(q+1\), and inserting any missing edge produces one with the new degrees. Raising any one degree by one as a label change must produce a path of order \(q+1\) or a path of order \(q\) ending at the raised vertex. This is readiness.

## Structural inputs

Use [L](LOWER.md), [D9](DEPTH.md), and the [order-twelve](TWELVE.md) and [order-thirteen](THIRTEEN.md) arguments. Recall these consequences. Write \(g,s\) for the maximum path orders ending and starting at a vertex. Across a strict increase \(u,v\) we have \(g(u)+s(v)\le q\).

* Each peak (no strictly higher neighbor) ends a path of order \(q\), called a witness. A witness must contain every equal neighbor of its endpoint. In the graph induced by its own degree a peak cannot be a cut vertex. If an equal neighbor is not penultimate on a witness then its successor is a peak, by reversing the remaining segment after going from the neighbor directly to the endpoint. For two nonadjacent peaks of the same degree, there is a witness to one that avoids the other.
* A vertex with only one strictly higher neighbor forces its degree to be one larger and its prefix order at least \(q-1\). A prefix of order \(q-1\) to this neighbor can avoid the original vertex and any specified other peak of the neighbor's degree.
* The minimum degree is two. Lows (degree two) induce isolated vertices and pairs. Each isolated low has at least one cubic neighbor. Whole cubic components have density \(3/2\). Otherwise cubics induce cycles and paths, with a high neighbor (degree at least four) at every vertex. Paired lows occur at the ends of rows of \(q-3\) cubics, with a paired low at either end. Each row vertex has one high neighbor. The remaining paths have at most \(q-1\) vertices and at most one isolated low at each end, allowing two for a singleton and none at order \(q-1\).

## The accounts

Put \(z=1/X\). All decimal constants are exact. A vertex of degree \(d\) receives weight
\[
                 (41-12z)d/2-(60-25z),
\]
so nonnegative total is the desired inequality. Write
\[
 L=19-13z,\quad a_3=1.5+7z,\quad A=22+z,\quad H=8.5-z,\quad W=A+H=30.5.
\]
These give weights \(-L,a_3,A,5H\) in degrees two through five. We transfer from high vertices according to the following bills, with negative amounts denoting refunds. Set
\[
 B=12.1,\quad C=L-a_3=17.5-20z,\quad
 P=(B+a_3)/2=6.8+3.5z,\quad J=L-P=12.2-16.5z,\quad E=J-a_3.
\]
We have \(P<L/2<J\).
### Lower bills

As in [L], let \(Z,T\) denote singleton cubics with respectively two and one low, and let \(Y\) denote either cubic of a cubic pair with a low at each end. Reserve the term ordinary for other paths apart from rows. At each incidence between a cubic and an isolated low let the cubic pay \(J\), except that a \(Z\) pays \(P\). If the other neighbor is high it pays the balance directly, \(J\) opposite \(Z\) and \(P\) otherwise. A direct \(J\) requires \(s\ge q-2\) at its payer by [L], “Costs at high vertices”.

Bill the high neighbors of \(Z,Y,T\) respectively \(B,E,E/2\) per incidence. At a low between two \(Z\)'s the remaining balance is \(C-B\). Divide it equally among the distinct high neighbors of those two cubics with \(s\ge q-3\), using one incidence per share. As proved there in [L], one always qualifies and a peak cannot be the sole qualifier. Thus the final cost through a \(Z\) is at most \(C\) at a peak and
\[
                     U=2C-B=22.9-40z
\]
at a nonpeak. A \(Z\) costs just \(B\) at \(s\le q-4\). These rules cover every isolated low.

Refund \(a_3\) at each vertex of an induced cubic cycle. Use the following prices per high incidence on rows and ordinary paths, with \(h\) the number of high neighbors at the cubic.
\[
\begin{array}{c|rrr}
g&\text{row}&\text{ordinary } h=1&\text{ordinary } h\ge2\\\hline
q-1&-1.1&-a_3&-15\\
q-2&-0.8&-0.8&-2.5\\
5\text{ through }q-3&7.9&7.9&0\\
1\text{ through }4&7.9&7.9&6
\end{array}
\]
An exact prefix order occurs at most twice since the maximum comes from the two ends, with affine functions of slopes one and minus one. Pay \(2L\) per row for the paired lows. The row has \(m=q-3\ge10\) vertices and receives at least \(10(1.5)+6(7.9)-2(1.1+0.8)>38\), counting its own weight.

For ordinary paths the following checks are strict. Each low incidence costs at most 12.2.

* At order one there is no low. At order two at most one occurs, and then \(2(1.5)+7.9+2(6)>12.2\). At orders three and four two lows have at least three single-high vertices paying \(7.9\) each from above, giving \(3(1.5)+3(7.9)>24.4\). A single low has its own end and at least one interior at those prices. With no lows all prices in this range are nonnegative.
* For \(5\le m\le q-3\) all interiors have \(g\le m\) and bill \(7.9\). Up to \(m=q-4\) this gives \(5(1.5)+3(7.9)>24.4\) with nonnegative ends. At \(q-3\) both ends together may require at most 10 in refunds, easily covered by \(10(1.5)+8(7.9)>24.4+10\).
* At \(m=q-2\) at most two interiors attain \(g=q-2\), and none exceeds it. Use \(11(1.5)+7(7.9)-2(0.8)>\max(60,30+12.2+1.65,24.4+2(1.65))\), according as zero, one or two ends have lows. Here \(a_3<1.65\). At \(m=q-1\) there are no lows and \(12(1.5)+8(7.9)-2(0.8)>60\) suffices.
### Useful bounds at a high vertex

Each lower bill is at most \(B\) when \(s\le q-4\), at most \(C\) at any peak and at most \(U\) in general. More precisely:

1. Only a \(Z\) can cost more than 12.2, and has \(g=2\). An input of prefix order at least three costs at most \(E=10.7-23.5z\). One of order at least four costs at most 7.9.
2. At a vertex of degree at least five or of prefix order at most \(q-2\), no cubic with a unique high neighbor can occur. Each lower bill is at most 6.875 except the direct \(J\), which requires \(s\ge q-2\). Any input of order at least five here costs at most zero.
3. At an isolated peak among fours or a peak in an isolated adjacent pair, direct \(J\) and all extra charges above \(B\) are absent.

## Higher degrees

Send \(H\) per four from every strictly higher neighbor. Increase this to \(14.6\) for a four with just one high neighbor, strictly higher, whose lower bills exceed \(W\). This suffices since \(A+14.6>3J\). At \(g=q-1\) this four has a terminal higher successor and needs a lower input of prefix order \(q-2\), so costs at most \(2B-0.8<W\). Otherwise a direct \(J\) is necessary for the increase. The same argument as in [D9], “Funding from degree five and above”, shows that the sole high neighbor is a five with both a higher and an equal neighbor. Indeed its prefix order is at least \(q-1\), insertion from the directly charged low excludes a peak there, and a strictly higher successor must be terminal, necessitating an equal neighbor for the long continuation.

For a five write \(j\) for the number of its neighbors of degree at least five. At \(j=0\) use \(5H\), as neither a large direct bill nor an increase is possible. At \(j=1\) no increased transfer is due. Pass a possible shortfall of at most \(4J-5H=6.3-61z\) to the unique such neighbor. This requires a direct \(J\), so an equal recipient cannot be a peak by the same insertion argument and has \(j\ge2\). At \(j\ge2\) with no increases or incoming shortfalls use \(3(12.2)<5H\). Otherwise there is a strictly higher successor. The expenses are then at most
\[
                14.6(5-j)+6.3(j-1)\le50.1.
\]
Pass any shortfall to that successor. Both types of outgoing shortfall are strictly below \(H\), since \(50.1-5H<H\). At degree \(d\ge6\), use \(Hd\) in the absence of a direct \(J\) and \(12.2(d-1)\) otherwise, since a long continuation requires one equal or higher neighbor, paying nothing to it. The weight is at least \(63-11/48>61\) at six and increases by at least \(20\) per degree, giving strict slack.

Thus each nonpeak four has budget at least \(W\) and each peak four has \(A\). A four with no equal neighbors which is not a peak can use the increased payment if it has only one high neighbor. With two or more strictly higher neighbors it either has \(g\le q-2\) and costs at most \(2(12.2)\) or has \(g=q-1\) with \(s=2\) and costs at most \(2B\).

## Remaining vertices of degree four

Internal degree refers to the graph on the fours. At an isolated peak the required input of order \(q-1\) with two high neighbors gives \(3B-15<A\). With a row end a second such input is needed as in [L], “Degree-four peaks”, giving \(2B-2(1.1)=22<A\). In the remaining case the unique-higher test forces a second input of order at least \(q-2\), giving \(2B-1.5-0.8<A\). A component consisting of two adjacent peaks requires an input of order \(q-2\) at each to supply the other. With two high neighbors this costs at most \(2B-2.5<A\), and with one the test avoiding this input and the opposite peak gives another such input, so \(B-2(0.8)<A\).

For a peak of internal degree one or two the deficits, meaning the sum of its lower bills less \(A\), are at most
\[
             F=3C-A=W-61z,\qquad S=2C-A=13-41z
\]
respectively. At a peak of internal degree three there is a surplus of at least \(A-C=4.5+21z\), and at internal degree four the surplus is \(A\). We keep all surpluses, including when a deficit is negative. The remaining accounting separates [blocks containing cycles](UNIFORM-BLOCKS.md) from [trees](UNIFORM-TREES.md).
