# The equality orders at ten

For a positive integer \(n\), the equality
\[
                         h(n,10)=9710n/6707
\]
holds **if and only if** \(26828\mid n\). In particular divisibility by the reduced denominator alone does not suffice. Every graph at equality in this assertion has degree counts proportional to
\[
                           (9720,10680,5940,488)
\]
in degrees 2 through 5, with the block types, port types and global incidence counts as in [the block construction](TEN-BLOCK.md). We do not assert sufficiency for every possible wiring.

Sufficiency follows from [the explicit graph](TEN-WITNESS.md) and [the finite lower bound](TEN-FINITE.md). For necessity note that \(9710,6707\) are coprime, so \(n\ge6707\). In particular \(2e\ge3n-5\) and \(20e\ge29n\) are both strictly stronger than the target. By the case analysis in the finite proof we may assume at least three high peaks and maximum degree at least five. The allocation in [the order-ten proof](TEN.md) applies. We retain its notation, including its **initial-system** references to [the depth argument](DEPTH.md). We examine where no surplus is left. All transfers, including deficits and refunds, are internal. A strictly positive balance at any one of the final accounts would force \(6707e>9710n\).

## Outside degree four

No whole cubic component remains, since its density is \(3/2\). No ordinary cubic path remains. Indeed all its bounds in the cubic assignments are strict. For orders through four we have \(a+380>310\) in the one-low case and \(3a+570>620\) in the two-low case. At orders five and six even \(5a+570>620+24\). At order seven the comparisons use \(7a+570>620+110,\ 310+550,\ 24\), and at eight \(8a+760>1100\). Thus the only cubic components are rows, cycles, \(Z\)'s and \(Y\)-pairs.

There is no degree above six by the strict comparisons \(230d,310(d-1)<480d-1390+r\) for \(d\ge7\). At degree six, either \(j=0\) or \(j\ge2\) leaves strict slack since \(6(230),1360<1490+r\). Thus if six occurs, every six has a single neighbor of degree six. They are in pairs with \(s=2\), so no direct bills occur. Five costs of at most 230 again leave slack, with no incoming shortfall from an equal.

Every five is now a peak. There is no special transfer, and no shortfall goes to a neighbor of the same degree by the peak exclusion in the finite proof. With \(j\ge2\) even \(3(310)<5H\), and at \(j=1\) the remaining possibility is an isolated pair of fives. Again \(s=2\) precludes a direct bill, so \(4H<5H\) suffices. At \(j=0\) the five spends exactly its budget only if every slot costs \(H\), hence all five neighbors are fours. Call these fives hubs.

## Components of the fours with a nonpeak

We first identify the possible nonpeaks. In doing so we regard a group already covered by pooling its costs as a single account.

* Small-deficit triangles and the exceptional recipients in the last section of [the depth argument](DEPTH.md) leave strict slack. For triangles with a nonpeak use \(275+4h<W\), and for exceptional recipients use \(\max(690,460+244)<W\).
* At \(g=8,t=0\) the tests with two or more higher neighbors and the test with a lower input of \(g=7\) are strict. The only remaining case is the three-end star. All three ends must attain the bill \(D+2B-A=W/3\). Thus each meets a middle row vertex (positions 3 and 4 are the only inputs of prefix six costing \(D\)) and two \(Z\)'s. These last bills are \(B\), since the ends have \(s=3\).
* At \(g=8,t\ge1\) all estimates outside branches are strict. The bounds used are \(2(275),275+2J,3J,F+J<W\) and, with two or more higher neighbors, even \(2F\) is not needed: for \(t\ge1\) at most one other slot is available besides one equal slot and the higher neighbors, so \(F+J<W\) suffices.
* At \(g\le7\) outside double attachments every entry of the table in [the order-ten proof](TEN.md) is strictly below \(W\), using \(M<486,\ N<239\). The case of just one high neighbor, strictly higher, also has slack. Ordinary cubic paths are absent, and a \(Z,Y\), cycle or row input would force \(g\ge8\) by uniqueness of its high neighbor. Only the three direct bills are possible. They have values \(L-P\) or \(L/2\), respectively in \((270,271)\) and \((214,215)\). With at most one larger charge their total is below \(W\), and with at least two it exceeds \(W\), requiring an impossible special transfer.

It follows that all branches lead to double attachments, and all double attachments are paired across a central edge. Indeed a branch requires an attachment of \(g=7\). A nonpaired double attachment would need a nonpeak neighbor with \(g\le7\) outside double attachments. In a central pair, direct entry supplying five vertices to a branch saves **strictly more** than \(2P\) from the branch bound, since \(F-190>2P\) and \(M>2P\). The other side must save at least \(P\), making this impossible at equality. There are therefore exactly three supplying ends, on both sides in total, with one side having one and the other two. More would save too much, since two such savings on the same branch are additive.

All eight available branch slots are ends. Indeed a lower input costs strictly less than \(F\) and would incur a further saving on top of those three. Taking the positive part at a branch does not affect the strictness argument: the remaining allowance \(M-\nu P\) with \(\nu\in\{0,1,2\}\) designated supplying ends there is always positive. The other five ends must each cost \(F\), and the three designated ends \(F-P\). Hence the former have three bills \(C\) and the latter one \(E\) from an input of prefix at least three, with two bills \(C\). Only a \(Y\) meeting a \(Z\) through a mixed low can provide this \(E\), since here \(s\ge6\) at the supplying end. Only a \(Z\) receiving two half-shares can give \(C\). These are precisely the trees \(D_t\) of the construction, with 21 long supports and three \(Y\)'s per tree.

## The other fours

All remaining components at degree four consist only of peaks. There is no pair because \(2B-6<A\) and \(B+2G<A\). A vertex with just one neighbor in this graph would lie in a pair by the bridge property. Internal degrees three and four leave strict slack by \(380+J<A\) and \(4J<A\). Thus any nontrivial component remaining would be a cycle. A positive deficit there is impossible: the small-deficit triangle has strict surplus \(A-B-D>4h\) at its entrance, and a short peak between two peaks requires both neighbors of internal degree at least three. Consequently each vertex of the cycle would have to pay exactly \(A\) in two lower bills.

This exact sum cannot occur. Each of the two bills is in the following list:
\[
          -a,\ -h,\ G,\ D,\ B,\ (B+C)/2,\ C,\ L/2-a,\ E,\ L-P,\ L/2 .
\]
In particular \(Z\) receives zero, one or two halves of \(C-B\) in addition to \(B\). A peak cannot be the sole qualifier at a \(Z,Z\) low, and there are at most two qualifiers. If both bills are at most 239 their sum is too small. Otherwise the larger one is in \((268,269),(270,271),(323,325)\) or \((379,380)\). The complementary bill to reach \(530<A<531\) must be in \((259,263),(205,208)\) or \((150,152)\). No entry of the list is there.

It remains to identify the isolated peaks. One seeing a row end needs a second input with \(g=8\). Equality in \(2B-2h=A\) requires two row ends and two \(Z\)'s, giving type \(I\). Otherwise the input of prefix eight must be on an eight-cycle. Equality in \(2B+G-a=A\) needs a row input of prefix seven and two \(Z\)'s, giving type \(J\). Here and on the star ends a bill of \(B\) can only come from a \(Z\), as \(s\le3\).

## Counting the forced incidences

All \(Z\)'s are now at peaks. Every \(Z,Z\) low therefore needs two distinct qualifying peaks, both with \(s\ge6\). In particular none of the \(Z\)'s at an \(I,J\) or a star can meet such a low. No direct bills remain, and every \(Y\) requires a mixed low. Thus the short supports have two mixed lows each, the long supports two ordinary lows each.

Let \(R\) count rows. The \(2R\) row ends force \(R\) vertices of type \(I\). Positions 2 and 5 force \(2R\) vertices of type \(J\), hence \(R/4\) eight-cycles. Positions 3 and 4 force \(2R/3\) stars. The number of short supports is
\[
                         2(R+2R+2R)=10R .
\]
Consequently there are \(20R\) mixed lows, \(20R/3\) central-edge trees and
\[
                    \frac{2R/3+6(20R/3)}{5}=\frac{122R}{15}
\]
hubs. Integrality gives \(4\mid R\) and \(15\mid R\). In fact the counts are
\[
 (n_2,n_3,n_4,n_5)=(162R,178R,99R,122R/15),\qquad n=6707R/15.
\]
They exhaust all vertices, so \(R>0\). They are exactly \(R/60\) times the block counts, proving necessity.
