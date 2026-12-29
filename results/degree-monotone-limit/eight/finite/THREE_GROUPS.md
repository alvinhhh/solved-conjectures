# Four-components at budget 4704

Consider Žarko Ranđelović's Problem 15 (arXiv:2612.26514), order eight. Graphs are finite, simple and saturated. A path is simple, of order equal to its number of vertices, increasing weakly in ambient degrees. There is no increasing eight-path, but there is one after inserting any nonedge and recomputing both degrees. Assume at least three peaks of degree at least four, where a peak has no strictly higher neighbor. Suppose
\[
 n=34,41,\ldots,118,\quad 7e-10n=3,\qquad
 12D=12(718e-1025n)=12(5n+2154)/7\le4704.
\]
Assume the vertices above degree four are a nonempty independent set of fives and possibly one six (the six alone is allowed).

**Conclusion.** Every nonpeak four has exactly one higher neighbor. The components induced by the fours are confined to the following list. An end peak is a four-peak with just one high neighbor, a nonpeak four. Each specified arm has from zero to two end peaks unless stated otherwise. There are no additional edges among fours.

* An isolated peak or two matched peaks.
* An ordinary pair of adjacent nonpeaks, each with up to two end peaks.
* A star with a nonpeak center and two or three nonpeak arms.
* A triangle of a nonpeak and two peaks, with one nonpeak arm at the nonpeak, carrying exactly two end peaks.

At most one two-arm star and at most one triangle group occur. A six excludes fives and leaves budget 2244. The bounds for counting below are necessary conditions. We do not assert realizability or settle the order arithmetic.

## Inputs and conventions

Write O for the [order-eight proof](../PROOF.md) and F for the [finite reduction](PROOF.md). NEAR, APEX, CUBIC, CLUSTERS and ALL are the corresponding finite notes. We use their local arguments and [the line-two proof](TWO.md), especially “Components on fours”, checking the new budget. The [construction](TRIANGLE.md) uses a triangle with an arm. The [top-degree argument](THREE_TOP.md) supplies the hypotheses in the application here.

By F, section on at least three high peaks, using Akbar Davoodi's Lemmas 2.1–2.2 (arXiv:2612.23384), minimum degree is two, every low (degree two) is ready, every cubic has a high neighbor (degree at least four), and cubics with just one high neighbor are ready. Ready means raising just that label gives a seven-path ending there or an eight-path anywhere. A vertex missing a strictly higher peak is ready by insertion. Every four-peak has ending order seven. Such a path includes all its equal neighbors by extension. For nonadjacent four-peaks one has a seven-path avoiding the other, since the inserted edge must be last.

Write \(g,s\) for maximum ending and starting orders. A lower input at a vertex ends at a strictly lower neighbor and has order at most \(7-s\). Positions are classified by their maximum input. A nonpeak four has \(g\le6\). For a ready vertex with a unique higher neighbor O (1) forces a degree jump of one and a six-path to that neighbor avoiding the vertex. If the vertex has \(g\le5\), this path can also avoid any prescribed other peak of the higher degree by inserting the corresponding nonedge. These statements follow because the only new old-edge step on raising the vertex enters it from that higher neighbor. In particular the higher neighbor of a cubic with a unique high neighbor is a four with \(g\ge6\).

Use O (2)–(9) and F. Each vertex above four is terminal, transfers 1848 to each four and retains 615 per lower position, plus 2460 at a six. For a nonpeak four let \(b,\ell,t\) count higher neighbors, end peaks and remaining fours. Its budget is \(3081b+1233(\ell+t)\). A four-peak with \(r\) high neighbors has budget \(1233r\). We include all end peaks with their owners, keeping the full balances.

Paired lows belong to rows of four cubics with a paired low at each end. Row ends and interiors supply six and five respectively, all to four-peaks by NEAR's insertion. Other lows are isolated among lows. The other cubic components are paths or cycles of order at most six. Write \(Z\) for singleton cubics with two lows and \(Y\) for vertices of cubic pairs with one low per end. The rest outside rows are exceptional.

Here are the CUBIC allowances in units of \(12D\). After O (3), reserve 913.5 per exceptional low incidence and refund 1293 per exceptional six-input. Add 431 per remaining exceptional high incidence, reduced to 401 for a five-input, and 215.5 per exceptional low incidence. The latter comes from the reserve when unused (even a direct low costs only 609 there), or is charged via the opposite covered \(Z\). The added high incidence charges obey O's caps. In particular for \(s\le2, s=3, s\ge4\) they are respectively 431,1129,1827 at peaks and 431,1827,3223 at nonpeaks. For \(s\ge3\) a three-input costs at most 683 at a peak and 1381 elsewhere, a four-input at most 431. A direct low costs at most 1307, at most 609 for \(s=4\), zero for \(s\le3\). A low at a high vertex requires, on raising, at least \(\min(6,7-s)\) preceding vertices through a cubic opposite, avoiding this low. In particular opposite \(Z,Y\) require \(s\ge5,4\) respectively.

The following table gives the possible exceptions, with their additive costs \(E\) and input orders at high incidences. The column \(i\) counts low incidences.

| component | \(i\) | input orders | \(E\) |
|---|---:|---|---:|
| singleton I |1|2,2|1412|
| triple T |2|4,3,4|1784|
| path P5 |2|6,5,4,5,6|2852|
| cycle C6 |0|six 6's|3384|
| pair with one free end |1|2,3,3|3700|
| path P4 |2|5,4,4,5|4012|

Indeed a cubic contributes \(624+1233h-1842i\) before these adjustments, with \(h\) high incidences and \(i\) low incidences off rows. A singleton without lows costs \(4323+3(431)\), shorter cycles at least 5571, a six-path at least 8436, a pair without lows 6180. For paths of orders three through five with a free end, raw lower bounds after reserves and refunds are 4048.5, 5905.5, 5176.5 respectively. For a five-path with one free end the free end has two high incidences supplying six and the low end has none supplying six. This gives \(3(1857)+3090+15-913.5-2(1293)=5176.5\). At least three non-six incidences add at least 1203. These computations do not require distinct end lows. Thus every five-input or four-input in the list has a unique high neighbor. To justify applying the table before all exclusions, one may first use O's nonnegative balances to discard the raw cases over budget. At this stage a triple with one free end and a singleton without lows may remain, but neither supplies five. Do not use uniqueness of the high neighbor at input order four until after the allowances exclude the triple. Hence the matched-peak argument below works before adding the allowances as well.

## Groups and initial bounds

A terminal four-peak needs a six-input. An exceptional refund pays for its three remaining positions, or two row ends are necessary by O's row insertion, refunding 431 each. A peak of high degree one touching a peak is matched to another such peak. Indeed it is penultimate on the neighbor's seven-path with no earlier four. Each matched vertex needs a five-input for its mate's path and a second by O (1) at that cubic avoiding the mate. Their costs fit \(2(401)+431=1233\).

At a peak of high degree two allow up to \(2(1827)-2466=1188\) deficit, charged to one adjacent nonpeak when possible. Counting it at both permits a later saving of 1188. If both neighbors are peaks they must be adjacent. Otherwise a seven-path to one avoiding the other needs this peak penultimately, with at most four lower predecessors since its suffix has order at least three. If one neighbor also has high degree two, the triangle is isolated among fours by the seven-path to the third vertex, which must contain the other two and cannot include another four. Then each retains at least \(2466-2(1129)=208\). Otherwise charge 594 to each of the two adjacent peaks of high degree at least three.

For \(t=0\), equivalently \(s\le2\), each end peak costs at most \(3(1129)-1233=2154\) net. The group retains at least
\[
 3512b-490\ell-1724\ge318. \tag{1}
\]
For \(t\ge1, g=6\), subtract \(4248\ell+1188t+3223(4-b-\ell-t)\) to get
\[
 B_6=6304b+208\ell+3268t-12892. \tag{2}
\]
Restore 1188 for each of the \(t\) neighbors which cannot make a request, including nonpeaks and peaks with at least three high neighbors. The possible \(-52\) at \(b=1,t=2,\ell=0\) with two degree-two-in-high peaks disappears since they must be adjacent. Otherwise a seven-path to one avoiding the other must use the nonpeak penultimately with no earlier four, and cannot include the target's other high neighbor. In the triangle \(s=3\) at the nonpeak, saving 1396.

For \(g=6,t=1\) the sole counted neighbor \(p\) of \(w\) must be penultimate on every six-path to \(w\). A path missing it extends by it and another high vertex, and an end peak cannot lead from it back to \(w\). If \(p\) were a peak its seven-path would require \(w\) penultimately, impossible. Thus \(p\) is a nonpeak with \(g(p)\ge5\). If \(g(p)=6\), every six-path to it must use \(w\) penultimately too, by extension through \(w\) to a terminal higher neighbor. A five-path to \(w\) avoiding \(p\) enters directly or via its own end peak. A suffix of order four at \(w\) through \(p\) would be disjoint from that earlier prefix and give eight. Hence \(s(w)=3\) and \(t(p)=1\), since another non-end four there permits a further step. Also \(s(p)=3\). These are disjoint pairs.

Each side of a pair needs a direct four-input or a supplying end peak with a three-input. With \(b=1\) the side costs at least \(-572\), from \(6780-2(4248)+1144\) with two end peaks, one supplying. With one end peak and no four-input it costs at least \(5547-3104-1827=616\). With a four-input it costs at least \(\min(4314-431-1827,5547-431-4248)=868\). If neither side has a four-input, at least three distinct peaks supply, since unique suppliers on both sides violate avoidance between them by the forced prefixes. Thus pairs are nonnegative. A side with \(b\ge2\) costs at least \(\min(7395-1827,8628-4248,10476)=4380\) even before crediting its required input. This increases by at least 1144, so even with its mate it exceeds budget.

Call a vertex with \(g=6,b=t=1\) outside a pair an arm. It costs at least \(-2132+208\ell\) from (2) after restoring 1188. Group it at its unique non-end four neighbor, its owner. At \(g\le5,t\ge1\) no end peak can occur, and neither \(Y\) nor \(Z\) can feed this vertex. Write \(m\) for the number of arms there, \(k=t-m\), \(a\) for the nonpeaks among the \(k\), and \(L'\) for the arms' end peaks. With 1307 per lower position the group retains at least
\[
 B_5=4388b+408t+944k-5228+1188a+208L'. \tag{3}
\]
Indeed subtract \(2132m-208L'+1188(k-a)+1307(4-b-t)\) from \(3081b+1233t\). Restore 1188 also at a peak neighbor of high degree at least three. For \(k\ge1\) this leaves at least 512, and for \(k=0\) the center has suffix three so 431 replaces 1307, giving \(3512b-468t-1724+208L'\ge384\). There is no arm at a vertex with \(g=6,t\ge2\) by the pair argument. This proves simultaneous nonnegativity, including before numerical exclusions. A \(g=6,t=1,b\ge2\) outside a pair costs at least 4172 itself and its neighbor with \(g=5\) costs at least 1700 from (3), impossible.

## Peaks with at least three high neighbors

Call these large peaks. A large peak of high degree \(r\) retains \(1233r-1827(4-r)\) before payments of 594. Each payment involves an adjacent large peak, so at most \(r-1\) are possible. At \(r=3\) two payments would force two common tips with the same remaining neighbor. If that neighbor has further high neighbors, its seven-path must contain the first large peak, both tips and a further neighbor, impossible since the first three attach to the rest of the fours only there. Otherwise this is a diamond. Both tips have suffix at least four, as do the other two vertices, so a seven-path to a tip avoiding the other is impossible. Thus each large peak retains at least 1278, or 1872 without a payment. At \(r=4\) even 3150 needs three payments, necessarily to three different partners since a partner with \(r=3\) cannot pay twice and two vertices with \(r=4\) already exceed budget. With at most two payments the bound is 3744 plus at least 1278 if there is a payment, or 4932 with none. This excludes \(r=4\).

There are at most three large peaks. A nonpeak adjacent to one costs at least 1136 by (2),(3), since it saves 1188, cannot be an arm or pair vertex, and has \(t\ge1\). If there is just one large peak, take the segment of fours before it on its seven-path and trim to the shortest subsegment containing its three neighbors. An internal one of the three has three four-neighbors, so is a nonpeak. Its two other neighbors on that segment cannot be end peaks or arms, as the segment must lead at each end to a neighbor of the large peak. Thus \(t=3\) and in (3) also \(k=3\), so it costs at least \(3216+1188\), too much with 1872.

With two or three large peaks, some payment is necessary. Indeed three without payment cost 5616, and two without payment allow no incident nonpeak. In the latter case the same trimmed segment forces the other large peak to be adjacent, and each remaining neighbor has high degree two. Such a neighbor has another four-neighbor. If this is a peak it forces a shared tip or an isolated triangle, both excluded in this case. If it is a nonpeak, it costs at least 1136 at \(g=6\) unless in a triangle with two peaks of high degree two, impossible here. At \(g\le5\) it cannot have \(k=1,a=0\), since its peak neighbor would require it penultimately (arms cannot lead on to that peak). Hence it costs at least 1864 by (3) when touching a peak. All these exceed \(4704-3744\).

Take paying partners \(a,b\), common tip \(u\), and remaining neighbors \(v,w\) respectively. If \(v=w\) is a peak, the diamond argument applies, or a further neighbor there prevents a seven-path as above. If \(v=w\) is a nonpeak, restore 1188 at each of the two incidences with large peaks. At \(g=6\) this vertex costs at least \(-52+2(1188)=2324\), and otherwise at least \(1864+2(1188)\). Even the smaller bound gives \(2(1278)+2324=4880>4704\). If distinct, neither \(v\) nor \(w\) can be a peak of high degree two. For example a seven-path to \(b\) avoiding \(v\) must include \(a,u,w\), but after deleting \(b,v\), the pair \(a,u\) is isolated among fours. A seven-path to \(v\) avoiding \(b\) needs \(a\) and its other neighbor, likewise impossible since \(u\) cannot be that neighbor. Matched peaks are impossible here. With three large peaks no adjacent nonpeak fits since \(3(1278)+1136>4704\), leaving only one possible remaining neighbor for both. With two large peaks both remaining neighbors must be distinct nonpeaks, costing at least \(2(1278)+2(1136)>4704\). Thus no large peak occurs.

An isolated triangle of peaks would need four-inputs at two or more different vertices by their seven-paths. In fact all three need them. Apply O (1) at the cubic giving one such input, avoiding another supplying peak. A six-path to the first peak now needs a four-input at the third since the suffix at every peak is three. This costs at least \(3(208+698)+2(1784)>4704\), since no single exception has three four-inputs.

## Short suffixes

Suppose \(t=0\). At \(b\ge2\), (1) gives at least 4320, leaving no exception. An end peak's seven-path needs a direct five-input at the nonpeak or a four-input at another end peak, neither possible. Without end peaks (1) alone suffices at \(b\ge2\). Now \(b=1\).

A direct five-input at \(w\) needs P5 or P4, since row interiors go to peaks. Apply O (1) to its cubic. A six-path to \(w\) avoiding this cubic needs another five-input or a four-input at an end peak. If only one end peak can supply four, require the path to avoid that peak too. For P5 there is at most one four-input, and a five-input through the other interior uses the forbidden cubic (it must start at the low at the far end). No other exception fits with P5 and a direct position, since \(2852+1412+808>4704\). P4 alone already costs \(4012+808>4704\). Thus no direct five-input occurs.

If \(\ell=0\), then \(g(w)\le5\). The three positions cannot be unique-high cubics. A direct low needs five predecessors, which would require P5 or P4, and its zero cost saves 431, exceeding budget with \(1788+2852\). At most two I fit, each using at most one position here, and the free-end pair is too costly. So \(\ell>0\). Every seven-path to an end peak must come via a different end peak supplying four. At least two are needed. This costs at least
\[
 318+2(1129-431)+1784=3498 .
\]
Only one T is possible as source of both four-inputs. Write \(U,V\) for their peaks. By O (1) at the cubic giving the input to \(U\), a six-path to \(U\) avoiding that cubic and \(V\) must come via a third peak with at least a three-input, since no further four-input exists at \(w\). Thus \(\ell=3\), the cost is at least \(3498+446=3944\), and only 760 remains.

Here a joint charge estimate matters. All other nonpeaks must be ordinary pairs with four end peaks each. Indeed another short group needs more four-inputs, (2) with \(t\ge2\) costs at least 1136 except possibly with two counted peaks at \(t=2\), a case ruled out independently by the two-peak argument below, and (3) with \(k\ge1\) costs at least 1864 when touching only peaks besides arms (the single peak is impossible as above), or 1700 with a nonpeak among the \(k\). For \(k=0\), a single arm needs a direct four-input at its owner, impossible. Two arms cost at least 852. With three arms the center has no lower position. Every arm needs four vertices through a different arm, by its forced prefix. A direct three-input there saves at least \(3223-1381=1842\). Otherwise two distinct arms need end peaks, costing \(384+2(208)>760\). Pairs cannot have four-inputs. With at least three supplying peaks a missing end peak costs 1188 (also derived below). Thus every \(Y\) position is at a peak, either at a hub of suffix at most two or charged at most 683.

Of the nine positions at the three peaks of this short group, two take the four-inputs. At most two further positions have order three (each saves 446 from 1129), none is a direct low (saving 1129), so at least five are \(Z\). Take ten of their low incidences. Each has allowance 564.5 and costs at most 215.5 unless opposite a \(Y\) and assigned another 349. For each incidence receiving the extra 349, mark the corresponding low of its \(Y\) pair. For \(m=1,2\) marked incidences of a pair the two \(Y\) positions together can be charged at most \(1396-349m\) before credits, since each low assigns at most 698 beyond the base. When both positions are at peaks of suffix at least three they were allowed \(2(683)\) even after the required three-input reduction. The additional saving is at least \(349m-30\). If either position is at a hub of suffix at most two it alone saves 431 since it receives nothing there. In either case at least \(215.5m\) is saved. Unmarked incidences of the original \(Z\)'s save 349 each at source. This counts each pair once and works also with coincident high neighbors, since a sole candidate peak is forbidden. The total additional saving is at least 2155, exceeding the remaining 760.

## Remaining components

For \(g\le5,k\ge1\) a second higher neighbor would give at least 4900 by (3). For \(g=6,t\ge2,b\ge2\) the minimum in (2) is 6252. Thus \(b=1\) except possibly at a center with \(k=0\).

For \(g\le5,k=1,a=0\) the unique peak counted by \(k\) requires the center penultimately, impossible. At \(k=2,a=0\) the peaks must be adjacent by the same argument on a seven-path avoiding one. The seven-path to either ends with the center then the two peaks, since both neighbors must occur and the center cannot be penultimate. Without an arm this requires a four-input at the center, impossible since that cubic has a unique higher neighbor. With one arm the bound is \(2272+208L'\). The two triangle peaks have suffix five, the arm suffix four and the center no lower position. Every six-path to the arm uses the center penultimately and both triangle peaks, since either permits only two lower predecessors. Thus no cubic with a unique high neighbor can feed the arm by O (1) avoiding a triangle peak. Any other cubic would add at least \(3223-431\), and a direct low at least \(3223-609\), both too much. The arm has two end peaks. This is the triangle group of cost at least 2688.

For \(g=6,t=2\) with two counted peaks, nonadjacency is impossible. A seven-path to one avoiding the other must use the nonpeak penultimately, and the only possible earlier four is its own end peak, which cannot be the target's second neighbor. If adjacent and \(\ell=1\), avoidance between the end peak and a triangle peak fails. At most three fours remain, the nonpeak has no lower position and every peak has suffix at least four. If \(\ell=0\), the seven-path requires a four-input at the nonpeak, costing at least \(-52+3223-431+1784=4524\) including the exception. But \(g=6\) there also requires a three-input at a triangle peak, since entry directly gives at most five and the triangle peaks have suffix at least four. This adds at least 1144.

Remove end peaks, arms and the components already classified from the graph of fours. In the remaining graph each peak has degree two, and lies on a cycle since its seven-path connects its neighbors with the target removed. Trimming off arms and end peaks cannot destroy such a cycle. Nonpeak degrees are \(k\) in (3) or \(t\) in (2). Each nonpeak of positive remaining degree costs at least 1136, by the preceding exclusions. Degree three costs at least 3216 and any neighboring nonpeak adds 1188 to this bound besides its own cost. Thus all three neighbors would be peaks. Each of these has one other neighbor, and they cannot all pair internally. Following an unmatched one leads to a different nonpeak, directly or through one more peak (no peak has two peak neighbors here). Only 1488 remains, so this other nonpeak must have \(g=6,t=2\) with one further nonpeak neighbor, costing another 1136 beyond its own 1136. That neighbor cannot be the original vertex since all its neighbors are peaks. This excludes degree three.

Every component of positive remaining degree is now a path or cycle. No cycle is possible. Indeed every vertex of the cycle has a nonpeak neighbor on the cycle unless it is a nonpeak flanked by peaks. Such a flanked nonpeak has already been excluded by the two-peak cases, apart from the isolated triangle group removed above. If the cycle contains a peak, take a seven-path to it. From its first cycle vertex reroute through the whole cycle ending at a neighboring nonpeak, then append its higher neighbor. The earlier prefix is untouched, the higher vertex fresh, and no path can leave the cycle and return through an attached arm or end peak. This gives at least eight vertices. An all-nonpeak cycle costs at least \(3(2324)\) by (2),(3).

A path contains only nonpeaks. Its internal vertices cost at least 2324 apiece, its endpoints at least 1700 by (3), so it is a single edge. Its endpoints have \(g\le5,k=a=1\), and no exception fits after 3400. At each endpoint the bound is \(1700+408(t-1)+208L'\). For \(t=1\) or 2 there is a lower position, necessarily a direct low since no unique-high cubic is possible. The suffix is at most four through the mate and possibly an arm, so this position saves at least \(1307-609=698\). If both have lower positions this is already too much. If one has \(t=3\) add 816 on that side, again impossible with either 698 or 816 at the other.

The remaining centers have \(k=0\), with all counted neighbors arms. Their forced prefixes require \(g=5\) there. A single arm would require a direct four-input at the center. For two or three arms the respective suffix orders at center, arms and end peaks are three, four and five, by crossing to a different arm and taking its final higher step. Each arm needs another arm supplying four vertices through itself, either by a direct three-input or by a two-input at an end peak. Without direct three-inputs, at least three distinct end peaks must supply, since unique suppliers on just two arms would violate mutual avoidance by the forced prefixes. With just one direct three-input from a unique-high cubic, at least two peaks on other arms must supply, by O (1) avoiding any sole such peak.

For \(b\ge2\) only two arms fit and \(b=2\). The center has no lower position. The group costs at least \(6162-2(899)+208L'=4364+208L'\). A direct three-input saves at least 1842, and without one the three required peaks are too costly. This proves \(b=1\) everywhere. If a six is present, even one lower position there requires I, the free-end pair or a direct low with six predecessors. The latter requires P5, unaffordable with 2460, as is the free-end pair. At most one I fits and it uses at most one position at the six by simplicity. In particular at least five neighbors are fours. Each such four misses every five, so in the presence of a five the four is ready, contradicting O (1) for the jump to six. Thus there are no fives with a six.

## Incidence bounds

Use the line-two notation. Sum the cost expressions here together with \(E\) from the table, counted once per exception. The sum is at most \(12D\). Extra savings are additive only at their specified positions.

**Ordinary pairs.** Let \(M\) count pairs, \(h\) missing end peaks (direct lower positions), \(f\) direct four-inputs, \(j\) three-inputs at end peaks, \(q\) exceptional among those \(j\), \(d_p\) direct lows at end peaks. Write \(x_p,y_p,i_p\) for direct lows, \(Y\), and exceptional inputs other than four-inputs among the \(h\) positions. The bound is
\[
 1188h+1144(j-3M)+1396f+252q+1218d_p
 +1827x_p+1144y_p+1396i_p. \tag{4}
\]
Indeed start with \(2(4314)M+1233(4M-h)-4248(4M-h)-1827h\). At suffix four a low costs at most 609, a \(Y\) at most 683, an exception at most 431. At suffix three a direct low costs zero, and a \(Y\) can only receive a charge through its partner's low, hence costs at most \(698-15=683\) by O's candidate thresholds. A direct four-input saves 1396. The same saving applies to any exceptional two-input at a pair tip, omitted from (4).

Per pair with zero, one, at least two direct four-inputs, respectively require \(j\ge3,2,0\). The first case was proved above. For one, O (1) at the four-input cubic requires two different supplying peaks on the opposite side, since a six-path to the receiving side must come through that opposite side and can avoid any one peak. With two or more, \(h\ge f\ge2\). Thus a pair with any direct four-input costs at least 1440, or 1736 with at least two. There cannot be three such inputs in total. They would require two exceptions supplying at least three, costing at least 3568 besides the pair cost. Consequently \(0\le f\le2\), \(j\ge3M,3M-1,3M-3\) for the respective values. Also \(h\le3\) from \(1188h\) without four-inputs and \(1188h-640+1784\) with any. In all cases \(j\le3M+4\).

**Stars and triangle.** Let \(S,U\) count three- and two-arm stars, \(L\) their total end peaks, \(y_s,x_s\) the direct \(Y\)'s and lows on arms, \(x_c\) direct lows at two-arm centers. Let \(K\) count triangle groups and \(d_s\) lows at peaks of stars and triangle groups together. The cost is at least
\[
 384S+852U+208L+1842y_s+2614x_s+431x_c
 +2688K+520d_s. \tag{5}
\]
Indeed the star balance before paying a center position is \(3081-899t+208L'\) by (3) before its lower-position subtraction. Use 431 for the one position at a two-arm center, zero for a low. Each arm position of cap 3223 saves at least 1842 for \(Y\), 2614 for a low. No exceptional cubic occurs directly on an arm. Even the cheapest I would require \(384+2792+1412=4588\), leaving no room for an end peak or direct three-input, contrary to the source requirement. Positions at star and triangle-group peaks have suffix five, so take only two-inputs or lows, with saving 520 for a low and 1396 for an exceptional cubic. The latter saving can be added when counted separately. In particular triangle-group positions cannot take exceptions, since \(2688+1396+1412>4704\).

For a star with zero, one or at least two direct \(Y\)'s we have respectively \(L'\ge3,2,0\) from the source tests. Thus \(y_s\le2, x_s\le1\), and \(3(S+U)-y_s-\mathbf1_{y_s=2}\le L\le6S+4U\). A direct low at a center needs four predecessors, so an exceptional component opposite. A cubic there cannot have a unique high neighbor. Thus a center position needs I, the free-end pair, or a low opposite T, P4 or P5. The free-end pair exceeds budget with \(852+3(208)\), as do P4 and P5 with \(852+431+3(208)\). Using a direct \(Y\) instead of these peak requirements only increases the minimum. Consequently \(U-x_c\) positions need I and \(x_c\) positions need T opposite. The lower bound per two-arm star before exceptions is 1476. Two would have to share one I, leaving \(4704-2(1476)-1412=340\). No other exception fits, and no direct low fits either. Indeed the center already takes I, every low at a peak or arm saves at least 520, and other direct positions would require a longer exceptional path opposite. The one low incidence at I then contradicts parity, since \(Y\) is even and \(Z\) contributes in twos. Thus \(U\le1\). Also \(S\le4\), \(K\le1\).

**Hubs and terminals.** Let \(R\) count rows, \(A,J\) terminal and matched four-peaks, \(c_i\) exceptional inputs of order \(i\), \(B=R+c_6-A\), \(y_a,x_a\) occurrences of \(Y\) and direct lows at these hubs. Let \(W\) be the number of positions below four at all vertices above four, \(x_w\) direct lows among them. Then \(B\ge0, 2J\le2R+c_5\), and the cost is at least
\[
 1724B+431(y_a+x_a)+2460n_6+184W+431x_w. \tag{6}
\]
All six-inputs occur at terminal four-peaks, and otherwise these peaks require two row ends. Starting at \(-4(431)A\), restore 862 per row end and 1724 per exceptional six-input. At each matched peak reserve two five-inputs of cap 401 and one position of cap 431. A \(Y\) or low here or at a terminal four-peak costs zero. Above four an exceptional cubic can consume at most 431 of 615, a low zero. Thus if \(a_I,p_F,p_5,p_4,T\) count I, free-end pairs, P5, P4 and triples respectively,
\[
 W-x_w\le2(a_I+p_F),\quad x_w\le2p_5,\quad
 x_a+x_w\le2(p_5+p_4),\qquad
 x_a+x_w+x_p+x_c\le 2(T+p_4+p_5).
\]
Indeed such direct lows need at least six predecessors at a terminal, five at matched hubs, four at pairs and centers. Only I and the free end can have more than one high neighbor. Row interiors and exceptional five-inputs all go to hubs by the suffix bounds and row insertion.

The entries for an incidence count, with \(G\) fours outside hubs and \(P\) lower positions outside hubs including \(W\), are consequently
\[
\begin{aligned}
 5n_5+6n_6 &= 2M+4S+3U+2K+W,\\
 G&=6M-h+4S+3U+L+6K,\\
 P&=12M-2h+6S+5U+2L+10K+W,\\
 Y&=j-q+y_p+y_s+y_a,\\
 X&=d_p+d_s+x_p+x_s+x_c+x_a+x_w .
\end{aligned}
\]
Here \(X\) counts lows adjacent to a high vertex. Every such low has just one high neighbor by readiness. In particular \(Y\) and \(X\) plus the number of exceptional low incidences are separately even. The ten positions per triangle and the \(3L\) star peak positions account for all \(d_s\). Only T and the free-end pair can contribute to \(q\), giving \(q\le T+2p_F\). The remaining degree-count algebra is as in the line-two proof with right side 6 in the doubled excess identity.

**Six.** There is then no triangle group or two-arm star since only 2244 remains and \(1476+1412>2244\). At most one I fits and no other exception with multiple high neighbors. With no fives, simplicity allows at most one incidence of I at the six, so \(W\le1\). The first incidence equation now gives \(W=0\) by parity. In particular \(M+2S=3\). No part of the proof requires a four adjacent to a sole six to be ready unless it misses some other higher peak.

## Checks

From this directory run `python3 -IBO three_groups.py`. The script checks the local budget arithmetic and finite degree profiles. The graph and insertion arguments are analytic.
