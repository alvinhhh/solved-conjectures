# Upper degrees on the line 7e − 10n = 3

Consider the order-eight case of [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12). Graphs are finite and simple. An increasing path is simple, with nondecreasing ambient degrees, and order counts vertices. Saturation means that there is no increasing path of order eight and that adding any missing edge produces one, recomputing both degrees. A peak has no strictly higher neighbor. High means degree at least four.

**Claim.** Suppose there are at least three high peaks, maximum degree at least five, \(7e-10n=3\) and \(34\le n\le118\). Then the maximum degree is five, and all fives are terminal (no equal or higher neighbor). Each four-peak has at most two high neighbors. No five touches a low. The cubic table and inequality (1) below give a simultaneous budget for the remaining defects.

Write \(D=718e-1025n\). The possible orders are \(n=34+7i\), \(0\le i\le12\). Thus
\[
 12D=12(5n+2154)/7=3984+60i\le4704.
\]
All costs below are in units of \(12D\).

## Inputs

Write O for the [order-eight proof](../PROOF.md), F for the [finite reduction](PROOF.md) and use capitalized names for the other finite notes. We use O (1)–(9) with the qualifications of F, “At least three high peaks”, including the low-degree facts of [Akbar Davoodi, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3). The degree estimates follow the method of APEX and the analysis in [the line-two proof](TWO.md). We recheck the larger budget here. In particular no hypothesis of global readiness is imposed.

Write \(g,s\) for the maximum orders of increasing paths ending and starting at a vertex. A path ending at a strictly lower neighbor is a lower input. Its order plus the suffix order \(s\) is at most seven. A vertex is ready if raising just its label one unit gives a seven-path ending there or an eight-path anywhere. A vertex missing a strictly higher peak is ready. A ready vertex with a unique strictly higher neighbor forces a degree jump of one and \(g\ge6\) at that neighbor by O (1). If the first vertex has \(g\le5\), a six-path to the neighbor can avoid both the first vertex and any prescribed other peak of the neighbor's degree. Every four-peak has \(g=7\) with every equal neighbor on every such path, and of two nonadjacent four-peaks one has a seven-path avoiding the other.

By F the minimum degree is two, every low (degree two) is ready, every cubic has a high neighbor, and every cubic with just one high neighbor is ready. Paired lows occur at row ends, with the four cubics of a row giving inputs of orders \(6,5,5,6\), all to four-peaks by the insertion in NEAR. All other lows are isolated among lows. Off rows the cubic components are paths or cycles of order at most six. Write \(Z\) for singleton cubics with two lows and \(Y\) for vertices of cubic pairs with one low at each end.

O assigns initial weight \(12(359d-1025)\) to each degree \(d\) vertex. A high vertex of degree \(k\) with \(r\) high neighbors has \(3075(k-4)+1233r\) after sending 1233 per lower position below degree four. Its further transfers, costs and refunds in O leave nonnegative residuals in disjoint groups, so any retained amounts add. A direct charge at a low neighbor needs \(s\ge4\), and is at most 1307. At degree at least five only direct charges can occur from below degree four.

## Degrees six and above

For \(k\ge6\) a vertex retains at least \(3075(k-4)-615k\) in the absence of direct charges. Otherwise there is a successor requiring no transfer, giving the bound
\[
 3075(k-4)+1233r-1848(r-1)-1307(k-r)=1768k-10452+692r .
\]
For \(k\ge7\) these bounds are at least 4920 and 2616 respectively, and the second requires another such vertex. Both are impossible. A directly charged six starts a suffix of at least four sixes. Each costs at least 848 and the two internal ones at least 1540 each, totaling at least **4776**. Thus each six costs at least 2460 and there is at most one, terminal.

If a six touches a five, that five cannot request a transfer there. By O (4) this would require its sole neighbor of degree at least five to be the six and its suffix order to be at least five, whereas that suffix order would be two. Thus the six saves an additional 1848, leaving only 396 elsewhere. Write \(j\) for the five's number of neighbors of degree at least five and \(t=r-j\). For \(j=1\) it pays only ordinary transfers and retains at least 1848. For \(j=2\) the bound of O (4), even after paying extra for special neighbors, is \(1620-148t\ge1176\). For \(j\ge3\), allowing also 920 for each possible request, the bound is \(1620j-148t-3460\ge1104\). Each exceeds 396. No six touches a five.

## Adjacent fives

There are no six–five edges, so every five is a peak. The peak exclusion in F rules out special transfers to fours, and O (4) rules out requests from other fives. If a five \(v\) has just one equal neighbor \(c\), a positive direct charge at \(v\) requires a low \(x\) between \(v\) and a cubic of \(Z\) or \(Y\). Insert the missing edge \(xc\). Raising the peak \(c\) enables no new direction on old edges, and \(c\) can only be last. Using the new edge gives at most four vertices through \(x\), then \(c\). Otherwise the new step enters \(x\) from the cubic after at most three predecessors, and the continuation through \(v\) can use only \(v,c\). Both fail. Thus no direct charge occurs, leaving at least
\[
 3075+1233r-1848(r-1)=1848+615(5-r).
\]
For \(j\ge2\) the ordinary bound is \(692r+1848j-3460\ge1620\). Three fives incident with edges on fives would cost at least 4860. Hence any such edge forms the only pair, with suffix order two at each endpoint. This costs at least 3696, excluding a six, and at most one of the eight remaining positions can be below degree four.

Each four \(w\) meeting this pair has \(g(w)\le5\), since the pair can be appended. Thus it touches no end peak (a four-peak whose unique high neighbor is this nonpeak), as the latter would need \(w\) penultimately. Write \(b,t\) for its counts of higher and equal neighbors, and \(m\le t\) for the number of deficient nonpeaks requesting payment from it in O (9). If \(m<t\), its residual is at least
\[
 4388b+1352t-944m-5228\ge512.
\]
If \(m=t\), every equal neighbor leads only to end peaks or a terminal higher neighbor apart from the edge back to \(w\). Hence \(s(w)=3\), also when \(t=0\), as its higher neighbors start suffixes of at most two vertices. Allowing 431 per lower position and 2132 per request gives
\[
 3512b-468t-1724\ge384 .
\]
These bounds are additive since all the recipients have \(g\le5\) and none is a deficient sender. At least seven incidences require at least four distinct fours, so \(3696+4\cdot384>4704\). This proves independence of the fives.

## Four-peaks with many high neighbors

In fact **every four-peak has at most two high neighbors**. We give the details before excluding the lone six. All neighbors above four are terminal, each transferring 1848 per adjacent four. Call a four-peak large when its high degree \(r\) is at least three. All its high neighbors are fours. A four-peak with \(r=1\) adjacent to a peak is in a matched pair by O, so cannot meet a large peak.

A four-peak \(u\) with \(r=2\) and both neighbors peaks either belongs to an isolated triangle in the fours or has two adjacent large neighbors. Indeed both neighbors have high degree at least two, so \(s(u)\ge3\). If nonadjacent, a seven-path to one avoiding the other would require \(u\) penultimately with at most four lower predecessors. If adjacent and one has high degree two, the seven-path to the other has to include both \(u\) and this degree-two neighbor in the high subgraph. They attach to the rest only through the target, which therefore has no other high neighbor. Call \(u\) a shared tip in the large-neighbor case.

By O a large peak has at least \(1233r-1827(4-r)\) before payments for short peaks. Allow 594 per shared tip at each neighbor, whether needed or not. A large peak with \(r=3\) cannot have two shared tips. Its sole remaining neighbor would have to serve both. In a seven-path to this remaining neighbor, the segment of fours before the target would then have to contain both tips, each adjacent there only to the first large peak. The segment is exactly the two tips and that peak, so the target also has \(r=3\). This gives a diamond. Every vertex of the diamond starts a four-path, and a seven-path to one tip avoiding the other can use only three fours and at most three lower vertices, impossible. An \(r=4\) peak costs at least \(4932-3\cdot594=3150\), since at least one neighbor is not a tip if any tip occurs. Two such peaks exceed the budget. With only one, each shared tip needs a different \(r=3\) partner, costing at least 1278. Thus the total is at least 4932 even if some tips occur, excluding \(r=4\).

Consequently, with \(a\) large peaks and \(c\) shared tips, their combined cost is at least
\[
 1872a-1188c,\qquad 2c\le a .
\]
In particular \(a\le3\).

Here are two local estimates used to finish. At a nonpeak four \(w\) write \(b,\ell,t\) for its counts of higher neighbors, end peaks and other fours. If it meets a four-peak of high degree at least two then \(s(w)\ge3\). The following applications of O count each shortfall only at its assigned payer.

* If \(g(w)\le5\) then \(\ell=0\). With \(m\) deficient neighbors, O (9) gives at least \(4388b+1352t-944m-5228\), plus 1188 for each large neighbor since it never requests payment. In particular a large neighbor gives at least 1700. If the sole neighbor apart from deficient neighbors among the \(t\) is a peak, a seven-path to that peak must use \(w\) penultimately. Indeed each deficient neighbor leads only to end peaks or a higher vertex away from \(w\). This contradicts \(g(w)\le5\).
* If \(g(w)=6\), O (5)–(8) give at least \(6304b+208\ell+3268t-12892\) before any request from another nonpeak, plus 1188 for each neighbor among the \(t\) that cannot request as a short peak. At \(b=t=1\) the neighbor must be a nonpeak by O (7), impossible here. At \(b\ge2\) or \(t\ge3\) the bound is at least \(2984-572\) even allowing for a deficient neighbor. At \(b=1,t=2\) no deficient neighbor can request by O (8), and the bound is at least \(-52+208\ell\) before the 1188 improvements.

Thus a nonpeak touching a large peak costs at least 1136, or 2324 if touching two large peaks. None of these nonpeaks can itself be a deficient sender.

If \(a=3\) or \((a,c)=(2,0)\), at most 960 remains. No large peak touches a nonpeak. Nor can a large peak \(A\) touch a peak \(u\) of high degree two with a nonpeak \(w\) as its other neighbor. Indeed at \(g(w)\le5\) the first estimate requires \(t-m\ge2\), costing at least 1864. At \(g(w)=6\) only \(b=1,t=2\) with both neighbors counted by \(t\) peaks is affordable. Write \(v\) for the other. Then \(v\ne A\), and \(v,u\) are nonadjacent. A seven-path to either avoiding the other must use \(w\) penultimately, with at most an end peak of \(w\) before it at degree four, so cannot contain the target's other high neighbor. Thus each large peak can touch only other large peaks and shared tips. With at most three large peaks and at most one shared tip there is always a large peak without a tip in these cases, a contradiction.

If \((a,c)=(2,1)\), write \(A,B\) for the large peaks, \(u\) for the tip and \(v,w\) for their respective remaining high neighbors. If \(v\) is a peak it cannot be adjacent to \(B\), since it would be a second tip. Every seven-path to \(B\) must include \(u,A,w\) before \(B\). In that segment of fours, \(u\) is an endpoint adjacent only to \(A\), so \(A\) must use \(v\) as well. A seven-path to \(v\) avoiding \(B\) would need \(A\) and another high neighbor of \(v\), impossible since deleting \(B,v\) leaves \(A\) connected among fours only to \(u\). This violates avoidance. Thus both \(v,w\) are nonpeaks. They cost at least \(2\cdot1136\) if distinct or 2324 if equal, more than the remaining 2148.

If \(a=1\), take a seven-path to the large peak \(A\). In its segment of fours before \(A\), consider the middle of the three neighbors of \(A\) in path order. It has two other equal neighbors on the segment, so must be a nonpeak \(w\), with \(b=1,t=3\). Indeed each direction from \(w\) in the segment must reach a different neighbor of \(A\), so neither can go to an end peak or to a deficient neighbor (which could only continue to an end peak among fours). Thus \(m=0\) in the first estimate. At \(g(w)\le5\) the lower bound is \(-840+3\cdot1352+1188=4404\), and at \(g(w)=6\) it is \(3216+1188=4404\) as well. This exceeds the remaining 2832, finishing the proof about large peaks.

## Simultaneous defect budget

Use the simultaneous allowance proof of CUBIC. We give its scope and the resulting bounds for this range. Let \(n_6\in\{0,1\}\) count sixes. At the six, set aside 2460. After paying 1848 per adjacent four, each terminal above four now retains 615 per neighbor below four, before exceptional allowances.

An exceptional component of cubics is one outside rows, \(Z,Y\). Its raw balance sums \(624+1233h-1842i\) over its vertices (\(h,i\) high and low neighbors respectively), less 913.5 per low incidence for the opposite side and 1293 per high incidence supplying six for the refund in O. This already excludes paths of order six, cycles shorter than six, paths of orders two and four with both ends free, and paths of order four with one free end. A free end has no low. A five-path with just one free end supplies six only at that free end, so costs
\[
 3\cdot1857+3090+15-913.5-2\cdot1293=5176.5 .
\]
With both ends free there are no refunds and the cost is higher. Thus every five-input (maximum input order exactly five) comes from a cubic with a unique high neighbor.

Set aside 431 per exceptional high incidence of input order at most four, 401 at order five and zero at order six. Set aside another 215.5 per exceptional low incidence, at the high neighbor of an opposite \(Z\) in place of its covered charge, or out of the unused reserve (at least \(913.5-609\)) otherwise. There is no loss of validity when the same low gives two incidences. Then a singleton without lows costs \(4323+3\cdot431\) and a triple with a free end at least \(4048.5+4\cdot431+215.5\), both impossible. The complete remaining list follows. The counts are cubic vertices \(N\), high incidences \(H\), low incidences \(I\), and six- and five-inputs \(c_6,c_5\). Costs \(E\) add with multiplicities.

| component | raw | \(E\) | \((N,H,I,c_6,c_5)\) | input orders per high incidence |
|---|---:|---:|---|---|
| singleton with one low |334.5|1412|(1,2,1,0,0)|2,2|
| pair with one free end |2191.5|3700|(2,3,1,0,0)|2,3,3|
| triple with two low incidences |60|1784|(3,3,2,0,0)|4,3,4|
| four-path with two low incidences |1917|4012|(4,4,2,0,2)|5,4,4,5|
| five-path with two low incidences |1188|2852|(5,5,2,2,2)|6,5,4,5,6|
| six-cycle |3384|3384|(6,6,0,6,0)|six at each|

The table permits one low at both ends of a path. Its input orders remain valid since one can start at that low and enter from either end.

Here are details ensuring simultaneous use of these costs. For \(s\le2,s=3,s\ge4\) the caps per lower position after allowances are respectively \(431,1129,1827\) at peaks and \(431,1827,3223\) at nonpeaks. The new charges fit these caps. For \(s\ge3\) an input of order three costs at most 683 at a peak and 1381 otherwise, and one of order four at most 431. Direct low charges are at most 1307, reduced to 609 at \(s=4\) and zero at \(s\le3\). An incidence at \(Y\) costs zero for \(s\le2\).

* A terminal four needs an exceptional six-input with refund 1293 or two row ends refunding 431 each by O. At a matched peak two five-inputs are needed by the seven-path to its mate and O (1) applied to the first input avoiding the mate. Thus \(2\cdot401+431=1233\) suffices. At high degree two a four-peak with only peak neighbors is in an isolated triangle, with \(s=3\), retaining at least 208. Otherwise assign any deficit, at most 1188, to an adjacent nonpeak.
* Sum each nonpeak four with its end peaks, keeping any surplus on them. At \(s\le2\) necessarily \(t=0\), and the balance is at least \(3512b-490\ell-1724\). At \(s\ge3,g=6\) the earlier bound \(6304b+208\ell+3268t-12892\) applies before grouping arms, adding 1188 for each nonpeak among the \(t\). At \(b=1,t=2,\ell=0\) the apparent negative bound of \(-52\) with two peaks is covered as in CUBIC. Avoidance forces the peaks adjacent, giving \(s=3\) and saving 1396 at the lower position.
* At \(g=6,s\ge3,b=t=1\) call the vertex an arm. Every six-path to it needs the sole other four besides end peaks penultimately by O (7). This other four is a nonpeak. If its \(g=6\), the two form a disjoint pair as in CUBIC. The side estimates in its pair table are unchanged, including the 431 allowance for a four-input. Each side needs a five-path avoiding its mate. The only possibly negative side has two end peaks, just one supplying a three-input, and costs at most 572 net. A second such side or any opposite side with a unique supplying peak and no direct four-input violates avoidance between the two unique suppliers. The other cases cover 572. If instead the neighbor has \(g\le5\), group the arm there with lower bound \(-2132+208\ell\).
* At \(s\ge3,g\le5\) there is no end peak. With \(m\) adjacent arms, \(a'\) other nonpeaks and \(L'\) end peaks on these arms, the combined lower bound is
\[
 4388b+1352t-944m-5228+1188a'+208L'.
\]
For \(m<t\) this is at least 512. For \(m=t\) the suffix order is three, so the lower-position cap here is 431 since neither \(Z\) nor \(Y\) is possible by O (1). The resulting bound \(3512b-468t-1724+208L'\) is positive.

These checks use a higher terminal only at the last step of a path or for its 1848 transfer. They prove in particular, for \(W_c,W_l\) the counts of cubic and low neighbors by incidence at terminals above four, that
\[
 2460n_6+\sum E+184W_c+615W_l+\mathcal R\ \le\ 3984+60i. \tag{1}
\]
Here \(\mathcal R\) comprises the remaining grouped residuals of the fours after the allowances, including any further savings under the caps. Each cubic neighbor \(z\) counted in \(W_c\) must be a singleton with one low or the free end of the listed pair, by O (1). These components each contribute **at most one** to \(W_c\). Indeed \(z\) has two high neighbors and misses at least one high peak, hence is ready. Since \(g(z)\le3\), raising it must enable a step from a four. Thus the second high neighbor is a four \(U\), and \(g(U)\ge6\), since at most one terminal can follow the raised \(z\).

In fact **\(W_l=0\)**. If \(x\) is a direct low at a terminal above four, on raising it the seven-path ending there or the eight-path through it needs six predecessors from its cubic neighbor. Only the five-path is possible. Write it as \(x,c_1,\ldots,c_5,y\), where \(y\ne x\). Let \(U\) be the four at \(c_5\), necessarily terminal from the opposite six-input. Insert \(xc_5\). Now \(x,c_5\) have labels three and four. At most four vertices precede \(x\) along the broken cubic chain, so use of the new edge followed at most by \(U\) gives at most seven. The step \(c_1,x\) without the new edge also stops too soon. The only remaining new step is \(U,c_5\), which ends the path. Its seven-vertex prefix is valid with the original labels, avoiding \(c_5\). Thus \(U\) needs another six-input.

Let \(R\) be the number of rows, \(A\) the number of terminal fours, and \(c_6\) now the total exceptional six-input count. Each terminal four needs two row ends or at least one exceptional six-input. As all these inputs go to terminal fours, \(B=R+c_6-A\ge0\), and their combined residual in \(\mathcal R\) is at least \(1724B\) by allowing 431 per position, then replacing that cost by a refund of 431 per row end or 1293 per exceptional six-input. The extra input at \(U\) forces \(B\ge1\), since the total number of row ends is even. But \(2852+615+1724=5191>4704\), a contradiction.

## The lone six

Suppose a six exists. By (1) at most 2244 remains. Some four must meet the six, since six lower positions already cost \(6\cdot615\) before allowances in O. No four meeting it can have \(b\ge2\). For \(s\le2\) the bound is at least 4320. For \(s\ge3,g\le5\) it is at least 3956, and for \(g=6,s\ge3\) even \(2984-572\) suffices by O (6)–(8) before allowances. Thus if a five existed, the four with sole higher neighbor the six would miss that peak and be ready, contradicting the degree jump in O (1). There are no fives.

We spell out why the smaller-budget structural arguments now apply. The six acts as the common higher terminal in CUBIC and CLUSTERS. No replacement of the graph is required.

1. By (1) the only possible exceptions are one singleton with one low or one triple. In the latter case at least one end low meets \(Z\) by the last argument in CUBIC. Indeed otherwise at each end the 215.5 allowance can be increased to at least 735.5 (an unused reserve, or \(913.5-609\) plus a 431 allowance at a paid direct position). This costs at least \(1784+1040\). Thus the ends have distinct lows. The row and matched-peak hypotheses of CLUSTERS are unchanged.
2. Apply the local analysis in CLUSTERS from “First reductions” through “Remaining high positions”, with 2244 in place of 2964. Its only uses of a five in the path analysis are to append a terminal strictly above a four, or to count such neighbors in \(b\). Every appended vertex is last and earlier vertices have degree at most four. Its prefix and avoidance tests use four-peaks and cubics, never readiness of a nonpeak four. Its inequalities count the higher vertex only by the transfer 1848 at each contact. The singleton exclusion uses the upper bound on suffix orders and low readiness, also valid with this terminal. In particular the triangle case already exceeds 2244 at \(2272+208L'\) and the two-arm case costs at least 2888 or requires the excluded singleton. The only lower positions at a higher terminal could have come from the singleton, since \(W_l=0\). Thus the six has six four-neighbors.
3. Consequently the four-nonpeaks consist of \(M\) ordinary pairs and \(S\) three-arm stars, each nonpeak with one higher neighbor, so \(2M+4S=6\). There are \(4M-h\) end peaks on pairs, with \(h\) positions directly on the paired nonpeaks, and \(3S+P\) end peaks on stars. The other fours outside the pairs, stars and their end peaks are terminal or matched peaks. Use the position and low-incidence count of ALL (1)–(6) with no triangle group. Its incidence restrictions depend only on suffixes and four-peak status, unaffected by having one common higher terminal. We give the calculation to avoid using any integrality assertion about the number of fives.

Let \(J\) count matched peaks, \(b_0=R-A\ge0\), \(v=R-J\ge0\) by the row demands, \(T\) count triples and \(q\le T\) their middle inputs at pair end peaks. There are \(3M+F\) three-inputs there with \(F\ge0\). Write \(D_p,D_s\) for direct lows at pair and star end peaks, \(u\) for \(Y\) positions at terminal or matched fours or directly on paired nonpeaks, and \(Q\) for \(Z\) positions in those same locations. With \(Y_*,Z_*\) counting vertices, ALL gives
\[
\begin{aligned}
Y_*&=3M+F-q+u,& Q&=3J-4b_0-3T+q+h-u,\\
Z_*&=Q+9M-3h-F-D_p+12S+2P-D_s,\\
d&=Y_*+2(3S-P)+D_s+2T-2Q\ge0,& u&\le d+2h .
\end{aligned}
\]
Here the \(2Q\) low incidences need distinct opposite incidences among \(Y\), star arm \(Z\), star direct lows or triple lows. The last inequality is ALL (3), using the sole-candidate insertion at a low. In particular \(Y_*\) and \(D_p+D_s\) are even, \(d\equiv D_p\pmod2\), and
\[
 d\equiv F-2P+D_s+8(b_0+T)-2h\pmod3.
\]
The lower degree counts in ALL (4) remain
\[
 n_2=2R+Z_*+(Y_*+2T+D_p+D_s)/2,\quad
 n_3=4R+Z_*+Y_*+3T,\quad
 n_4=R-b_0+J+6M-h+7S+P.
\]
Use \(1129\) for the six in \(D\) in place of the formal \(770(2M+4S)/5\), a difference of 205. Substitution yields
\[
\begin{aligned}
2244\ge12D-2460={}&60v+1724b_0+1784T+2584h+1008S+208P\\
 &+1144F+252q+1218D_p+520D_s+698d-252u .
\end{aligned}
\]
The terms in \(h,d,u\) total at least \(2080h+446d\).

* If \(S=0\), then \(M=3,P=D_s=0\), and \(D_p\) is even, hence zero. At most one of \(b_0,T,h,F\) is positive and then it equals one. For \(b_0=1\) or \(T=1\), even \(d\equiv2\pmod3\) costs at least 892, too much. For \(h=1\) or \(F=1\), even \(d\equiv1\pmod3\) costs at least 1784, also too much. With all four zero, \(d\) is a multiple of six and hence zero. Thus \(u=0\), giving odd \(Y_*\).
* If \(S=1\), then \(M=1\) and at most 1236 remains. Hence \(h=b_0=T=0\), and \(D_p=0\) by parity and cost. If \(F=1\), then \(d=P=D_s=0\), contradicting the congruence modulo three. Otherwise \(F=0\), so \(u\) is odd by parity of \(Y_*\), and even \(d\ge u\) must equal two. Only 344 remains, forcing \(D_s=0,P\le1\). But \(2\not\equiv-2P\pmod3\) for either value.

Thus the six is impossible. This proves the claim. For the remaining maximum-five case the four-peak bound, cubic table and (1) apply with \(n_6=W_l=0\). No classification of the remaining four-components or assertion of attainability at these orders is made here.

## Verification

Run `python3 -IBO three_top.py` from this directory. The check covers the order and local budget comparisons, recomputes the cubic table with doubled integer costs, tests the six identity on an affine basis and exhausts the small six-case parity relaxation through 2244. The ranges follow from the bound with \(2080h+446d\) and \(P\le3S\). The path arguments are analytical.
