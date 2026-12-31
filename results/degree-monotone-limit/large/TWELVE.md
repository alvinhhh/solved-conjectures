# The tree bound at order twelve

For [Problem 15 of Žarko Ranđelović](https://arxiv.org/pdf/2612.26514#page=12),
\[
               \lim_{n\to\infty}\frac{h(n,12)}{n}=\frac{1415}{972}.
\]
More generally \(972e\ge1415n\) for every finite ready saturated graph at \(k\ge12\). This gives the lower bound on the limits by [reduction to ready graphs](../PROOF.md). At order twelve the [diameter-eight tree](PROOF.md) has \(24\) leaves and \(22\) other vertices, giving \(41(22)+70=972\) vertices and \(60(22)+95=1415\) edges in the construction.

We use structural lemmas from [L](LOWER.md), [D](DEPTH.md) and the arguments at [order ten](TEN.md) and [order eleven](ELEVEN.md). We specify the accounting throughout. A fourth level of the degree-four tree now enters the proof. Another change is that two expensive peaks in a triangle may need to pass a small amount to a vertex **outside** the triangle.

## Setting and inputs

Put \(q=k-1\ge11\). Paths are simple and increasing means nondecreasing ambient degrees. Saturation forbids order \(q+1\) but requires it after inserting any nonedge, raising both endpoint degrees. Readiness means that at each vertex, raising its label alone gives order \(q\) ending there or \(q+1\) anywhere. Use \(g,s\) for maximum original orders ending and starting at a vertex. Across a strict increase \(u,v\), we have \(g(u)+s(v)\le q\).

From [L], “Path constraints” and “Cubic components and rows”, and [D], “Structural inputs”, retain these facts.

* A peak has no strictly higher neighbor. Every peak has \(g=q\), and all paths of this order to it contain every equal neighbor. At two nonadjacent peaks of the same degree, such a path exists to one avoiding the other. The successor of any equal neighbor other than the penultimate vertex on a path of order \(q\) to a peak is itself a peak, by rotation. In the graph on its degree class a peak is not a cut vertex, and if incident to a bridge it has only one equal neighbor.
* A vertex with just one strictly higher neighbor forces that neighbor to be one degree higher and to have a prefix of order \(q-1\) avoiding the given vertex. This prefix can also avoid any specified different peak of the higher degree.
* The minimum degree is two. Lows of degree two induce singletons and pairs. An isolated low has a cubic neighbor. Whole cubic components have density \(3/2\) and can be set aside. The other components induced by the cubics are cycles or paths of order at most \(q-1\), with at least one high neighbor of degree at least four at each cubic. A row is a path of \(q-3\) cubics with a paired low at each end. The rows account for all paired lows. Ordinary paths and the special paths below have at most one isolated low at each end, up to two at a singleton, and none at order \(q-1\).

## Bills through the cubic level

Give each vertex \(486d-1415\). This totals \(972e-1415n\). A low needs 443, a cubic has 43, a four has 529, a five has \(1015=5(203)\). A bill is an amount to be paid by the indicated high vertex, with negative bills interpreted as refunds.

Let \(Z\) be a singleton cubic component with two lows, and \(Y\) a vertex of a two-vertex cubic component with a low at each end. Their unique high neighbors are fours with \(g\ge q-1\).

* Bill \(B=283\) at each \(Z\), so it pays 163 per low. At a \(Y\) pay 280 if its low also meets a \(Z\), and \(443/2\) otherwise, billing the payment less 43 to its high neighbor. This costs at most 237.
* At a low between two \(Z\)'s share the remaining 117 equally among the distinct high neighbors of the two \(Z\)'s with \(s\ge q-3\), through one incidence each. By [L], “Costs at high vertices”, there is at least one such vertex and a sole qualifier is not a peak. Thus the cap through a \(Z\) is 400 for a peak and 517 for a nonpeak.
* When a low touches a high vertex and a \(Z\), a \(Y\) or a singleton cubic with one low, bill the high vertex directly 280, \(443/2\) or 160, respectively. These require \(s\ge q-2,q-3,q-2\), by raising the low. Indeed the prefix through it has at most three, four or three vertices, and the continuation must use the high vertex. At a low with any other cubic neighbor and a high vertex bill the latter 120.
* Aside from rows and these special components, ordinary cubic paths pay the remaining balance at each low, divided equally if both its cubic neighbors are ordinary. This costs at most 323 per low and at most 283 at a singleton. If both incidences are with the same low, count the two shares separately.

On cycles refund 43 per vertex. On rows use the following table for each high incidence. For ordinary paths let \(h\) be the number of high neighbors there.
\[
\begin{array}{c|rrr}
\text{prefix order at the cubic}&\text{row}&\text{ordinary }h=1&\text{ordinary }h\ge2\\\hline
q-1&-37/2&-43&-320\\
q-2&6&6&-244\\
q-3&170&170&-244\\
q-4&115&145&-244\\
5\ \text{through}\ q-5&115&145&0\\
1\ \text{through}\ 4&115&175&120
\end{array}
\]
A row has at least eight vertices. From either end the prefix orders begin \(q-1,q-2,q-3\) and the remaining vertices have prefix at most \(q-4\). Thus already \(8(43)+2(-37/2+6+170+115)=889>886\) covers both paired lows.

Here is a check of all ordinary paths.

1. A singleton with one low has exactly \(43+2(120)=283\). A pair has at most one low, with at least one bill of 175 and two of 120 when it occurs. At orders three and four a single low can use its end and an interior, and two lows have \(3(43)+3(175)>646\) at order three and \(4(43)+4(145)>646\) at order four.
2. For \(5\le m\le q-3\), all \(m-2\) interiors bill at least 145 because their prefix orders are at most \(m\). Two low incidences are covered by \(5(43)+3(145)>646\). A refund needs an end with at least two high neighbors. One such refunding end requires \(m\ge q-5\ge6\), with \(6(43)+4(145)>323+2(244)\). Two refunding ends require \(m\ge q-4\ge7\) with no lows, and \(7(43)+5(145)>4(244)\).
3. At \(m=q-2\) exclude the two extreme interiors, leaving at least five at 145 or more. With two lows, one low or none use respectively \(646+86,\ 323+640,\ 4(244)\), all below \(9(43)+5(145)\). At \(m=q-1\) even \(10(43)+6(145)>4(320)\) suffices.

In particular the following caps hold.

* Every lower charge at \(s\le q-4\) is at most 283. A charge at a high vertex through a lower input with \(g\ge3\) is at most 237, with \(g\ge4\) at most 175. At \(g\ge q-3,q-2\) on that input the caps are 170 and 6.
* At a high vertex with \(g\le q-2\) or of degree at least five, any lower charge is at most 120 except for the three direct bills. A lower input there with \(g\ge5\) costs at most zero, and one with \(g\ge q-4\) refunds at least 244. This follows from the unique-higher-neighbor test, excluding all cubic inputs with \(h=1\).

## Funding and small components

Send 203 per neighbor of degree four, increasing to 350 when that four has just one high neighbor, strictly higher, and lower bills exceeding its ordinary budget \(W=529+203=732\). As in [the order-eleven proof](ELEVEN.md), this special case needs a direct bill. Indeed at \(g=q-1\) the higher neighbor is terminal and the three lower bills cost at most \(6+2(283)\). Otherwise without a direct charge the expense is at most 360. Thus \(s\ge q-3\), and \(529+350>3(280)\) covers all three. The sole higher neighbor is a five with \(g\ge q-1\), necessarily a nonpeak by insertion from the directly charged low. The same insertion argument as in [D], “Funding from degree five and above”, applies also to the singleton with just one low. At most four vertices are possible through the low before the two high vertices. The five has a strictly higher and an equal neighbor, since its own higher successors are terminal.

For a five with \(j\) neighbors of degree at least five, \(j=0\) uses at most \(5(203)\). At \(j=1\) there is no special transfer. Pass a possible shortfall, at most \(4(280)-1015=105\), to the sole such neighbor. This needs a direct bill, so an equal recipient must be a nonpeak as in [D]. At \(j\ge2\) use \(3(280)\) if there are no special transfers or equal shortfalls to pay. Otherwise there is a strictly higher successor. Pay at most \(350(5-j)+105(j-1)\le1155\), passing any shortfall of at most 140 to that successor. At degrees \(d\ge6\) use \(203d\) without direct bills and \(280(d-1)\) with them, since in the latter case a successor takes no payment. Both fit \(486d-1415\) already at six with increasing slack.

Hereafter internal degrees and bridges refer to the graph of the fours.

**Isolated peaks and pairs.** An isolated peak needs an input with \(g=q-1\). If it is a row end, a second such input is forced by [L], “Degree-four peaks”, so \(2B-37=529\). With two high neighbors the input refunds 320, giving \(3B-320=529\). In the remaining case the input refunds 43 and has a unique high neighbor. A prefix avoiding it requires another input of \(g\ge q-2\), giving \(2B+6-43=529\). A peak adjacent to just one equal neighbor, also a peak, belongs to an isolated pair. Each needs an input with \(g=q-2\) to supply the other. With two high neighbors the refund gives \(2B-244<529\). With one the prefix avoiding that cubic and the opposite peak requires a second such input, and \(B+2(6)<529\).

An **end** is a peak whose only equal neighbor is a nonpeak. Send its positive deficit to that neighbor, at most \(F=3(400)-529=671\), at most 320 if \(s\le q-4\). For a peak of internal degree two the positive deficit is at most \(S=2(400)-529=271\), at most 37 if \(s\le q-4\).

**Small triangles.** Settle first the latter peaks with a positive deficit and \(s\le4\). Both lower inputs must be \(Z\)'s, since even \(283+237<529\). The structural proof in [order ten](TEN.md), “Small deficits at peaks of internal degree two”, applies. For clarity, the two equal neighbors must be adjacent. Otherwise the shortest path between them avoiding the peak gives a four-cycle. Both neighbors are peaks by the \(s\) bound, and their avoidance test would force the given peak penultimately, too short. In the triangle any further neighbor at this level must be a peak with no exits beyond the two triangle neighbors, again by the \(s\) bound. If adjacent to both, the four-cycle in both directions forces both to be peaks with no exits. The nonadjacent opposite peaks then cannot avoid one another in an order-\(q\) path. They would need the two common neighbors with at most \(q-4\) earlier lower vertices. Thus any further neighbor is an end. In particular the triangle has no other obligations apart from such ends.

If all three are peaks, a lower input of prefix order \(q-3\) is needed to start an order-\(q\) path, so \(5B+170=1585<3(529)\) covers all bills. Otherwise a nonpeak in the triangle has a strictly higher neighbor, necessarily terminal, and at most one remaining slot outside those three incidences. Every peak in the triangle has \(s\le4\) and each end has \(s\le5\). A nonpeak can pay both possible deficits in addition to its remaining slot since \(320+2(37)<732\).

## Splits and a triangle payment

Call a remaining peak with internal degree two and a positive deficit **short**, so \(s\ge5\). The structural arguments in [D], “Sharing peak deficits”, apply: a short peak between peaks forms a triangle with them and both have internal degree at least three. A peak of internal degree three has at most one short neighbor. They use \(s\ge5\), the peak tests and the continuation inequality alone.

At a nonpeak \(w\) write \(b\ge1\) for the number of strictly higher neighbors and \(t\) for the number of equal neighbors other than ends. An adjacent end forces \(g(w)=q-1\), so higher successors are terminal. Call \(w\) constrained if \(b=1,t=2\), it has both an end and a short neighbor, and \(s(w)\ge5\). Use these rules in order.

1. If the short peak \(x\) has a peak neighbor of internal degree two, send the full deficit to its other neighbor, necessarily a nonpeak. We treat these exceptional recipients separately below.
2. If \(x\) has a constrained neighbor \(w\), begin with halves. Put no more on \(w\) than its budget after paying its end. Send the rest to the other neighbor. As in [D], “Unequal shares”, the other non-end neighbor at \(w\) is a nonpeak, so \(w\) is penultimate on every order-\(q\) path to \(x\). Indeed if the other neighbor were a nonadjacent peak, avoidance would force a penultimate visit through the end, contradicting the continuation of order five. If adjacent and a peak, non-cutness there would exclude a long continuation at \(w\). Rotation now gives the penultimate assertion. Thus \(w\) has only one short neighbor and \(x\) only one constrained side. The opposite share is at most \(\max(S/2,F+S-W)=210\).
3. Otherwise divide equally, except that when exactly one side is a peak of internal degree three give it at most \(529-400=129\), moving any excess to the other side. The other share is at most 142.

At a peak with four equal neighbors at most one short neighbor can have a nonpeak on the opposite side, by rotation. If any short neighbor has a peak there, the triangle property provides at least one neighboring peak of internal degree at least three. Thus there are at most three shares, and \(210+2(142)<529\) pays them.

For a peak \(z\) of internal degree three opposite the constrained \(w\), a half-share already exceeds 129 only if \(x\)'s deficit exceeds 258. We check even that case. A non-\(Z\) lower slot at \(z\) costs at most 280, fitting with 210. With a \(Z\) slot the key observation is that if the end \(y\) at \(w\) has a \(Z\) input then this configuration is impossible. Indeed there is a prefix of order three at \(y\) from below, and the proof of [“The last increased split”](ELEVEN.md) uses only this prefix, the forced penultimate \(w\) and the single \(Z\) at \(z\). No maximum-price assumption on either support is needed. If \(y\) has no \(Z\), its bill is at most \(3(280)-529=311\). In that case place at most 129 on \(z\) and the rest, at most 142, on \(w\). This adjustment is made only for this pair.

It remains to pay when the two sides are both peaks of internal degree three. Write them \(a,c\). The triangle \(a,x,c\) has just two further equal-neighbor incidences at \(a,c\) altogether. It needs at most
\[
                        4(400)-3(529)=13
\]
extra. **Both further incidences lead to nonpeaks.** For a common neighbor, a peak there would have no exits by non-cutness, contrary to \(s(x)\ge5\). Otherwise suppose the third neighbor \(v\) at \(c\) is a peak. Test the nonadjacent peaks \(a,v\). To end at \(a\) avoiding \(v\), both \(x,c\) are needed, trapped immediately before \(a\) at this level. To end at \(v\) avoiding \(a\), one must use \(c\) penultimately with at most \(x\) before it among fours. Neither path can reach order \(q\), since \(s(c)\ge4\) via \(x,a\) and the third neighbor at \(a\), and \(s(x)\ge5\). The other direction is identical.

Charge any shortfall of this triangle to one of those two nonpeaks. It costs at most 13 per incidence. The triangles are disjoint at their three peaks by the one-short-neighbor property. Below we include this extra payment whenever it can occur.

## Nonpeaks of largest prefix order

Postpone the exceptional recipients of rule 1. As in [D], “Adjacent peaks of internal degree two”, they lie on cycles, have \(g\ge q-2\), have no adjacent end and are neither branches nor double attachments in the following definitions. All the prefix and bridge conclusions used to recognize those forms are independent of the amounts charged.

A regular short share costs at most 210. A triangle payment of 13 uses a different slot, through a peak of internal degree three. In particular one may bound a slot of either kind by 210. A bridge to a non-end vertex cannot carry either payment since a peak at the end of a bridge has just one equal neighbor.

Suppose \(g(w)=q-1\).

* At \(t=0\) we have \(s(w)=2\). For \(b\ge2\) use \(2(320)\). With \(b=1\) and a lower input of prefix order \(q-2\) use \(6+2(320)\). Otherwise each order-\((q-1)\) path to \(w\) arrives via an end with a lower input of prefix order \(q-3\). Three distinct such ends are necessary. Each needs another for its own order-\(q\) path, and with exactly two they would mutually require one another, contradicting avoidance. Their cost is at most \(3(170+2B-529)=621\).
* For \(t=3\) use \(3(210)\). When \(b\ge2,t\ge1\) we can use \(2(210)\) if \(t=2\), and at \(t=1\) its edge is a bridge and the only other slot costs at most \(F\).
* At \(b=1,t=2,\ s(w)\le4\) each short neighbor has \(s\le7\). Indeed a path starting at it either avoids \(w\), or splits there into a reversible equal prefix and a suffix, both of order at most four. Thus such a short deficit is at most 37, and \(320+2(37)\) suffices. At \(s(w)\ge5\) there cannot be two short neighbors. Adjacent ones would leave no continuation of order five. Otherwise avoidance forces \(w\) penultimately with entry via the remaining lower or end slot, contradicting the long continuation as in [D], “Branches”. A nonpeak with an end and a short neighbor is constrained and already covered by rule 2. With no end, \(517+210=727\) suffices provided a triangle payment does not occur at the same time as the short share.
* In fact at \(b=1,t=2,\ s(w)\ge5\), a triangle payment precludes an ordinary short share. The incident vertex \(a\) of a billed triangle has equal neighbors precisely \(x,c,w\) in the notation above. No short neighbor of \(w\) can then be adjacent to \(a\). If one existed, avoidance for that neighbor and \(a\) would again force \(w\) penultimately with entry via the remaining lower or end slot. Thus use \(671+2(13)<732\) if the only shares are triangle payments.
* At \(b=t=1,\ s(w)\le4\), the one non-end edge is a bridge, and \(2(320)\) covers the rest.

This leaves \(b=t=1,\ s(w)\ge5\). Call \(w\) a **branch**, attached to its non-end equal neighbor \(p\) by a bridge. Its two remaining slots are lower neighbors or ends, at most \(F\) each. Pass its positive deficit, at most \(M=2F-W=610\), to \(p\).

## Successive prefixes

Here are the first two levels, as in [D], “Branches” and “The second level”. Every prefix to the branch avoiding \(p\) has order at most \(q-4\), by concatenation with its continuation through \(p\). Hence \(p\) is a nonpeak requiring an order-\((q-2)\) prefix avoiding the branch. In fact \(g(p)=q-2\), \(s(p)\ge4\). A longer prefix avoiding the branch could append it and a higher vertex, and a prefix through the branch has order at most \(q-3\). The required prefix cannot come through another branch or from below. Thus at most two branches have the same attachment.

A **double attachment** \(p\) has two branches, one higher neighbor and a third equal neighbor \(u\). The edge to \(u\) is a bridge and \(u\) is a nonpeak. Every order-\((q-2)\) prefix to \(p\) arrives via \(u\), so \(u\) needs an order-\((q-3)\) prefix avoiding \(p\). Any longer prefix to \(u\) must come through \(p\): otherwise append \(p\), one of its branches and a higher neighbor. Thus
\[
                       q-3\le g(u)\le q-2,
\]
with every order-\((q-2)\) prefix arriving through \(p\). Pass the positive deficit of \(p\), at most \(N=2M-W=488\), to \(u\), pooling adjacent double attachments instead.

The following savings will be used. Paths to branches in these statements avoid the corresponding attachment.

1. At order \(q-4\) or \(q-5\), the last entrance is a lower input with \(g\ge q-6\ge5\), or an end with a lower input of \(g\ge q-7\ge4\). The first costs at most 175. At the end we have \(s\le q-4\), so the end costs at most \(175+2B-529=212\). Either saves at least \(671-212=459\) from an \(F\) slot. This saving passes through both \(M,N\), which exceed 459. For two distinct supplying ends at the same branch use the smaller of their sum and \(M\). In general a saving \(d\) against a maximal bill with deficit \(U>0\) reduces the passed amount by at least \(\min(d,U)\).
2. At order \(q-6\), entrance from below needs \(g\ge q-7\ge4\), saving at least \(671-175=496\). Entrance through an end needs a lower input of \(g\ge q-8\ge3\), costing at most 237 and saving at least \(400-237=163\). Two such end savings pass through both \(M,N\) in full.

**At order \(q-4\) there is a stronger saving.** An end at a branch has \(s\ge6\), by continuing through the branch away from that end. The lower input used for the prefix at this end has \(q-6\le g\le q-6\), so \(g\ge5\) and it costs at most 145. An input directly at the branch must likewise have \(g=q-5\), and costs at most 145. Thus either entrance saves at least \(671-(145+2B-529)=489>N\). The corresponding double attachment can balance without passing a deficit. In particular two adjacent double attachments balance, since each needs an order-\((q-4)\) prefix at a branch on the other side.

## Two double attachments at one vertex

Take a nonpeak \(u\) outside branches and double attachments. Let \(i,j\) count the adjacent branches and double attachments. If either is positive then \(g(u)\le q-2\), and \(u\) has no ends. Also \(i\le1\), and when \(i=1\) we have \(g(u)=q-2\), so \(j\le1\) by the forced penultimate double attachment.

First suppose \(j=3\). Each of the three needs an order-\((q-3)\) prefix at \(u\) avoiding itself. At least two of them supply such a prefix, through branches at order \(q-5\). Hence \(3N-2(459)<W\) suffices.

Suppose \(j=2\). Now \(g(u)=q-3\). A required order-\((q-3)\) prefix reaching \(u\) via a double attachment saves 459 on that side. If there is a lower slot then \(s(u)\le4\). Higher steps are limited by \(g(u)\), and a double attachment can give at most four vertices counting \(u\), ending through a branch. The lower cost is thus at most 120. If that slot supplies the prefix, it has \(g\ge q-4\) and refunds at least 244, exactly enough since
\[
                             O=2N-W=244.
\]
Otherwise use \(2N-459+120<W\). The same argument without the lower cost covers two strictly higher neighbors.

In the remaining case \(u\) has a single higher neighbor and a third equal neighbor \(v\), necessarily a nonpeak across a bridge. Call \(u\) a **center**. If adjacent centers occur, pool their two accounts as below. Otherwise pass the center's positive deficit, at most \(O\), to \(v\). Call this transfer active if positive. An active transfer means no order-\((q-3)\) prefix at \(u\) can enter via its double attachments. Every such prefix arrives through \(v\), so
\[
                             q-4\le g(v)\le q-3 .
\]
Indeed a prefix avoiding \(u\) can append \(u\), an attached nonpeak at each of the next two levels and a higher neighbor. A prefix entering via \(u\) has order at most \(q-3\), since it uses a prefix avoiding \(v\). In particular **every** order-\((q-3)\) prefix at \(v\) must arrive via that active center. Thus neither a branch nor a double attachment nor an exceptional recipient pays an active transfer. In the first two cases this also follows from the shapes of their neighborhoods.

### Adjacent centers

They have four incident double attachments in all, so must save \(4N-2W=488\). Suppose an order-\((q-3)\) prefix at a center enters from one of its own double attachments. This saves 459. That same double attachment also needs such a prefix avoiding itself. Coming from the other one saves another 459. Coming through the opposite center requires an order-\((q-6)\) prefix at a branch on that side, saving at least 163 there. Either suffices.

Otherwise every order-\((q-3)\) prefix at a center arrives through the other. On each side there is then a prefix of order \(q-4\) at its center entering from a double attachment, requiring an order-\((q-6)\) prefix at a branch. Entrance to such a branch directly from below saves 496, enough even after capping at \(N=488\). Otherwise call the ends that can supply these branch prefixes supplying ends.

There must be three distinct supplying ends. If there were only two, one per side, every order-\(q\) path to either one would require the other. Indeed it must arrive from its branch, then tracing backwards from the double attachment, the center on its own side, the opposite center, one of the opposite double attachments and a branch there. This requires the only supplying end on that opposite side. These two ends are nonadjacent peaks, contradicting avoidance. Select three supplying ends meeting both sides. At most two of the selected three are in any one double attachment, so the savings pass through in full. We have \(3(163)=489>488\), as required.

## Other nonpeaks of smaller prefix order

Take now a nonpeak \(u\) with \(g(u)\le q-2\), outside branches, double attachments, centers and the exceptional recipients postponed above. The case \(j=3\) is already settled. Write \(\ell\) for the number of incident active center transfers. If \(\ell>0\), then \(i=0,\ j\le1\), and \(j=1\) requires \(\ell=1\) by the order-\((q-3)\) prefix rule. Any single remaining equal edge besides these \(i+j+\ell\) is a bridge and costs zero. Indeed the counted edges are all bridges with no alternate exit from the attached pieces.

Here are two observations for the costs with an incident branch or double attachment.

* If exactly two other equal neighbors \(x,v\) are present, neither can cost more than 37. Triangle payments already satisfy this. Suppose \(x\) is short and \(s(x)\ge q-3\ge8\). The neighbor \(v\) must be a peak. Otherwise rotation forces \(u\) penultimately on each order-\(q\) path to \(x\), impossible. If the peaks \(x,v\) are nonadjacent, avoidance again forces \(u\) penultimately since the attached bridge leads nowhere else. If adjacent, the only exit at degree four from the triangle besides the attached piece would be through \(v\), impossible by non-cutness. Consequently a path starting at \(x\) can use at most six vertices: two before \(u\) and at most four counting \(u\) via the attached piece or higher successors, since \(g(u)\ge q-3\). This contradiction gives \(s(x)\le q-4\) and the desired 37.
* If there is one further equal neighbor and a lower bill exceeding 120, this bill is direct and forces \(s(u)\ge q-3\), starting away from the attached branch or double attachment. A branch there has \(s\ge q-2\), so an end at it has \(s\ge q-1\). Lower inputs at the end have \(g\le1\) and cost at most 280. Thus an end slot costs at most \(3(280)-529=311\), and a lower slot directly at the branch costs at most 517. The branch sends at most \(2(517)-732=302\). For an attached double attachment its two branches have \(s\ge q-1\) each. Neither can have an end then, and both their lower slots cost at most 280, so the double attachment sends zero.

The bounds at \(u\) now take the following form.

1. With \(i=j=0,\ell=0\), use the special transfer when needed, or \(2(280),\ 280+2(210),\ 3(210)\). With one active center and two lower slots we have \(s(u)\le5\). Indeed any path going into the center gives at most five vertices counting \(u\), and a higher step also gives at most five by \(g(u)\ge q-4\). Use \(O+2(120)\), or with fewer lower slots \(O+280,\ O+2(210)\). With two active centers the analogous bound gives \(2O+120\), and three use \(3O=W\).
2. If \(i=1,j=0\), a further equal neighbor is necessary. With two use \(M+2(37)\), with one use \(M+120\) or \(302+280\) by the observations. For \(i=j=1\), the prefix of order \(q-2\) at \(u\) via the double attachment forces a prefix of order \(q-4\) at a branch there. That double attachment sends zero. A possible lower slot has cost at most 120 since \(s(u)\le4\). Use \(M+120\).
3. For \(i=0,j=1,\ell=0\), two lower slots require an order-\((q-3)\) prefix from below, hence \(s(u)\le4\), so \(N+240=728\) suffices. With two further equal neighbors use \(N+2(37)\). With one lower slot and at most one further equal neighbor use \(N+120\) or, in the direct case, \(0+280\). Indeed a large direct bill needs a further equal neighbor since the double attachment and the higher steps give at most four vertices counting \(u\).
4. For \(j=\ell=1\), the order-\((q-3)\) prefix to \(u\) arriving through the center uses an order-\((q-6)\) branch prefix there. Hence the center sends at most \(O-163\). A possible extra lower bill is at most 120 by \(s(u)\le5\). Thus \(N+O-163+120<W\) suffices.

In these estimates a 13-unit payment and an ordinary share never use the same slot. An inactive center costs zero when treated as an ordinary equal neighbor.

## Exceptional recipients

Finally let \(w\) pay a full share for \(x\) by rule 1. Thus \(x\)'s other neighbor is a peak \(v\) of internal degree two. Write \(z\) for the other neighbor of \(v\). We use [D], “Adjacent peaks of internal degree two”. Its structural analysis applies unchanged. In particular \(z\) is a nonpeak, \(v\) is penultimate on every order-\(q\) path to \(x\), and \(g(w)\ge q-2\), excluding active center payments.

If \(w=z\), the triangle has no exit at \(x,v\), so any further equal neighbor at \(w\) is across a bridge. It cannot be an end or branch by [D]. If the fourth slot, besides \(x,v\) and a higher neighbor, is lower, it has \(g\ge q-3\) and costs at most zero. With an attached double attachment both \(s(x),s(v)\le6\), so the total is at most \(N+2(37)<W\). Otherwise use \(2S<W\).

If \(w\ne z\), [D] shows that \(w\) has three equal neighbors, none an end, branch or double attachment. With at most two short neighbors use \(2S+13<W\). With three, at most one can charge a full share by rule 1. Indeed two such neighbors cannot be adjacent, since then we are in the preceding triangle case and the third equal edge is a bridge. For two nonadjacent ones \(x,x'\), take an order-\(q\) path to one, say \(x\), avoiding the other. It must use \(w\), which cannot be first since \(x'\) could be prepended. It cannot be penultimate either, by the forced penultimate \(v\). But apart from \(x,x'\) there is just one remaining equal neighbor of \(w\) for both predecessor and successor there, and no lower slot. This is impossible. Hence \(S+2(210)=691<W\) suffices.

All transfers have now been covered. Summing proves \(972e\ge1415n\), as claimed.
