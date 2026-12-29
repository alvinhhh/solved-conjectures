# Lower components and high peaks at excess at most 135

Consider a finite simple graph \(G\) with no simple path of eight vertices in nondecreasing order of degree, in which adding any missing edge produces such a path with the degrees recomputed. Write \(n=|V(G)|\), \(e=|E(G)|\) and \(D=718e-1025n\). Order always counts vertices. A **high** vertex has degree at least four, a **low** has degree two, and a **peak** has no strictly higher neighbor. Let \(r(v)\) count the high neighbors of \(v\).

**Lemma.** Suppose \(n\ge364\) and \(D\le135\). Then the following hold.

1. The maximum degree is five. The fives are independent, each has five neighbors of degree four, and every degree-four peak has \(r\le2\).
2. The minimum degree is two. The lows induce disjoint edges and isolated vertices. Every paired low belongs to a row, a path of four cubics with a paired low at each end. Every high neighbor of a row vertex is a degree-four peak.
3. Outside the rows, the induced cubic components are among the following types. Here a listed low is isolated in the low subgraph.
   * A singleton with two low neighbors (\(Z\)).
   * Two adjacent cubics with a low neighbor at each end (both cubics belong to \(Y\)).
   * A singleton with one low neighbor and two degree-four neighbors.
   * A path on three cubic vertices with a low neighbor at each end.

   In the last two cases every high incidence has zero charge beyond the initial transfer, and the component retains at least \(334.5\) or \(60\), respectively, in the accounting below. The orders of the lower inputs are 2 at the singleton and \(4,3,4\) along the three-cubic path. Repetition of a low at two ends is not excluded by the list.

The last two types are possibilities left by the estimates, with no assertion of realizability. In particular the lemma does not classify degree-four nonpeaks.

## Inputs and conventions

The setting is Žarko Ranđelović's *On the saturation number for degree-monotone paths*, Problem 15. We use the [order-eight proof](../PROOF.md) (denoted by O), its [finite estimates](PROOF.md) (F), and the row insertion and initial surplus method of [the excess-83 argument](NEAR.md) (N). F uses Akbar Davoodi's *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1–2.2, for the low-degree structure. We give the additional comparisons for the larger budget, without using the excess-83 theorem as a black box.

By F, \(D\ge0\). Maximum degree at most three would give \(n\le46\), and at most two high peaks with maximum degree at least four would give \(2D\ge60n-4220>270\). With at least three high peaks, maximum degree four would give \(D\ge5n/7>135\). Thus the full accounting of O applies by F, including its readiness qualifications.

Write \(g(v),s(v)\) for the maximum orders of increasing paths ending and starting at \(v\). A lower input at \(v\) is such a path ending at a neighbor of strictly smaller degree. Its order plus \(s(v)\) is at most seven, since the degree ranges are disjoint. A vertex is ready if raising just its label by one produces a seven-vertex path ending there or an eight-vertex path anywhere. A vertex missing a peak of strictly greater degree is ready by F. In particular all lows, all cubics with just one high neighbor and all degree-four peaks are ready. For a ready vertex with only one strictly higher neighbor, O (1) forces a degree jump of one and \(g\ge6\) at that neighbor. Every degree-four peak has \(g=7\), and any such path must contain all its equal neighbors or it could be extended. Of two nonadjacent peaks of the same degree, at least one has a seven-vertex ending path avoiding the other, by inserting their edge.

By F and O the minimum degree and low structure are as stated, there are no whole cubic components of \(G\), and all cubics have a high neighbor. The induced cubic components are paths and cycles of order at most six. Paired lows force rows. A row end supplies six vertices to its high neighbor and an interior supplies five. The first neighbor is terminal (\(s=1\)). For the second, write the row as \(x,a,b,c,d,y\) with lows \(x,y\). Insert \(xc\) as in N. The step \(x,c\) has at most two predecessors (the mate of \(x\) or a segment of \(b,a\)) and at most two successors by the suffix bound at the high neighbor \(U\) of \(c\). The new step \(a,x\) without \(x,c\) stops at \(x\) with too few predecessors since \(c\) cannot precede \(b\). The remaining new step \(U,c\) must end the path and hence gives an original seven-vertex path to \(U\). Thus \(U\) is a peak, and reflection handles \(b\).

We recall the payment conventions to specify where surpluses can be added. O gives initial weight \(12(359d-1025)\) at degree \(d\), totaling \(12D\le1620\). Each high vertex sends 1233 to each neighbor below degree four and retains
\[
 B=3075(d-4)+1233r.
\]
Low costs leave a cubic vertex with \(624+1233h-1842i-3684p\), where \(h,i,p\) count high, isolated low and paired low neighbors. Each row balances with an extra payment of 401 per interior and refund of 431 per end, at the high incidences. Each \(Z\) needs \(913.5\) per low incidence. Each \(Y\) has 15 available against the charge at its high incidence. Each other nonrow cubic component reserves \(913.5\) per low incidence toward the opposite neighbor's outstanding cost and refunds 1293 at each high incidence supplying six vertices. These exceptional components incur no other charge at their high incidences. Unused reserves can be counted as surplus.

The net charges at lower positions of a high vertex \(u\), excluding those refunds, satisfy O's bounds
\[
\begin{array}{c|ccc}
 &s\le2&s=3&s\ge4\\ \hline
 \text{peak}&431&1129&1827\\
 \text{nonpeak}&431&1827&3223
\end{array}
\]
A direct low can incur an additional charge only for \(s\ge4\), of at most 1307. For \(s\ge3\) a charged input has order at most three, and one supplying at least three vertices at a peak costs at most 683. At \(g\le5\) only direct low charges are possible. A \(Z\) position costs at most \(1611.5\) per low incidence. By O and F all further shortfalls are covered by the assigned transfers. Thus lower bounds on residuals at different vertices or disjoint groups add, after accounting for all payments between them. We use actual positive shortfalls for end peaks and discard unused surplus there. A saving inside a shortfall bound is counted only to the extent it reduces the positive shortfall.

## Degrees at least five

At \(k\ge6\), without direct charges a vertex retains at least \(3075(k-4)-615k\ge2460\). With a direct charge there is a successor of degree at least \(k\), requiring no payment. O's bound leaves at least
\[
 3075(k-4)+1233r-1848(r-1)-1307(k-r)
 =1768k-10452+692r\ge848 .
\]
The distinct successor also retains at least 848. Since \(2\cdot848>1620\), both the \(k=6,r=1\) and \(k=6,r=2\) cases are covered. Hence the maximum degree is five.

There are now no special transfers in O, since those require a nonpeak five. A five with just one equal neighbor \(c\) cannot have any direct charge. For such a charged low \(x\) the opposite neighbor belongs to \(Z\) or \(Y\). Insert \(xc\). The raised peak \(c\) can only be last. Before the raised \(x\) there are at most three vertices, and after it either the new edge ends the path or the old continuation through the five has at most two vertices. The raise at \(c\) enables no other step. This contradicts saturation. Such a five therefore retains at least \(3075+1233-4\cdot615=1848\). In particular there are no shortfall payments between fives. With \(j\ge2\) equal neighbors, O (4) leaves
\[
 692r+1848j-3460\ge1620.
\]
Equality cannot allow an edge between fives, since **both** endpoints of any such edge retain at least 1620. Thus all fives are terminal, each transfers 1848 to every adjacent four and retains \(615(5-r)\) before any six-input refunds. Such a refund would require a cubic neighbor and leave at least \(615+1293=1908\), impossible.

## Degree-four peaks with at least three high neighbors

Short, end and matched peaks below all have degree four. Recall O's rule for a degree-four peak \(u\) with \(r=2\) costing more than 2466, called short. It needs at most 1188, has \(s\ge4\), and has two positively charged lower positions. If it has a nonpeak high neighbor, one such neighbor pays the shortfall. Otherwise the two high neighbors \(a,b\) are adjacent peaks, both with \(r\ge3\), and each is charged 594. Indeed if they were nonadjacent a seven-path to one avoiding the other would need \(u\) penultimately with at most three earlier vertices. If \(a\) also had \(r=2\), a seven-path to \(b\) would have to include both \(a,u\), attached to the rest at high degree only through \(b\). Hence \(b\) would have no other high neighbor, forcing \(s(u)\le3\).

A degree-four peak with \(r\ge3\) has at least \(1233r-1827(4-r)\) before such payments. At most \(r-1\) charges of 594 are possible since each requires another adjacent recipient that is not short. For \(r=4\) this leaves at least 3150. For \(r=3\) the possible lower bounds are 1872, 1278 and 684 for zero, one and two charges. The only way to fit any such peak is to have exactly two recipients, both with \(r=3\) and two charges each, since charges come in pairs, \(1278+684>1620\), and \(3\cdot684>1620\).

These two recipients are adjacent and must share both short peaks. The four vertices induce a diamond with no further high neighbor. Every vertex starts a four-vertex high path, so every lower input there has order at most three. A seven-path to one short peak avoiding the other can use at most three high vertices and at most three earlier vertices. This violates avoidance for the two nonadjacent short peaks. No degree-four peak with \(r\ge3\) remains.

## Cubic paths, including the five-vertex refund case

Off the rows a low entrance has order one. An internal cubic on a path, or a cubic on a cycle, has balance 1857. An end has balance 15 with a low and 3090 without one. After the reserves and possible refunds, the following are lower bounds outside \(Y,Z\).
\[
\begin{array}{l|r}
 \text{component}&\text{residual}\\ \hline
 \text{singleton without a low}&4323\\
 \text{singleton with one low}&1248-913.5=334.5\\
 \text{two vertices outside }Y&3090+15-913.5=2191.5\\
 \text{three vertices with a low at each end}&1857+30-1827=60\\
 \text{three vertices with a free end}&1857+3090+15-913.5=4048.5\\
 \text{four vertices outside a row}&2\cdot1857+30-1827=1917\\
 \text{five vertices}&3\cdot1857+30-1827-2\cdot1293=1188\\
 \text{six vertices}&4\cdot1857+6180-4\cdot1293=8436\\
 \text{cycle}&3(1857-1293)=1692
\end{array}
\]
An end without a low is free. A six-cubic path cannot have a low entrance and only its ends can supply six. On a five-cubic path only ends can supply six, and replacing a low end by a free end increases the bound by at least \(3075+913.5-1293\), allowing even an extra refund. Hence only the case of two low ends needs further attention.

We first record a cost bound for a four \(u\) with \(s(u)\le2\). Suppose \(k\) of its lower positions carry neither payment nor refund.
* At a terminal four the residual is at least \(431k\). If a six-input outside a row occurs, its 1293 refund covers the other three slots at 431 each. Otherwise two row ends are required by O's row-end insertion, and two refunds of 431 cover the other two slots.
* Whenever a degree-four peak with \(r=1\) has a peak as its high neighbor, the latter also has \(r=1\). Indeed a seven-path to the latter must include the former, necessarily penultimately with just lower vertices before it, so no further equal neighbor of the latter is possible. Call this a matched pair. A nonterminal peak with \(s\le2\) belongs to such a pair, since any high neighbor has no further high step avoiding \(u\). For \(k\ge1\), the residual is at least \(1233-431(3-k)=431k-60\ge371k\). For \(k=0\) use the ordinary nonnegative bound.
* At a nonpeak four write \(b,\ell,t\) for the numbers of five-neighbors, adjacent **end peaks** (peaks with \(r=1\) adjacent to this nonpeak), and other equal neighbors. Here \(b\ge1,\ t=0\), since an equal neighbor other than an end peak permits a further high step. An end peak has \(s\le3\) and costs at most \(3\cdot1129-1233=2154\) beyond its own budget. No further shortfall can be assigned here since receiving one from a nonpeak requires a continuation of order three through that nonpeak and a five. O (5) leaves at least
\[
  3081b+1233\ell-2154\ell-431(4-b-\ell-k)
  =3512b-490\ell-1724+431k\ge318+431k .
\]

On a five-cubic path with two low ends, the **second and fourth** cubics each supply five vertices from the farther low end. Each has a unique high neighbor of degree four by (1), with \(s\le2\). Both positions carry neither payment nor refund. The preceding bound applies even if the high neighbors coincide, or if a high neighbor also receives a refund at another position. Thus the total residual is at least \(1188+2\cdot371=1930>1620\). This excludes the path and all nonrow six-input refunds.

Only the two exceptional types in the lemma remain besides rows and \(Y,Z\). Each end of a three-cubic path supplies four vertices from the opposite low, and the middle supplies three. These orders, and order two at a singleton with one isolated low, are exact by the induced cubic components and the isolated entrances.

## A singleton adjacent to a five

First, a five cannot be adjacent to a low. Such a low \(x\) would be isolated and ready. Its other neighbor has to be cubic, as otherwise raising \(x\) would enable no step. This cubic is outside the rows and supplies at most four vertices. A new path must enter the raised \(x\) from that cubic. It can have only the terminal five after \(x\), giving at most six vertices in all, and at most five if it ends at \(x\).

By (1), a cubic touching a five must have at least two high neighbors. By the cubic list it is therefore an exceptional singleton \(q\) with one isolated low \(x\). This \(q\) is ready since it misses a high peak among the at least three available. Both high neighbors cannot be fives, for then raising \(q\) would enable no step and it could not end a seven-path. Write its neighbors as \(x,U,B\) with degrees \(2,4,5\). Raising \(q\) enables only \(U,q\), followed at most by \(B\). Hence \(g(U)\ge6\). Its position at \(U\) is uncharged and supplies just two vertices.

The singleton and \(B\) already retain at least
\[
                         334.5+615=949.5 .
\]
Consequently **all other residuals together are at most \(670.5\)**. We now give the local estimates needed to use this smaller allowance. They use no classification of the nonpeaks.

### Local estimates for a nonpeak four

Use \(b,\ell,t\) as above. The budget is \(3081b+1233(\ell+t)\). A neighboring end peak costs at most \(4248=3\cdot1827-1233\), or at most \(3104\) if it has an input of order at least three and \(s\ge3\). Its own \(s\) is at least three since its neighbor is a nonpeak. Other equal neighbors can require at most 1188 each as short peaks. Recall the shortfall rule of O following (6)–(8). A nonpeak can pass a shortfall only when \(g=6,\ s\ge3,\ b=t=1\), to its sole equal neighbor other than end peaks. The request is at most 2132. A recipient with \(g=6\) has \(t=1,\ s=3\) and pays at most 572 in total under this rule. We include the local justification below.

* For \(g\le5\) there is no adjacent end peak, since its seven-path would use this vertex penultimately. If one of the \(t\) neighbors costs at most \(X\), bound each other one by 2132 and each lower charge by 1307. The residual is at least
\[
 3081b+1233t-X-2132(t-1)-1307(4-b-t)
 =4388b+408t-3096-X\ge1700-X.                                  \tag{A}
\]
* For \(g=6,\ s\ge3\) we have \(t\ge1\), as fives and end peaks offer no further step. Before any request from another nonpeak the lower bound is
\[
 3081b+1233(\ell+t)-3223(4-b-\ell-t)-4248\ell-1188t
 =6304b+208\ell+3268t-12892 .                                  \tag{B}
\]
For \((b,t)\ne(1,1)\) this is at least \(-52\), and at least 2984 unless \((b,t)=(1,2)\). Thus for \((b,t)\ne(1,1)\) a saving of 1188 in (B) suffices to exceed 670.5, since \(t=2\) precludes a further request and otherwise at most 572 has to be paid.
* When \(g(w)=6,\ s(w)\ge3,\ b=t=1\), let \(p\) be the unique other equal neighbor apart from end peaks. Every six-path to \(w\) uses \(p\) penultimately. Otherwise its earlier vertices are lower, possibly followed by an end peak, and a continuation through \(p\) and one further vertex gives eight. If \(p\) were a peak its seven-path would have to use \(w\) penultimately, contradicting this fact. Thus \(p\) is a nonpeak and \(5\le g(p)\le6\). Since \(p\) is not a short peak, remove the allowance of 1188 for it in (B). This improves \(-3320+208\ell\) to \(-2132+208\ell\), before any request from \(p\). If \(g(p)=5\), it cannot send a request. A further saving of at least \(1611.5\) on lower charges or end peaks then limits the request to \(p\) to \(520.5\). By (A) at \(p\), the residual there alone is at least \(1179.5\).
* If \(g(p)=6\), every six-path to \(p\) includes \(w\), since otherwise \(w\) and its five can be appended. It uses \(w\) penultimately, so \(w\) has a five-path avoiding \(p\). This needs either a direct lower input of order four or an end peak with a lower input of order at least three. In both cases \(s(w)=3\), since a longest continuation starts through \(p\). The end peak, if used, has \(s=4\). The same five-path requirement proves the bound on a request from \(w\) to \(p\). With a direct four-input the uncharged slot leaves costs at most 1827 or 4248 for \(\ell=0,1\), below the respective budgets 4314 and 5547. With an end peak supplying three, \(\ell=1\) costs at most \(3104+1827<5547\), and \(\ell=2\) costs at most \(3104+4248=6780+572\). Moreover \(p\) can have no other equal neighbor apart from end peaks, as a further equal neighbor with another high step would give \(s(w)\ge4\). That step cannot return to \(w\), whose remaining equal neighbors are end peaks. Thus \(t(p)=1,\ s(p)=3\) and \(p\) can receive only one such request. This recovers the recipient restriction used in (B) and its 572 bound.

In particular, whenever (B) applies and saves at least \(1611.5\) from a **lower charge or an end-peak payment**, the only case still needing examination within 670.5 is \(b=t=1,\ g(p)=6,\ s(w)=3\). The saving has to be a reduction from the displayed cost caps, with each actual end-peak demand truncated at zero.

### Locating the other high neighbor of the singleton

We show \(s(U)\le2\). Suppose first that \(U\) is a peak with \(r=2\). Its uncharged position leaves at least \(2466-1827=639\), so it is not short. If a neighbor \(w\) at high degree is a nonpeak, we have \(s(w)\ge3\) via \(U\) and its other high neighbor. At \(g(w)\le5\), (A) with \(X=0\) is impossible. At \(g(w)=6\), \(b=t=1\) would force \(U\) to be a nonpeak. Otherwise the zero payment to \(U\) saves 1188 in (B), again impossible. Thus the two high neighbors of \(U\) are peaks. They cannot be nonadjacent, since a seven-path to one avoiding the other would have to use \(U\) penultimately with a lower input of order five, yet \(s(U)\ge3\). They form a triangle with \(U\), and each has \(r=2\) by the exclusion of larger peak degrees in the high subgraph. Hence \(s(U)=3\), yielding a residual of at least \(2466-1129=1337\), a contradiction.

Suppose next that \(U\) is a nonpeak with \(s(U)\ge3\), or that \(U\) is an end peak. In the first case put \(w=U\), and in the second let \(w\) be its nonpeak neighbor. Then \(g(w)=6\), in the second case by the seven-path to \(U\). If \(s(w)\le2\) in the second case, the end peak with the zero position needs at most \(2\cdot1129-1233=1025\) in place of 2154, giving at least \(318+1129>670.5\) at \(w\).

For \(s(w)\ge3\) the saving in (B) is 3223 for the direct zero slot, or at least 1827 because the end peak needs at most \(2\cdot1827-1233=2421\). By the local estimates we need only \(b=t=1,\ g(p)=6,\ s(w)=3\). The residuals below include an allowance of 572 for a request from \(p\).
* With the direct zero slot, \(\ell=0,1\) give at least \(4314-1827-572=1915\) and \(5547-4248-572=727\), respectively.
* With \(U\) an end peak and \(\ell=1\), the bound is \(5547-2421-1827-572=727\).
* With \(U\) an end peak and \(\ell=2\), the five-path through \(w\) avoiding \(p\) requires an end peak with an input of order at least three. The singleton \(q\) supplies only two, so both savings apply even if this end peak is \(U\). In that case its demand is at most \(683+1827-1233=1277\). The two demands together are at most \(3104+4248-1827=5525\) in either case. Hence at least \(6780-5525-572=683>670.5\) remains.

The remaining peak cases are a terminal four and a matched pair. Both have \(s\le2\). A nonpeak with \(s\le2\) and a zero slot would retain at least \(318+431=749>670.5\). Thus \(U\) is a peak with \(s(U)\le2\) and retains at least 371 from the zero slot.

### The low at the singleton

If the other neighbor of \(x\) is outside \(Z\), the reserve of \(913.5\) at \(q\) needs to pay at most 609. Indeed only a direct high neighbor would require that much, while a cubic outside \(Z\) covers its own side. This leaves at least
\[
                   949.5+371+(913.5-609)=1625>1620 .
\]
Hence \(x\) lies between \(q\) and \(z\in Z\). Write \(W\) for the unique high neighbor of \(z\). By (1), \(d(W)=4\) and \(g(W)\ge6\).

Raise \(x\) to three. A path ending there has at most three vertices. An eight-path must enter from a cubic neighbor and leave via the other. The direction \(z,x,q\) is too short since \(s(U)\le2\) and \(B\) is terminal. In the other direction \(q\) has no predecessor avoiding \(x\), so \(q,x,z\) needs at least five vertices starting at \(W\). Hence \(s(W)\ge5\). If \(W\) were a peak, insertion of \(xW\) would destroy this continuation. The raised \(W\) could occur only last, the new edge could give at most four vertices, and no other new step besides a step into \(x\) would be enabled. Thus \(W\) is a nonpeak with \(g(W)=6\).

The \(913.5\) needed for the incidence of \(z\) with \(x\) is fully covered at \(q\), so the whole position of \(z\) at \(W\) costs at most \(1611.5\) from its other low. This saves \(3223-1611.5=1611.5\) in (B). The sole surviving local case would require \(s(W)=3\), contrary to \(s(W)\ge5\). This rules out a singleton adjacent to a five and finishes the lemma.

## Scope

The nonpeak input here is exactly the original valid payment scheme and nonnegativity in O and F, together with the local consequences of (5)–(8) proved above. No later small-excess classification of nonpeaks, maximum suffix hypothesis, pairing theorem or connector count is needed. The proof leaves open whether the two exceptional cubic types with all high neighbors of degree four can occur, and how the degree-four peaks with \(r=2\) and nonpeaks can be arranged at this budget. In particular it does not give a numerical representation for \(n,e\).

The accompanying [arithmetic check](lower135.py) uses exact rational values for the fractional charges and checks the local budget comparisons and the four possible starts in the diamond. It does not test realizability of the remaining types.
