# Degree-four nonpeaks through excess 135

Let \(G\) be saturated for nondecreasing degree paths of order eight. Paths are simple and order counts vertices. Thus \(G\) has no such path, and adding any missing edge, with degrees recomputed, creates one. Put \(D=718e-1025n\).

The [lower reduction](LOWER.md) supplies the assumptions below for graphs of order at least 364 in the given range.

**Conditional conclusion.** Suppose \(0\le 12D\le1620\) and the hypotheses below hold. In the subgraph induced by the degree-four nonpeaks every component is an edge or a three-arm star. Every vertex in this subgraph has exactly one neighbor of degree five. Every degree-four peak adjacent to one of these nonpeaks is an end peak. The two vertices of an edge component have \((g,s)=(6,3)\). A star has center \((5,3)\) and three deficient arms \((6,4)\). There is at most one star. Its number \(L\) of attached end peaks is 3, 4 or 5 and its cost in the surplus is at least \(384+208L\).

## Inputs and conventions

The problem is Žarko Ranđelović’s Problem 15 as cited in the [order-eight proof][base]. The low-degree facts used in the [finite extension][finite] are credited there to Akbar Davoodi, Lemmas 2.1–2.2. We use the local accounting of [base], especially (1) and (5)–(9), with the [finite readiness qualifications][finite] under “At least three high peaks”. The starting reductions and terminology are from [near equality][near] through “Pairs and their lower positions”. The argument here extends the local exclusions to the larger budget. The [star families][stars] give examples at the lower star threshold and immediately beyond this range.

* Assume at least three high peaks, maximum degree five, all fives terminal, and no degree-four peak with three or more high neighbors. High means degree at least four. A peak has no strictly higher neighbor. A vertex is ready if raising its degree label alone by one enables a seven-path ending there or an eight-path anywhere. By [finite] every degree-four peak is ready, and every cubic with a unique higher neighbor is ready. No readiness of the whole graph is assumed.
* Assume the lower components left in [near], with the row incidence conclusion there. In particular there are no leaves, the degree-two vertices (lows) induce pairs and isolated vertices, and paired lows are on rows. The cubic components are rows, singletons with two low neighbors (\(Z\)) or one low neighbor, two-vertex paths with one low at each end (\(Y\)), and three-vertex paths with one low at each end. Row incidences go only to degree-four peaks. At degree four, an off-row lower input has order at most four, with equality only at an end of a three-cubic path. We use the lower charges of [base]. No exclusion of singletons at fives is needed for the component conclusion.

Write \(g(w),s(w)\) for the maximum orders ending and starting at \(w\) respectively, and call a path ending at a strictly lower neighbor a lower input. Its order is at most \(7-s(w)\). Every degree-four peak has a seven-path ending there. Such a path contains every equal neighbor, since an omitted one could be appended. For two nonadjacent degree-four peaks some seven-path to one avoids the other, by inserting their edge. A nonpeak of degree four has \(g\le6\) by appending a five. Any cubic with a unique higher neighbor forces that neighbor to have degree four and \(g\ge6\) by (1).

At a degree-four nonpeak \(w\) let \(b,\ell,t\) count, respectively, neighboring fives, end peaks (degree-four peaks whose sole high neighbor is \(w\)), and all remaining degree-four neighbors. Put \(r=b+\ell+t\). We have \(b\ge1\). Its budget after transfers is \(3081b+1233(\ell+t)\). It pays for its lower positions, for any positive deficits of its end peaks, and possibly for short peaks (peaks with two high neighbors and cost exceeding 2466) at most 1188 each. There is a further charge only from **deficient** neighbors, defined below. By the discharging proof all balances after assignments are nonnegative. Hence lower bounds on distinct remaining balances add and their sum cannot exceed \(12D\).

Here are the bounds we use from [base].

* Each lower position costs at most 431 for \(s\le2\), at most 1129 at a peak and 1827 at a nonpeak for \(s=3\), and at most 1827 at a peak and 3223 at a nonpeak for \(s\ge4\). For \(s\ge3\) a positive charge requires input order at most three. An input of order at least three then costs at most 683 at a peak and 1381 at a nonpeak, since only \(Y\) can be charged there. At \(g\le5\) and \(s\ge3\) only direct low charges are possible, at most 1307, and none if \(s=3\).
* An end peak can require at most \(3\cdot1827-1233=4248\), or \(3\cdot1129-1233=2154\) if \(s\le3\). A nonpeak with \(g=6,\ s\ge3,\ b=t=1\) is deficient if its lower costs plus end-peak deficits exceed its budget. Its deficit is at most \(2132-208\ell\). The next two facts explain the assignment of this deficit.

**Forced prefixes, from (7).** Let \(a\) be a degree-four nonpeak with \(g=6,\ s\ge3,\ b=t=1\), whether deficient or not. Every six-path to \(a\) must use its one equal neighbor \(p\) other than end peaks penultimately. Otherwise its high vertices consist only of \(a\) and possibly one of its end peaks. It could be extended by \(p\) and a further high neighbor of \(p\), since this last neighbor cannot be an end peak of \(a\). If \(p\) were a peak, a seven-path to it would have to use \(a\) penultimately, contradicting this forced prefix. Thus \(p\) is a nonpeak with \(g\ge5\), and pays any deficit of \(a\). Such a recipient has \(s\ge3\) via \(a\) and a five.

**Recipients with \(g=6\), from (8).** If \(a\) is deficient and \(g(p)=6\), every six-path to \(p\) uses \(a\) penultimately. Otherwise it omits \(a\), so one can append \(a\) and its five. No direct lower position of \(a\) can be uncharged, since one such position leaves at most 3223 or 4248 to pay for \(\ell=0,1\), below budget. Thus the five-path through \(a\) avoiding \(p\) uses an end peak with an input of order three. That peak has \(s=1+s(a)\le4\), so \(s(a)=3\). Its deficit cap drops to \(2\cdot1827+683-1233=3104\). With \(\ell=1\) the cost \(3104+1827\) is below 5547, so \(\ell=2\) and the deficit is at most \(3104+4248-6780=572\). Any equal neighbor of \(p\) other than \(a\) and end peaks would allow a four-path starting at \(a\) via \(p\), since it offers another high step that cannot return to \(a\). Hence \(t(p)=1,\ s(p)=3\), and \(p\) pays at most 572 in all.

## Short suffixes

If \(s(w)\le2\) then \(t=0\), since any other equal neighbor offers a further step. Without an end peak the residual is at least \(3081-3\cdot431=1788\). Otherwise a seven-path to any end peak uses \(w\) penultimately. Five vertices precede \(w\). A direct lower input of order five is impossible, so a different end peak has an input of order four. Applying this to that peak as target proves there are **at least two distinct** such peaks. Each has \(s=3\) via \(w\) and a five, and saves at least 1129 against its deficit cap of 2154 by the uncharged position. The bound following (5) now gives at least
\[
3512b-490\ell-1724+2\cdot1129\ \ge\ 2576.
\]
No such \(w\) survives.

## Prefixes of order at most five

Now \(s(w)\ge3\), so \(t\ge1\) since fives are terminal. If \(g(w)\le5\) there is no end peak at \(w\). Write \(m\le t\) for the number of deficient neighbors charging \(w\). Subtracting (9) from (5) gives
\[
4388b+1352t-944m-5228.
\]
For \(b\ge2\) this is at least 3548. For \(b=1,\ m\le t-2\) it is at least 1864. For \(b=1,\ m=t-1\) the single remaining equal neighbor cannot be a peak. A seven-path ending at that peak must contain \(w\), and cannot leave \(w\) through a deficient neighbor and later reach the peak. Such a neighbor leads only to end peaks or a terminal five. Thus \(w\) would be penultimate, impossible. Saving the 1188 reserved for that position gives at least \(1292+408t\ge1700\).

We are left with \(b=1,\ m=t\). By (7), \(g(w)=5\). All \(t\) equal neighbors are deficient, each with only end peaks and a terminal five besides \(w\). Therefore \(s(w)=3\) and its lower positions cost zero. Its residual is at least
\[
3081-899t+208L,\qquad L=\sum_{i=1}^t\ell_i,
\]
where \(\ell_i\) counts the end peaks at neighbor \(w_i\). This excludes \(t=1\). For \(t=2,3\), any direct lower input of order at least three at an arm \(w_i\) would save at least \(3223-1381=1842\) in its deficit bound, already too much even from the base 384. Here the arm is deficient, so its actual deficit is positive.

For each \(i\) there must be a five-path to \(w\) avoiding \(w_i\), by (7) at \(w_i\). No direct lower input of order four at \(w\) is possible. Indeed the cubic supplying it would have just one higher neighbor, forcing \(g(w)\ge6\) by (1). Thus the path needs four vertices through a different arm \(w_j\), necessarily via an end peak of that arm with a lower input of order two. At least two arms can do this. When \(t=2\) this already costs \(1283+416=1699\). When \(t=3\) and \(L=2\), every seven-path to either of the two end peaks must pass through the other. In fact it ends in \(w,w_i,H_i\) by (7), and the four preceding vertices need the other peak. This violates nonadjacent peak avoidance. Thus \(t=3,\ 3\le L\le5\), since \(384+6\cdot208=1632\). Each arm has \(s=4\) via the center, another arm and its five, and each end peak has \(s=5\). The minimum residual is \(1008\), so two stars are impossible.

## Six-vertex prefixes

For \(g(w)=6\), we still have \(s\ge3,\ t\ge1\). By (5) and (6) the residual before paying any deficient neighbor is at least
\[
6304b+208\ell+3268t-12892.
\]
For \(b\ge2\) this is at least 2984 and for \(t\ge3\) at least 3216, sufficient even after subtracting 572.

Suppose \(b=1,\ t=2\), with neighbors \(u,v\) counted by \(t\). Here there is no deficient-neighbor payment by (8). The bound is \(-52+208\ell\), where \(\ell=0,1\). Each nonpeak among \(u,v\) saves 1188 since it cannot be a short peak. Two nonpeaks thus cost at least 2324.

**One nonpeak.** Say \(u\) is a peak and \(v\) a nonpeak. The peak \(u\) has exactly two high neighbors \(w,x\). We have \(g(v)=6\), since the only nonpeaks with smaller \(g\) are star centers and \(w\) is not deficient. Also \(b(v)=1,\ t(v)\le2\). If \(t(v)=2\), both \(w\) and \(v\) have an adjacent nonpeak and pay no deficient neighbor. Together their residuals are at least \(2(1188-52)=2272\).

If \(t(v)=1\), every six-path to \(w\) contains \(v\), since otherwise one can append \(v\) and a five. The vertex \(v\) must be penultimate, since its only other high neighbors are end peaks and a five. The path before \(v\) therefore uses only lower vertices and possibly one end peak of \(v\). Neither \(u\) nor \(x\) occurs there. Indeed \(x\) is a degree-four neighbor of \(u\), cannot equal \(v\) by \(t(v)=1\), and cannot be an end peak of \(v\). Appending \(u,x\) to the six-path gives a contradiction.

**Two peaks.** If \(u,v\) are nonadjacent, choose a seven-path to one, say \(u\), avoiding \(v\). It must contain \(w\) and the other high neighbor \(x\) of \(u\). With \(v\) avoided, \(w\) can only be penultimate, and the only possible high vertex before \(w\) is an end peak of \(w\). This cannot be \(x\). Thus \(u,v\) are adjacent and have no other high neighbors outside the triangle \(u,v,w\). In particular \(s(u),s(v)\ge4\), by going through the other peak, \(w\) and its five.

If \(\ell=0\), a seven-path to \(u\) must use a lower input of order at least four into the triangle. Only \(w\) can receive it since both peaks have \(s\ge4\). Its position is uncharged and saves 3223, giving at least 3171. If \(\ell=1\), let \(H\) denote the end peak of \(w\). A seven-path to \(u\) avoiding \(H\) is impossible since \(w\) now has no lower neighbor and any lower input at either triangle peak has order at most three. A path ending at \(H\) avoiding \(u\) can use at most \(v,w,H\) at the high level, again with at most three lower vertices. This violates avoidance for \(u,H\).

This excludes \(t=2\) in all cases. Hence \(b=t=1\) for every nonpeak with \(g=6\). By (7) its unique equal neighbor other than end peaks is a nonpeak. If that neighbor has smaller \(g\) we have already identified the star. Otherwise the two are paired, with \(s=3\) at both, and their only remaining equal neighbors are end peaks. This proves the component assertion.

## Remaining local costs

The following lists give necessary conditions. Realizability of the remaining choices does not follow from the local inequalities. In the calculations one can sum a component with all its end peaks before assigning deficits. All deficit transfers are then internal. Each end peak has budget 1233, so allowing costs with sum \(T+1233\) at its three positions amounts to subtracting \(T\) from the component budget. Every saving below a position allowance adds to the aggregate residual, including any surplus retained at the peak itself.

### Pairs

Every six-path to either side uses the other side penultimately. Each side thus needs a five-path avoiding its mate. This requires either a direct lower input of order four, which is uncharged, or an end peak with lower input of order three, called supplying. An end peak has \(s=4\) here. Allow 1827 per position there except for one chosen input at each supplying peak, allowed 683. Thus \(T=4248\) or \(3104\) respectively. For a direct-four side the table simply allows 1827 everywhere on its end peaks. On the paired nonpeak itself allow 1827 per remaining lower position.

| End peaks on one side | Source of the five-path | Minimum residual on that side |
|---:|---|---:|
| 0 | direct four | \(4314-1827=2487\) |
| 1 | direct four | \(5547-4248=1299\) |
| 1 | one supplying, no direct four | \(5547-3104-1827=616\) |
| 2 | one supplying | \(6780-4248-3104=-572\) |
| 2 | two supplying | \(6780-2\cdot3104=572\) |

Zero end peaks cost at least \(2487-572=1915\) in the pair. Without direct four, both sides cannot have unique suppliers. Seven-paths to the two suppliers would each require the other by the forced six-paths, violating avoidance. The remaining possibilities up to exchanging sides are as follows.

| First side | Second side | Minimum pair residual |
|---|---|---:|
| two peaks, one supplying | two peaks, two supplying | 0 |
| two peaks, two supplying | two peaks, two supplying | 1144 |
| one peak, supplying, no direct four | two peaks, two supplying | 1188 |
| one peak, direct four | two peaks, one supplying | 727 before the other cubic costs |

For the 1188 case the remaining lower neighbor at the first nonpeak must be in \(Z\). Any other position costs at most 1381 there, raising the residual to at least \(1188+446=1634\).

**The 727 case is excluded.** The pair bound alone allows two such pairs since \(2\cdot727=1454\). We count distinct cubic paths so that the two pairs may share a path.

Each direct four comes from the end of a three-cubic path. That path contributes at least \(1857+2\cdot15-1827=60\) on its own by (3), and all three of its high incidences are uncharged. Each is at degree four by (1). No star, 1144 pair or 1188 pair can coexist with a 727 pair. The pairs of minimum residual zero have no lower positions at the nonpeaks. So aside from the single direct-four position per 727 pair, any incidence at a nonpeak is impossible. Each such incidence at an end peak saves at least 683 in the aggregate just described.

For completeness the other possible recipients have the following bounds. Degree-four peaks with two high neighbors can now only lie on cycles of such peaks. They have no access to nonpeaks by the component assertion, and a peak with a sole high neighbor which is a peak must be matched to another of the same kind by the seven-path test. On a cycle of length at least four, apply avoidance to the two neighbors of a vertex \(a\). A seven-path to one avoiding the other must have \(a\) penultimate, and so cannot contain the target's second high neighbor, since no high vertex can precede \(a\) on that path. On a triangle all three vertices have \(s=3\). At least one lower input has order four to enable a seven-path, and is uncharged. The triangle costs at least \(3(2466-2\cdot1129)+1129=1753\). Thus there are no such cycles.

This leaves peaks with no high neighbor (\(A\)) and matched peaks (\(J\)). Each \(A\) needs two row ends by the row-end insertion of [base], since only those inputs supply six vertices. Their refunds cover 431 at each other slot. Each \(J\) needs a five-input for its mate's seven-path, necessarily a row interior since \(s(J)=2\). Applying the avoidance part of (1) to this interior and the mate forces a second such input. Its remaining budget is \(1233-2\cdot401=431\). Thus every three-cubic incidence at \(A,J\) saves at least 431.

If \(q\ge1\) is the number of 727 pairs and \(c\) the number of three-cubic paths supplying their direct fours, the aggregate cost is at least
\[
727q+60c+431(3c-q)=296q+1353c\ \ge\ 1649.
\]
This rules out all such pairs, including sharing a three-cubic path and repeated high endpoints. The 60 from the cubic balance matters for the single-pair bound.

### Stars

The star costs and the remaining allowance in the entire graph are as follows.

| \(L\) | Arm counts left by the bounds \((\ell_1,\ell_2,\ell_3)\) up to order | Minimum residual | Remaining allowance |
|---:|---|---:|---:|
| 3 | \((1,1,1),(0,1,2)\) | 1008 | 612 |
| 4 | \((1,1,2),(0,2,2)\) | 1216 | 404 |
| 5 | \((1,2,2)\) | 1424 | 196 |

Every lower position directly at an arm must cost the full 3223. Indeed the only way to get this is a \(Z\)-neighbor with both low incidences charged 1611.5. If either is smaller it is at most 913.5 by the allocation of [base], losing at least 698. Non-\(Z\) positions cost at most 1381. At an attached end peak every position is allowed 1827. An input from \(Y\) or an uncharged input is impossible. A direct low can cost at most 1307, losing at least 520, hence at most one such position is possible and only for \(L=3\). The remaining positions there belong to \(Z\). In particular each of these peaks has a lower input of order two.

The minimum \(1008=12\cdot84\) is attained by the first family of [stars] with a single star and no added rows. The excluded \(L=6\) bound \(1632=12\cdot136\) is attained by the second family there with no added rows. Inside the range considered, at most one star or one pair of positive minimum residual can occur, and those two kinds cannot coexist. No count of the lower connections or inference on residue classes is used here.

The accompanying [arithmetic check](nonpeak135.py) runs with `python3 -B -O nonpeak135.py`. It verifies the local budget comparisons and tables. The path arguments above are deductive.

[base]: ../PROOF.md
[finite]: PROOF.md
[near]: NEAR.md
[stars]: STARS.md
