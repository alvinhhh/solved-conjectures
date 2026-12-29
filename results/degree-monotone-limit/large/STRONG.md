# Degree-monotone path saturation bounds from conservation at degree four

For fixed \(k\ge9\) put \(q=k-1\). Graphs are finite, simple and undirected. An increasing path is simple with nondecreasing ambient degrees. Call a graph saturated if no such path has order \(k\) but inserting any nonedge creates one, using both new degrees. Call it ready if at each vertex raising its degree label alone by one, without inserting an edge, gives an increasing path of order \(q\) ending there or of order \(k\) anywhere.

**Claim.** Every ready saturated graph satisfies \(1000e\ge1437n\). For \(k\ge10\) we obtain \(16e\ge23n\). Consequently for the minimum size \(h(n,k)\) of a saturated graph of order \(n\),
\[
 \lim_{n\to\infty} h(n,k)/n \ge \begin{cases}1437/1000& k=9,\\ 23/16& k\ge10\end{cases}
\]
by the ready-component theorem [R]. This improves the \(10/7\) bound in [L] for [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). The tree construction [T] gives \(455/316\) at \(k=9\) and tends to \(60/41\) as \(k\) grows. Neither gap is closed here.

The main extra step is conservation at a vertex receiving charges from several branches. With three incoming branches, at least two must provide long prefixes, which forces a reduction in their costs. We also use a restriction on two neighboring peaks of small internal degree. We never require a component induced by a degree class to be a tree.

## Structural inputs

Use [L], sections “Path constraints” and “Cubic components and rows”. Here are the precise inputs, with \(g,s\) denoting maximum orders of increasing paths ending and starting at a vertex. A prefix through a strictly lower neighbor can precede any onward path by separation of degree ranges.

* A peak (no strictly higher neighbor) has \(g=q\), and every such prefix contains all its equal neighbors. For two nonadjacent peaks of equal degree, one has such a prefix avoiding the other. A vertex with a unique strictly higher neighbor has that neighbor one degree higher with \(g\ge q-1\).
* Minimum degree is two. The low vertices (degree two) induce isolated vertices and pairs. Apart from whole cubic components, which can be discarded at density \(3/2\), the cubic vertices induce paths and cycles with at least one high neighbor (degree at least four) at every vertex. Paired lows each meet a cubic path end. Such paths, called rows, have \(m=q-3\) vertices with one paired low at each end and a unique degree-four neighbor at every position. Other cubic paths have at most one isolated low at each end, except singletons which can have two. Cycles have none. Their orders and the nonrow path orders are at most \(q-1\), with no low entrance at equality.
* An isolated low has a cubic neighbor. Otherwise its raise allows no incoming step. Write \(Z\) for cubic singletons with two lows, \(Y\) for vertices in cubic paths of order two with a low at both ends. Each has a unique high neighbor \(U\) with degree four and \(g\ge q-1\). Write \(\bar y\) for the partner of \(y\in Y\).

We also use the row-end observation in [L], “Degree-four peaks”. A degree-four vertex with no high neighbors that receives a prefix of order \(q-1\) from a row end has a second cubic neighbor with \(g=q-1\). Indeed insert the edge from the low at the opposite end to the given end. As proved there the new path must use the raised end after its high neighbor, giving an old prefix of order \(q\) through that high neighbor avoiding the given end.

## Accounting below degree four

Use exact terminating decimals throughout. Assign \(40d-114.96\) to a vertex of degree \(d\). The sum equals \(0.08(1000e-1437n)\). The first four weights from degree two are
\[
 -34.96,\quad 5.04,\quad A=45.04,\quad 85.04 .
\]
A charge to a high vertex means it gives that amount to the indicated lower neighbor or through it. A negative charge is a refund.

Each \(Z\) bills its high neighbor \(B=15.12\) initially and puts \(10.08=(5.04+B)/2\) toward each incident low. Each \(Y\) bills \(12.44\) initially and puts \(17.48\) toward its low. For a low between \(Z\) and a high vertex, bill the latter \(24.88\), and for one between \(Y\) and a high vertex bill \(17.48\). Only these last two types of bills to the high neighbor of a low will be called direct charges. Two \(Y\)'s pay in full.

For lows between two \(Z\)'s or between \(Z,Y\), use the qualification rule of [L], “Costs at high vertices”. Divide the remainder equally among distinct qualifying vertices using one qualifying incidence for each share.
* For two \(Z\)'s the remainder is \(14.8\), and the two high neighbors qualify at \(s\ge q-3\).
* For \(z\in Z,y\in Y\) the remainder is \(7.4\). The thresholds for \(U(z),U(y),U(\bar y)\) are respectively \(q-4,q-3,q-4\).

Indeed when raising the low, a new path must enter it from a cubic neighbor, with at most two earlier vertices through a \(Z\), three through a \(Y\), and must continue to a high vertex. Counting the intervening cubics gives the thresholds and also \(s\ge q-2,q-3\) for the two direct cases respectively. A unique qualifying vertex cannot be a peak. Inserting the edge from the low to this peak could use the edge only last with too short a prefix. Without that edge the raised peak cannot start a long high segment. Starting elsewhere still works on undoing the peak raise, contrary to uniqueness.

For a remaining isolated low, let an ordinary cubic (outside \(Z,Y\)) pay the balance after any \(Z\) or \(Y\) contribution. Split equally if both neighbors are ordinary cubics. If one neighbor is high, charge it \(10\) and the ordinary cubic \(24.96\). Every ordinary cubic incidence at a low now costs at most \(25\).

The following assignments cover all other cubic costs.
* For a row charge \(14.8\) at each internal vertex and \(0.16\) at each end to their high neighbors. At \(m=5\) this gives \(25.2+44.4+0.32=69.92\), enough for two paired lows. Longer rows only help.
* For a cycle give a refund of \(0.32\) per vertex to its high neighbor. For a nonrow path of order \(q-1\) give this refund at every high incidence, affordable even with two such incidences per end.
* For remaining ordinary paths of orders one to three charge \(15\) at each high incidence. At orders one and two at most one low needs \(25\), covered by two charges and the cubic weights. At order three the three charges and weights cover \(50\). For orders \(4\le m\le q-2\) charge \(15\) on the high edge at each of two central internal vertices (for odd order take the middle and one neighbor). Give a refund of \(0.32\) per high incidence at an end with \(g=q-1\). The two chosen vertices have \(g\le m/2+2\) for even order and \(g\le(m+5)/2\) for odd order, allowing one low. Both are at most \(q-3\) for \(q\ge8,\ m\le q-2\). The weights and charges cover \(50\) since \(4(5.04)+30>50\), and any refunds require \(m\ge6\) with at most four refunds.

We record four consequences.

1. Apart from direct charges, positive charges at vertices of degree at least five or with \(g\le q-2\) cost at most \(15\), through lower neighbors with \(g\le4\). Indeed any higher-prefix cubic billed positively has a unique high neighbor and so forces degree four and \(g\ge q-1\) there. Direct charges cost at most \(25\) and require \(s\ge5\).
2. A cubic with \(g=q-1\) refunds \(0.32\) unless a row end. One with \(g=q-2\) costs at most \(14.8\). For rows only the ends have \(g=q-1\).
3. The following upper bounds apply per lower neighbor.
\[
\begin{array}{c|cc}
 &\text{peak}&\text{nonpeak}\\\hline
s\le3 &15.12&15.12\\
s=4 &22.52&29.92\\
s\ge5 &29.92&44.72
\end{array}
\]
Indeed at \(s=4\) only the mixed case can add to a cubic bill. At \(s\ge5\) a \(Z\) can add twice \(14.8\), halved for a peak. A \(Y\) incidence can receive shares through either partner's low, at most two shares of \(7.4\), halved for a peak.
4. At a peak a lower neighbor of \(g\ge3\) costs at most \(19.84=12.44+7.4\). At a nonpeak a lower neighbor of \(g\ge4\) costs at most \(15\). These follow since \(Z\) has \(g=2\), \(Y\) has \(g=3\) and low vertices have \(g\le2\).

## Funding from degrees at least five

Send \(H=17.008=85.04/5\) from every vertex of degree at least five to each degree-four neighbor. Increase this to \(30\) if that neighbor has just one high neighbor and total lower costs exceeding \(W=A+H=62.048\). Call such a recipient special. Its three lower costs sum to at most \(75\) by consequence 1 if \(g\le q-2\). In fact it must have a direct charge, since without one either \(s\le2\) or \(g\le q-2\) (a strictly higher successor has \(s\le1\) if the recipient has \(g=q-1\)). Thus \(s\ge5,\ g\le q-2\), and the increased transfer suffices.

The unique high neighbor of a special vertex has degree five and \(g\ge q-1\). It cannot be a peak. Insert the edge from one directly charged low to it. The raised peak can occur only last. A path newly entering the raised low has at most four vertices through it and can add at most the special vertex and the peak. Using the new edge directly also falls short. Thus the degree-five neighbor has a strictly higher neighbor and, since it has \(s\ge4\) and all strictly higher neighbors are terminal, also an equal neighbor.

At degree five let \(j\) count neighbors of degree at least five.
* If \(j=0\), there are no direct charges or special transfers, and \(5H=85.04\) suffices.
* If \(j=1\), there is no special transfer. The four remaining slots cost at most \(25\) each. Send any deficit, at most \(15\), to the sole neighbor counted by \(j\). Such a sender needs a direct charge and has \(s\ge5\). If the recipient has degree five, the sender is a peak, so the recipient has a strictly higher neighbor. Indeed if also a peak, its path of order \(q\) must use the sender penultimately. That sender has no other neighbor of degree at least five, so this path contains no other vertex of degree five. The recipient therefore has no other equal neighbor by the peak condition, giving \(s=2\) at the sender, impossible.
* If \(j\ge2\) and there is a special transfer or an incoming deficit from an equal neighbor, allow \(30\) for each of the \(5-j\) remaining slots. Either of those expenses forces a strictly higher neighbor by the previous arguments. Thus at most \(j-1\) incoming deficits are possible. The total is then at most \(30(5-j)+15(j-1)\le105\). Pass any excess above \(85.04\), at most \(20\), to one strictly higher neighbor. Without either expense the \(5-j\) slots cost at most \(25\) each.


At degree \(d\ge6\) each slot costs at most \(20\) except for direct charges, since special transfers only involve degree five. Without direct charges \(20d\le40d-114.96\). With one, an increasing successor exists and takes no transfer, so \(25(d-1)\le40d-114.96\) covers everything.

## Degree-four peaks

Consider the subgraph induced by the degree-four vertices. All neighbor counts in this section refer to this subgraph. A peak is never a cut vertex in its component. A prefix of order \(q\) ending at it must include every neighbor, visited in a single degree-four segment before reaching the peak. In particular a peak incident with a bridge has only that one neighbor.

An isolated peak needs a cubic input of \(g=q-1\). If outside rows this refunds \(0.32\), exactly what is needed since \(3B=A+0.32\). A row end requires a second input, and \(2(0.16)+2B<A\). Two adjacent peaks with one of them of internal degree one form a whole pair by the bridge observation. Each needs a lower input with \(g=q-2\) to supply its partner and pays at most \(14.8+2B=A\).

A peak with one neighbor, a nonpeak, is called an end. Pass any deficit to its neighbor. For \(s\le3,s=4,s\ge5\) the bounds on this deficit are respectively
\[
  0.32,\qquad 22.52,\qquad F=44.72=3(29.92)-A.
\]
A peak with two neighbors runs a deficit only for \(s\ge5\), with maximum \(S=14.8=2(29.92)-A\). Call such a peak short. Both its lower neighbors have \(g\le3\), since an input with \(g\ge4\) costs at most \(15\) by the billing rules, and \(15+29.92<A\). Pass this deficit to one neighboring nonpeak if possible.

If both neighbors \(a,b\) of a short peak \(x\) are peaks, they are adjacent. Otherwise the nonadjacent peak test would force a path of order \(q\) to one avoiding the other and using \(x\) penultimately, with at most three vertices before \(x\). Both \(a,b\) have at least three degree-four neighbors. If \(a\) had just two, a path of order \(q\) to \(b\) would have to contain \(a,x\), which connect to the rest only via \(b\). Thus \(b\) would have no more neighbors and \(s(x)\le3\). Split this deficit equally between \(a,b\).

A peak with three neighbors can receive at most two such shares. Indeed three would require each of the three neighbors to be short and have its remaining neighbor among those three by the triangle condition. This would give a matching covering three vertices. Its available \(A-29.92=15.12\) covers two shares. A peak with four neighbors easily pays four shares.

## Degree-four nonpeaks

For a nonpeak \(w\), let \(b\ge1\) count strictly higher neighbors, \(\ell\) adjacent ends and \(t\) all other degree-four neighbors. The budget is at least \(A+bH\). An adjacent end has \(s\le1+s(w)\) and forces \(g(w)=q-1\) by its own peak prefix (the only degree-four neighbor must be penultimate).

Suppose first that \(g(w)=q-1\). All strictly higher neighbors are terminal. When \(s(w)\le2\), each of the \(4-b\le3\) remaining slots costs at most \(B\). When \(s(w)=3\), at least one of these slots is counted in \(t\), and costs at most \(S\). The total is at most \(2(22.52)+S<W\).

When \(s(w)\ge4\), again \(t\ge1\). The bound is \(F\) per end or lower neighbor and \(S\) per other degree-four neighbor. Thus \(b\ge2\) or \(t=3\) is covered. For \(b=1,t=2\) we have \(F+S<W\), leaving only the case where both other neighbors \(x,y\) are short. They are not adjacent, since otherwise all continuations from \(w\) have order at most three. If the remaining slot costs at most \(W-2S\) we are done. Otherwise a prefix reaching \(w\) through that slot is too short to have order \(q-1\). Indeed a lower neighbor with \(g\ge4\) costs only \(15\), and an end with so large a deficit has \(s\ge5\), hence any prefix from below to the end has order at most \(q-4\) by concatenation. Now use the nonadjacent peak test on \(x,y\), say with a prefix to \(x\) avoiding \(y\). It must contain \(w\) penultimately, since with \(y\) excluded no route from \(w\) to \(x\) remains except the direct edge. The prefix of order \(q-1\) to \(w\) has to come through the remaining slot, a contradiction.

The only remaining case is \(b=t=1,\ s(w)\ge4\). Call this a branch, with attachment \(p\) the sole neighbor counted in \(t\). Any prefix ending at \(w\) avoiding \(p\) has order at most \(q-3\), since a continuation of order four goes through \(p\) and cannot revisit any adjacent end. Thus every prefix of order \(q-1\) to \(w\) goes through \(p\) penultimately. We have
\[
                     g(p)=q-2,\qquad p\text{ a nonpeak}.
\]
In fact \(wp\) is a bridge in the graph induced by the fours. Deleting it leaves just \(w\) and its adjacent ends on that side. If \(p\) were a peak it would be an end, excluded by the definition of \(t\). A prefix of order \(q-1\) to \(p\) would have to contain \(w\), or we could append \(w\) and its higher neighbor. But then it would require order \(q-2\) to \(w\) avoiding \(p\). In particular \(p\) charges nothing to \(w\). Pass any deficit to \(p\), at most
\[
                    M=2F-W=27.392 .
\]

## Conservation at the attachment

Consider any nonpeak \(p\) with \(g(p)\le q-2\), using \(b,\ell,t\) now for this vertex. Here \(\ell=0\), lower costs are at most \(25\) each, and degree-four neighbors can cost at most \(S\) except for incoming branch deficits.

An adjacent branch \(w\) is called supplying if a prefix to \(w\) of order \(q-3\) avoiding \(p\) exists. It then costs at most
\[
        M-D,\qquad D=29.92-19.84=10.08.
\]
Indeed the prefix either enters \(w\) from below with lower \(g\ge q-4\ge4\), costing at most \(15\) instead of \(F\), or comes through an end with a lower input of \(g\ge q-5\ge3\). That input costs at most \(19.84\) instead of \(29.92\), reducing the end deficit by at least \(D\) whenever it would otherwise exceed \(F-D\). These bounds require no disjointness between prefixes in different branches.

For **each** adjacent branch \(w\) there must be a prefix of order \(q-2\) to \(p\) avoiding it, by the prefix to \(w\) proved above. If \(t\ge1\), every degree-four neighbor is a branch and no lower neighbor has \(g\ge q-3\), there must therefore be at least two distinct supplying branches. A lower neighbor with \(g\ge q-3\) costs at most zero here by consequence 1. Also, if all degree-four neighbors except one are branches, the exception cannot be a short peak. Its edge to \(p\) is a bridge in the same induced graph since the branches lead nowhere else in the degree-four graph. This applies even without branches when \(t=1\).

* If \(b\ge2\), at most two remaining slots cost at most \(M\) each. Suppose henceforth \(b=1\). For \(t=0\) the special transfer rule suffices.
* For \(t=1\), without a branch the two lower charges cost at most \(50\). With one branch a lower neighbor must have \(g\ge q-3\), giving cost at most \(M+25\).
* For \(t=2\), without branches the bound is \(2S+25\). With one it is \(M+25\). With two and a lower input of \(g\ge q-3\) it is \(2M\). Otherwise both branches supply, giving \(2(M-D)+25=59.624\).
* For \(t=3\) and zero, one or two branches, the bounds are \(3S,M+2S,2M\), respectively. With three the total is at most
\[
                3M-2D=62.016 < W=62.048 .
\]

There is no circular routing. The special degree-five payments depend only on lower bills. Any equal-degree transfer at degree five goes from a vertex with \(j=1\) to one with \(j\ge2\) and a strictly higher neighbor. At degree four the peak payments go to nonpeaks or to peaks that absorb them. The only further payments run from branches with \(g=q-1\) to attachments with \(g=q-2\), where they stop. All costs are covered, proving the first bound.

## Improvement for \(k\ge10\)

Now \(q\ge9\). Use \(40d-115\), summing to \(5(16e-23n)\). The same argument works with the following adjustments. The extra unit of prefix length matters at supplying branches.

* The weights from degree two are \(-35,5,45,85\). Use \(B=15\) and an initial bill of \(12.5\) at a \(Y\), contributing \(10\) and \(17.5\) respectively per low. The direct charges become \(25,17.5\). The remainders for two \(Z\)'s and for the mixed case are \(15,7.5\). For a low between a high vertex and an ordinary cubic, the high vertex still pays \(10\) and the cubic pays \(25\) in place of \(24.96\). Every ordinary cubic still pays at most \(25\) per incident low. Charge \(15\) at each row interior and zero at its ends. No refunds are necessary. The row gets at least \(5(5)+3(15)=70\), and ordinary paths of order at least four get at least \(4(5)+30=50\) when they need it. Orders one to three are covered by \(5+2(15)=35\) for at most one low and \(3(5)+3(15)=60\) for two.
* In the charge table use \(15\) for both columns when \(s\le4\), since mixed qualification starts at \(q-4\ge5\). For \(s\ge5\) use \(30,45\) respectively. For a lower neighbor with \(g\ge4\) the cost at either type of vertex is at most \(15\). The restriction in consequence 1 remains unchanged. Use \(H=17,W=62\), still increasing a special transfer to \(30\), which covers three charges of \(25\) together with \(A=45\). Degree five has \(85\) against costs of at most \(85,100,105\) in the three cases, with the same transfers of deficits. At degree six the budget \(125\) covers \(5(25)\) and \(6(20)\), with increasing slack thereafter.
* An isolated peak with the long input pays at most \(3(15)=45\), and a pair pays at most this per vertex. An end with \(s\le4\) has no deficit. Take \(F=45,S=15\). A short peak still requires two inputs of \(g\le3\) since \(30+15=45\), and two half shares fit at a peak with three neighbors. For a nonpeak with \(g=q-1\) the costs when \(s(w)\le3\) are at most \(45\) in total. For longer continuations \(F+S=60<W\), and the same two-short-peak exclusion applies if the remaining slot costs more than \(W-2S=32\).
* Use \(M=28\). A supplying branch now saves \(D=15\), because even through an end we need a lower input with \(g\ge q-5\ge4\), costing at most \(15\) instead of \(30\). Thus the attachment costs for \(b\ge2\) are at most \(56\). For \(b=1\) after the special case the respective maxima from the same lists at \(t=1,2,3\) are
\[
 \max(50,53)=53,\qquad \max(55,53,56,51)=56,\qquad
 \max(45,58,56,54)=58.
\]
All fit within \(62\), proving the second bound.

## Scope and sources

This is a finite discharging argument for ready graphs. Its transfer to the limit uses [R] only. For the first bound the three-branch slack is \(0.032\). At \(q=8\) the threshold \(q-5=3\) admits a \(Y\) input, which is why the larger discount for an ordinary cubic cannot simply be used there. For larger \(q\) the proof still allows the worst branch deficit at every depth. Sharper bounds would require additional control on how charges combine or persist through further vertices.

The optional check `python3 -B -O strong.py` tests the numerical budgets using integer arithmetic. The path arguments and the unbounded ranges are proved above.

* [L] [A lower bound of 10/7 for all orders at least nine](LOWER.md), structural lemmas, row-end test and qualification rule. Its discharging argument develops the accompanying order-eight work.
* [R] [A reduction to repeatable graphs](../PROOF.md), main theorem.
* [T] [Trees with equal leaf depths](PROOF.md), upper bounds for comparison.
