# Rigidity of the diameter-seven tree construction

Among positive orders \(n\) and parameters \(k\ge11\), the equality
\[
                         h(n,k)=935n/644
\]
holds precisely at \(k=11\) and \(644\mid n\). We prove the stronger assertion that a saturated graph of this density must have the degree counts
\[
                           (240,240,150,14)\cdot n/644
\]
in degrees two through five. Its degree-four components are the same trees as in [the construction](PROOF.md). The conclusion does not prescribe the entire wiring.

By coprimality, \(644\mid n\) and so the [finite lower bound](ELEVEN-FINITE.md) applies. In its small-peak, subcubic and maximum-degree-four cases the comparisons are all strict. Hence we may use the allocation of [the order-eleven proof](ELEVEN.md) with its finite readiness substitutions.

## Vanishing of all surpluses

The total weight is zero. All payments, including passed deficits and refunds, are internal. Hence any final positive balance is impossible. A group of accounts settled together must also have zero net balance.

Whole cubic components and cycles have strict slack, as do rows and ordinary cubic paths by the strict inequalities in the cubic assignment. There remain only \(Z\)'s and \(Y\)-pairs at degree three. No vertex has degree at least six by the strict funding estimates. Every five is therefore a peak. There is no special transfer, and a five with just one equal neighbor cannot pass a shortfall to it by the insertion argument in the finite bound. At two or more equal neighbors the costs are at most \(3(289)<5H\). If each five has at most one equal neighbor, a pair gives \(s=2\), ruling out direct bills and leaving strict slack. Hence every five has five neighbors of degree four. Equality at each slot requires the full ordinary transfer \(H\), as every remaining lower cost at an isolated five is strictly less.

For the fours we examine the accounts after all ordinary transfers.

* Isolated peaks, isolated pairs of peaks and peaks of internal degree three or four have strict slack by the bounds \(3B-206,2B+38,C+S/2,316+159,3(159)<A\). Every exceptional recipient has strict slack by \(2S+159<W\).
* Nonpeaks with \(g=q-1\) other than branches have strict slack by the bounds for \(t=0\), for small \(s\), and for at most three ordinary shares. In the case \(t=2,\ b=1\), a lower input plus a share costs at most \(532+159<W\). An end with no share costs at most \(F<W\). A constrained vertex paying for an end and a short neighbor could spend exactly \(W\) by increasing the opposite share. This would force slack there. Indeed that opposite vertex is either a peak of internal degree at least three, or a nonpeak with a short neighbor which is not constrained for this split. An opposite nonpeak here cannot be a branch or double attachment, since the branch's sole non-end equal neighbor is a nonpeak and a double attachment has only bridge edges at this level. A second simultaneous constraint there is impossible by uniqueness of the short neighbor at a constrained vertex. The strict bounds for nonpeaks receiving an ordinary or increased share are stated here and below. If there is no increase, either both bills are maximal and \(F+S/2>W\), or their sum is strictly below \(W\), since a drop saves at least \(71/2\).
* At \(g\le q-2\), outside double attachments and exceptional recipients, use the cases \((i,j)\) in the order-eleven proof. All the displayed comparisons are strict except for \(2N=W\). In case \((0,0)\) with a sole high neighbor there are only direct bills, since any cubic neighbor still possible has a unique high neighbor and forces \(g\ge q-1\). With at most one larger direct bill their sum is at most \(2L-P<723<W\), and two or more would require a special transfer. At \((0,3)\) a direct entrance supplying the prescribed prefix saves more than \(N\), so leaves strict slack at the corresponding double attachment itself. The three-end estimate \(3N-420<W\) is strict too. An adjacent pair of double attachments likewise saves more than \(N\) at each.
* Thus the only nonpeak outside branches and double attachments has \((i,j)=(0,2)\). It has no lower neighbor. A positive bill is excluded by strictness, and every remaining lower incidence would either be direct or force \(g\ge q-1\). It cannot have two higher neighbors since their two transfers would provide strictly more than \(W\). Its fourth neighbor is therefore equal. This neighbor cannot be a peak since the edge is a bridge and \(g\le q-2\) precludes an end. By the counts \(i,j\) it must be another such nonpeak.
An internal-degree-two peak with a positive deficit would have to send it to one of the excluded recipients. With no deficit it would need two lower payments adding to \(A\). The possibilities per input are
\[
              B,\ (B+C)/2,\ C,\ L/2-a,\ E,\ L-P,\ L/2.
\]
Here a \(Z\) can receive zero, one or two halves of \(C-B\), and a \(Y\) uses its mixed or ordinary payment. None of the 28 pair sums is \(A\). For example, after multiplication by 322 the list becomes
\[
                78568,\ 101684,\ 124800,\ 54960,\ 78076,\ 92956,\ 69840,
\]
and the target is \(169440\).

## Forced shape

Every branch requires an attachment with \(g=q-2\), necessarily a double attachment since \((0,2)\) allows no branch. Each double attachment requires a nonpeak neighbor outside its two branches, necessarily a center of type \((0,2)\). Two centers are paired across an edge. Each has two double attachments, each of those has two branches, and the bounds \(2N=W,\ N=2M-W,\ M=2F-W\) are tight in succession. Their positive right sides imply both incoming bills are maximal at each step. Thus each branch uses two ends, since lower inputs cost less than \(F\). Each end has three \(Z\)'s with both half-shares at each. No \(Y\) is left. There are no other peaks or nonpeaks among the fours.

Consequently each degree-four tree has two centers, four double attachments, eight branches and sixteen ends, with diameter seven. Each of its fourteen internal vertices has one hub neighbor of degree five. There are 48 supports per tree and just as many lows in total per tree, since every low sees two supports. Each hub uses five internal vertices, so the number of trees is a multiple of five and the asserted degree counts follow. At most two vertices precede the tree part of an increasing path. That part has at most eight vertices, at most seven if it continues to a hub. The maximum order is ten, attained by entering at an end and following a diameter. The ends are ready peaks and require order \(q\), forcing \(q=10\). Conversely the disjoint copies in the finite bound attain the stated equality.
