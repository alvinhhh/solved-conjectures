# The tree bound is sharp at order eleven

For [Problem 15 of Žarko Ranđelović](https://arxiv.org/pdf/2612.26514#page=12),
\[
             \lim_{n\to\infty}\frac{h(n,11)}{n}=\frac{935}{644}.
\]
In fact for every \(k\ge11\) every ready saturated graph satisfies \(644e\ge935n\). The lower bound on the limits follows from [the reduction to repeatable graphs](../PROOF.md). For \(k=11\) the [equal-depth tree](PROOF.md) has diameter seven, 16 leaves and 14 internal vertices, giving order \(41(14)+70=644\) and size \(60(14)+95=935\).

Put \(q=k-1\ge10\). Increasing paths are simple with nondecreasing ambient degrees. Saturation forbids an increasing path of order \(q+1\) and requires one after inserting each missing edge with both degrees updated. Readiness requires, at each vertex, that raising its degree label alone gives an increasing path of order \(q\) ending there or one of order \(q+1\) anywhere. Write \(g,s\) for maximum orders of paths ending and starting at a vertex before any changes. On an edge from a strictly lower \(u\) to \(v\), \(g(u)+s(v)\le q\).

We use the structural arguments in [L](LOWER.md) and [D](DEPTH.md). The new steps are a path replacement when the usual split at degree four is inadequate, and a third distinct entrance in the deepest case. We also use the mixed-low assignment from [order ten](TEN.md).

## Inputs and prices

From [L], “Path constraints” and “Cubic components and rows”, and [D], “Structural inputs”, use the following facts.

* A peak has no strictly higher neighbor and has \(g=q\). Each such prefix contains every equal neighbor. A path of order \(q\) to one of two nonadjacent equal peaks avoiding the other exists by edge insertion. On a path of order \(q\) to a peak, the successor of any equal neighbor of that peak other than the penultimate vertex must itself be a peak, by rotation. A peak cannot be a cut vertex in its degree class. A bridge at a peak in that class is its only edge there.
* At a vertex with a unique higher neighbor, this neighbor is one degree higher, with a prefix of order \(q-1\) avoiding the given vertex. The prefix can also avoid any specified different peak of the higher degree.
* The minimum degree is two. Lows (degree two) induce singletons and pairs, and each isolated low has a cubic neighbor. Set aside whole cubic components at density \(3/2\). Remaining cubic components are paths and cycles of order at most \(q-1\), each vertex having a high neighbor (degree at least four). A row is a path of \(q-3\) cubics with a paired low at each end. These account for all paired lows. Other paths have at most one isolated low per end, including up to two at a singleton. At order \(q-1\) there are none.

Give each vertex \(480d-1390+r\), with \(r=-610/161\), totaling \(960(e-935n/644)\). Define
\[
 a=50+r,\quad L=430-r,\quad A=530+r,\quad H=202+r/5,\quad W=A+H .
\]
A cubic has \(a\), a low needs \(L\), a four has \(A\) and a five has \(5H\). Set
\[
\begin{aligned}
 C&=L-a,& B&=244,& P&=(a+B)/2,& E&=C-P,\\
 F&=3C-A,& S&=2C-A,& M&=2F-W,& N&=2M-W .
\end{aligned}
\]
The useful estimates are
\[
\begin{gathered}
 46<a<47,\quad L<434,\quad 526<A<527,\quad201<H<202,\quad727<W<728,\\
 387<C<388,\quad145<P<146,\quad E<243,\quad
 636<F<637,\quad 248<S<249,\quad 545<M<546,\quad 363<N<364 .
\end{gathered}
\]
The tight relation is \(2N=W\).

## From low and cubic vertices to high vertices

A bill at a high vertex is an amount it owes through the indicated neighbor. Bill \(B\) for each cubic singleton \(Z\) with two lows, allowing \(P\) per low. At each vertex \(Y\) of a two-vertex cubic component with two lows, pay \(L-P\) if its low meets a \(Z\), and \(L/2\) otherwise, billing the unique high neighbor the payment minus \(a\), at most \(E\). Every \(Z,Y\) has a unique high neighbor, hence a four with \(g\ge q-1\).

* When the other end of the low at a \(Z\) or \(Y\) is high, charge that high vertex directly \(L-P<289\) or \(L/2<217\), respectively. These direct charges need \(s\ge q-2\) and \(s\ge q-3\).
* For two \(Z\)'s, split the remaining \(C-B\) equally among their distinct high neighbors qualifying by \(s\ge q-3\), through one incidence each. There is at least one, and a sole qualifier cannot be a peak. These facts and the direct thresholds are exactly the raise and insertion tests in [L], “Costs at high vertices”.
* At other isolated lows let an ordinary cubic neighbor pay the balance, split equally when both are ordinary. With a high neighbor bill the latter 120 and the ordinary cubic \(L-120\). Every ordinary cubic payment is at most 314.

On cycles bill zero. For rows and ordinary paths the following prices are per high incidence at the cubic vertex.
\[
\begin{array}{c|r}
\text{case}&\text{price}\\\hline
g=q-1,\ \text{two high neighbors} &-206\\
g\ge5,\ \text{at least two high neighbors, otherwise}&0\\
g=q-1,\ \text{one high neighbor}&0\\
g=q-2,\ \text{one high neighbor}&38\\
\text{remaining}&170
\end{array}
\]
Negative prices are refunds. The row pays both its paired lows: its ends have \(g=q-1\), next positions have \(g=q-2\), and the others have \(g\le q-3\). Already \(7a+2(38)+3(170)>2L\).

For ordinary paths with one to four vertices, a singleton or pair has at most one low with at least two bills of 170 available. At orders three and four with two lows, three bills and \(3a\) cover 628. With one low the end with that low and the adjacent interior alone suffice. At orders five through \(q-2\), at least three interiors cost 170 each. Indeed the interior prefix orders are at most the path order, with at most two extreme interiors attaining \(q-2\). Thus \(5a+510>628\) suffices unless there is a refund. This requires order \(q-2\), a low at one end and no low at the other. Even \(8a+510>314+412\). At order \(q-1\), at least five interiors have \(g\le q-3\), giving \(9a+850>824\).

Consequently:

1. At a high vertex of degree at least five or \(g\le q-2\), every lower bill except the two direct charges is at most 170, and is nonpositive at a lower input with \(g\ge5\). This uses the unique higher neighbor condition.
2. For \(s\le q-4\) every bill is at most \(B\). In general the caps at peaks and nonpeaks are \(C\) and \(2C-B<532\). At a peak, to cost \(C\) the input must be a \(Z\) receiving both half-shares. Otherwise the cost is at most \((B+C)/2<316\), at least 71 below \(C\).
3. At every high vertex a lower input with \(g\ge3\) costs at most \(B\), one with \(g\ge4\) at most 170, and one with \(g\ge q-2\) at most 38.

## Funding from above and the small peaks

Apply [D], “Funding from degree five and above”, with the following constants. Send \(H\) per four ordinarily, increased to 350 at a four with just one high neighbor, strictly higher, and lower charges exceeding \(W\). This suffices by \(A+350>3(289)\). Such a special four needs a direct charge: if \(g=q-1\), its successor is terminal and it has an input of \(g=q-2\), so \(38+2B<W\). If \(g\le q-2\), three nondirect bills cost at most 510. Thus \(s\ge q-3\). The sole higher neighbor is a five with \(g\ge q-1\) and cannot be a peak by insertion from the directly charged low, as in [D]. It has both a strictly higher and an equal neighbor.

At a five with \(j\) neighbors of degree at least five, \(j=0\) needs at most \(5H\). At \(j=1\) there is no special transfer, and any shortfall is below \(4(289)-1005=151\). Send it to that neighbor. As in [D], the sender has a direct bill, and an equal recipient must be a nonpeak. For \(j\ge2\) without special transfers or incoming equal shortfalls use \(3(289)\). Otherwise a strictly higher successor exists. The costs are bounded by \(350(5-j)+151(j-1)\le1201\), so send any shortfall, less than 196, to a strictly higher vertex. At degrees \(d\ge6\), without a direct charge use \(202d\); with one use \(289(d-1)\), since a successor takes no payment. Both are below \(480d-1390+r\) already at six, with increasing slack.

Hereafter consider the graph of the fours, with degrees in it called internal. An isolated peak needs a cubic input of \(g=q-1\). With two high neighbors the refund gives \(3B-206<A\). With one, the avoiding prefix of order \(q-1\) to this peak needs a second input of \(g\ge q-2\). Use \(2B+38<A\). A peak of internal degree one adjacent to another peak belongs to an isolated pair by the bridge property. Each must supply the other, so needs an input of \(g=q-2\), again giving \(2B+38<A\).

An **end** is a peak with just one equal neighbor, a nonpeak. Send its positive deficit to this neighbor, at most \(F\), only \(3B-A<206\) for \(s\le q-4\). A peak of internal degree two with a positive deficit is **short**. Its deficit is at most \(S\) and its \(s\ge q-3\) since \(2B<A\). Its lower inputs have prefix at most three. We now specify how to divide its costs.

## Splitting a short deficit

At a nonpeak \(w\), let \(b\) count its strictly higher neighbors and \(t\) its equal neighbors other than ends. An adjacent end forces \(g(w)=q-1\), so higher successors are terminal. Call \(w\) constrained when \(b=1,t=2\), it has an end and a short neighbor, and \(s(w)\ge5\).

Use the following rules in order.

1. When a short peak has a peak neighbor of internal degree two, assign its full deficit to its other neighbor, necessarily a nonpeak. This is [D]'s exceptional case. Its recipients are treated separately below.
2. Otherwise start by dividing equally. If a side is constrained, leave just enough on that side to fit together with its end, moving any excess to the other side. As shown below there is at most one such side. We examine separately the case when that other side is a peak with three equal neighbors.

For the structural arguments retain [D], “Sharing peak deficits”, and “Unequal shares”. Here are the consequences. A short peak between peaks has these two adjacent and both of internal degree at least three. A peak with three equal neighbors can receive at most one share. These arguments use \(s\ge5\) at short peaks, with no numerical price assumptions. In particular no rule-1 full transfer goes to a peak.

For clarity, if \(x\) is short at a constrained \(w\) and \(p\) is its other neighbor counted by \(t\) at \(w\), then \(p\) is a nonpeak. Otherwise if \(x,p\) are nonadjacent the avoidance test forces \(w\) penultimately with entry via its end. The resulting prefix to \(w\) extends along its long continuation, which cannot use the end. If they are adjacent, the triangle and the end can attach to further fours only via \(p\), impossible by non-cutness and \(s(w)\ge5\). Thus \(w\) must be penultimate on **every** order-\(q\) path to \(x\): the other onward neighbor \(p\) would have to be a peak by rotation, and the end leads nowhere. This proves uniqueness of a constrained side and of its incident short peak.

Under rule 2 the cost at the side opposite a constrained \(w\) is at most
\[
                    \max(S/2,F+S-W)<159 .
\]
An increase from the half share occurs only if the end's bill is exactly \(F\) and the short deficit exactly \(S\). In fact the first drop from either maximum is at least 71, and
\[
                      F+(S-71)/2<W .
\]
Thus in any increased split, the end \(y\) at \(w\) has three \(Z\) inputs, the short \(x\) has two, and we have a prefix of order three at \(y\) entirely below four until its last vertex.

A peak with four equal neighbors can pay the shares. Each short neighbor with its other neighbor a nonpeak must be penultimate by rotation, so there is at most one of this kind. If another kind occurs then one of the remaining neighbors must be a peak with internal degree at least three, by the triangle property. Thus there are at most three charges and \(3(159)<A\) suffices.

A peak \(z\) with three equal neighbors normally pays at most \(C+S/2<A\). An increased share fits too unless its own lower slot costs \(C\), since \(316+159<A\). The remaining case is impossible by the following argument.

### The last increased split

Let \(x\) be short between the constrained nonpeak \(w\) and a peak \(z\) of internal degree three whose sole lower input is a \(Z\). Let \(y\) be the end at \(w\), with a three-vertex prefix ending there from below. All order-\(q\) paths to \(x\) contain \(z\) and end through \(w\). On any such path \(z\) cannot be the first four. Otherwise it has at most two predecessors. Replace the path by the three-vertex prefix to \(y\), then \(w\), then the degree-four part from \(w\) back to \(z\) in reverse order, then \(x\). The old four segment cannot use \(y\), and the new path is longer. Thus both of the other equal neighbors of \(z\) flank \(z\) on every such path.

Choose as \(a_0\) the successor of \(z\) on one such path. It is a peak by rotation. Because \(a_0\) and \(x\) are nonadjacent and **every** order-\(q\) path to \(x\) contains \(a_0\), there must be an order-\(q\) path to \(a_0\) avoiding \(x\). It contains \(z\). If \(z\) is not penultimate then it is first among the fours, with only one available equal neighbor besides \(a_0,x\). Neither \(w\) nor \(y\) can lie internally on the ensuing segment since, with \(x\) absent, their only exit is via the other non-end neighbor of \(w\). Replace the at most two predecessors of \(z\) by the prefix to \(y\) followed by \(w,x\), a contradiction. If \(z\) is penultimate, **replace just the last vertex** \(a_0\) by \(x\). This gives an order-\(q\) path to \(x\) avoiding \(a_0\), again impossible.

## Nonpeaks, branches and attachments

We postpone rule-1 exceptional recipients as in [D], “Adjacent peaks of internal degree two”. The structural part there gives at least two equal neighbors besides ends at such a recipient, no adjacent end and no possibility of being a branch or a double attachment in the following argument. Its charges terminate at that recipient. No bounds on the outside costs are used to prove the path constraints at a branch or double attachment.

Take a nonpeak \(w\) with \(g(w)=q-1\). Higher neighbors are terminal.

* When \(t=0\) we have \(s=2\). If \(b\ge2\), \(2B<W\) suffices. With an end use \(206+2B<W\). With no end an input of prefix \(q-2\) is needed, giving \(38+2B<W\).
* If \(s(w)\le4,\ t\ge1\), each end has \(s\le5\le q-4\), so every remaining slot after the higher neighbors costs at most \(B\), and those counted by \(t\) at most 159. Hence \(2B+159<W\).
* At \(s(w)\ge5,\ t\ge1\), three shares fit. With \(b\ge2\) there are at most two shares or only one other slot besides a single equal edge counted in \(t\). Such a sole edge is a bridge and carries no short bill. With \(b=1,t=2\), two short neighbors are impossible by [D], “Branches”: adjacency leaves no long continuation, and otherwise avoidance forces \(w\) penultimately with entry through the remaining slot. The resulting prefix extends along the long continuation. A lower bill plus one share fits since \(532+159<W\). An end with a short neighbor is precisely the constrained case just settled.

This leaves \(b=t=1\) with \(s(w)\ge5\), a **branch**. Its other two slots are lower neighbors or ends, at most \(F\) each. By [D], “Branches”, its edge to the neighbor \(p\) counted by \(t\) is a bridge. This attachment is a nonpeak with \(g(p)=q-2,\ s(p)\ge4\), requiring a prefix of order \(q-2\) avoiding the branch. The branch has prefixes of order at most \(q-4\) avoiding \(p\). Pass its positive deficit, at most \(M\), to \(p\).

As in [D], “The second level”, such a prefix to \(p\) cannot come through another branch, nor from below by the continuation bound. At most two branches meet an attachment. A **double attachment** \(p\) has two, and its remaining equal neighbor \(u\) is a nonpeak satisfying \(q-3\le g(u)\le q-2\). Every prefix of order \(q-2\) at \(u\) arrives through \(p\). These are bridge and path statements independent of the assignments. Pass at most \(N\) to \(u\), treating adjacent double attachments together.

We use two discounts at a branch on a prefix avoiding its attachment.

1. At order \(q-4\) the branch saves more than \(N\) from \(M\). A direct lower input has \(g\ge q-5\ge5\), so costs at most 170. An end used for entry has a lower input of \(g\ge q-6\ge4\), hence \(s\le6\le q-4\) at this end. It costs at most \(170+2B-A<132\). Thus the saving is at least \(\min(M,F-170)>N\). A double attachment with this branch sends zero. For an adjacent pair of double attachments each side needs this discount on the other to supply its required prefix. Thus both balance.
2. At order \(q-5\) the branch saves at least 140. A direct input now has \(g\ge q-6\ge4\), still costing at most 170. An entrance via an end requires an input of \(g\ge q-7\ge3\), costing at most \(B\), so the saving from \(F\) is at least \(C-B>140\). Two distinct such ends on the same branch save twice 140. These discounts pass through a double attachment in full up to two per attachment, since \(M,N>280\).

### The remaining vertices

Let \(u\) be a nonpeak with \(g\le q-2\) outside double attachments and exceptional recipients. There are no ends. Write \(i\le1,j\) for the numbers of adjacent branches and double attachments. Other equal neighbors cost at most 159 each, and a sole remaining equal edge besides these \(i+j\) is a bridge and costs zero.

* If \(i=j=0\), use the special-transfer rule when necessary or \(2(289),\ 289+2(159),\ 3(159)\), all below \(W\).
* At \(i=0,j=1\) with two lower neighbors, the prefix of order \(q-3\) to \(u\) avoiding the double attachment must come from below. Thus \(s(u)\le4\) and \(N+2(170)<W\) suffices. With one lower neighbor use \(N+289\), otherwise \(N+2(159)\).
* For \(i=0,j=2\) use \(2N=W\) unless there is a positive lower bill. In this last case \(s(u)\le4\) since an equal continuation uses a double attachment, and a strictly higher continuation is bounded by \(g(u)\ge q-3\). The positive lower input cannot supply order \(q-3\) through \(u\), as it would need \(g\ge q-4\ge6\). Thus each double attachment supplies the prefix for the other, passing through one of its branches at order \(q-5\). Use \(2N-2(140)+170<W\).
* With \(i=1\), we have \(g(u)=q-2\), hence \(j\le1\) by the mandatory penultimate vertex rule. When \(j=1\), the prefix through the double attachment contains an order-\((q-4)\) branch prefix there, so it sends zero. If there is a lower neighbor then \(s(u)\le4\) via the double attachment, branch or any higher successor. A possible additional equal edge is a bridge and costs zero. Thus \(M+170<W\) suffices.
* With \(i=1,j=0\), at least one more equal neighbor is required. With two more, at most one of those can be short. If both were short and adjacent they would leave no continuation of order four from \(u\): the branch gives at most three counting \(u\), as do higher successors. If nonadjacent the avoidance test forces \(u\) penultimately, contradicting \(g(u)=q-2\). Thus \(M+159<W\) suffices. With just one other equal neighbor, its edge costs zero. A lower charge at most 170 fits. A larger one is direct, forcing \(s(u)\ge q-3\) starting away from the branch. Thus the branch has \(s\ge q-2\). An adjacent end there has \(s\ge q-1\), so all its lower inputs have \(g\le1\), costing at most 289. Thus an end slot costs at most \(3(289)-A<341\). A lower slot directly at the branch can have prefix order two, so here we use the nonpeak cap \(D=2C-B=85516/161\), also covering the end slots. The branch sends at most \(2D-W=53912/161\). The direct bill at \(u\) costs at most \(L-P=46478/161\), giving in total \(100390/161<W=117120/161\).

### Three double attachments

At \(i=0,j=3\), each double attachment needs a prefix of order \(q-3\) at \(u\) avoiding itself. This must pass through a different double attachment, with an order-\((q-5)\) prefix at one of its branches. Thus at least two double attachments can supply such a prefix.

If one such branch prefix comes directly from below, the saving is at least \(\min(M,F-170)>N\). The corresponding double attachment sends zero and \(2N=W\) pays the others. Otherwise call every end usable in such a prefix a supplying end. There are at least **three distinct** supplying ends. Indeed with just two, one at each of two double attachments, every path of order \(q\) to one must use the other. Tracing backwards from the target, the prefix of order \(q-1\) at its branch must use its attachment. The preceding prefix of order \(q-2\) to that attachment requires \(u\) penultimately. To reach \(u\) in order \(q-3\) one must then use the opposite supplying end by hypothesis. The two ends are nonadjacent peaks, a contradiction.

Take three such ends in at least two double attachments. This is possible since at least two supply. With at most two discounts per attachment there is no loss to positive parts. The cost \(3N-3(140)<W\) fits. This finishes the ordinary nonpeaks.

## Exceptional recipients

Take a short \(x\) with a peak neighbor \(v\) of internal degree two and nonpeak neighbor \(w\). Write \(z\) for the other neighbor of \(v\). Apply the structural part of [D], “Adjacent peaks of internal degree two”. In particular \(z\) is a nonpeak. Both \(x,v\) are forced penultimate on every order-\(q\) path to the other. Each such \(w\) lies on a cycle with \(g(w)\ge q-2\), has no end neighbor, and is neither a branch nor a double attachment.

If \(w=z\), a remaining equal neighbor at \(w\) cannot be a branch. It cannot be a double attachment either, since then [D] gives \(s(x)\le6\), whereas here \(s(x)\ge q-3\ge7\). Any lower slot has \(g\ge q-3\) and costs at most zero, as in [D]. If \(w\ne z\), the fourth slot besides \(x\), the other forced peak and a higher vertex is an equal neighbor without any end, branch or double-attachment obligation, by the avoidance argument in [D].

Hence we need cover at most three short bills and no other positive charges. Unless all three are full rule-1 assignments, \(2S+159<W\) suffices. In the remaining case \(w\) has three such short neighbors and a higher one. Take two of them nonadjacent, which is possible by internal degrees. On a path of order \(q\) to one avoiding the other, \(w\) must occur but cannot be penultimate, since the opposite peak of internal degree two must be penultimate. Thus \(w\) must be first: it has no lower neighbor, and just one usable equal neighbor besides the target, needed to leave \(w\). Prepend the avoided equal neighbor, contradicting maximal order. This rules out the last case.

All vertex costs have now been covered. This proves the claimed lower bound and the equality of the limit at order eleven.
