# Prefix savings in degree-four branches

For every ready saturated finite simple graph at order parameter \(k\ge10\),
\[
      e(G)\ge c_k |G|,\qquad
      c_{10}=950/657,\qquad c_k=425/293\quad(k\ge11).
\]
Consequently the limit of \(h(n,k)/n\) is at least \(c_k\) by [R]. At \(k=10\) the upper bound from [T] is \(139/96\), leaving a gap of \(41/21024\). Here \(h\) is the minimum size at order \(n\) for saturation with respect to degree-monotone paths, as in Žarko Ranđelović, Problem 15, §5, arXiv:2612.26514. This argument sharpens the accounting and branch argument in [B].

Put \(q=k-1\ge9\). Increasing paths are simple with nondecreasing ambient degrees. Saturation forbids order \(k\) but insertion of each nonedge, updating both degrees, produces such a path. Readiness means that at each vertex raising just its label by one produces a path of order \(q\) ending there or of order \(k\) anywhere. Write \(g,s\) for maximum increasing orders ending and starting at a vertex. At a strictly lower neighbor \(u\) of \(v\) we have \(g(u)+s(v)\le q\) by concatenation.

## Structural inputs

Use [L], “Path constraints” and “Cubic components and rows”. We list the inputs to make the scope of the argument precise.

* A peak has no strictly higher neighbor. It has \(g=q\), and each such path contains all its equal neighbors. For two nonadjacent peaks of equal degree there is such a path to one avoiding the other. A vertex with a unique strictly higher neighbor has that neighbor one degree higher with \(g\ge q-1\).
* Minimum degree is two. Lows (degree two) induce isolated vertices and pairs. Set aside whole cubic components, of density \(3/2\). Otherwise the induced cubic graph consists of paths and cycles, each vertex with at least one high neighbor (degree at least four). A paired low meets a cubic path end. Such a path, called a row, has \(q-3\) vertices, one paired low at each end and one degree-four neighbor at every vertex. Other cubic paths have at most one isolated low at each end, except singletons which may have two. Cycles have none. These paths and cycles have order at most \(q-1\), with no low entrance at equality. Each isolated low has a cubic neighbor, as its raise otherwise enables no entry.
* By [L], “Degree-four peaks”, a degree-four vertex without high neighbors having a row end as neighbor has a second cubic input with \(g=q-1\). Inserting from the opposite end's paired low to this cubic end forces a path ending with the high vertex and the raised cubic end, giving the second input.

For later use, if a path of order \(q\) ends at a peak \(v\) and an earlier equal neighbor \(x\) is not penultimate, its successor on the path must be a peak. Indeed retain the prefix through \(x\), go directly to \(v\), then reverse the equal-degree suffix back to that successor. A higher neighbor there would extend the path. Also, a peak is never a cut vertex in the graph induced by its degree, since all its equal neighbors lie on one path avoiding it. A peak incident with a bridge of that graph has only one equal neighbor.

## Cubic and low costs

Give each vertex \(480d-1390\), totaling \(10(96e-139n)\). Use these weights first for \(q\ge10\). All arguments below also apply at \(q=9\) up to an explicitly identified central-edge case. The section “Order ten” adjusts the weights for that order. We then sharpen the intermediate bound of \(139/96\) for \(q\ge10\) using a further prefix step. Starting at degree two the weights are
\[
             -430,\quad50,\quad A=530,\quad1010,\quad1490.
\]
A bill at a high vertex is an amount it must pay through the indicated neighbor. A refund is a negative bill.

Write \(Z\) for cubic singletons with two lows, \(Y\) for vertices of two-vertex cubic paths with one low at each end. Their unique high neighbors \(U\) have degree four and \(g\ge q-1\). Bill \(190\) initially via each \(Z\), which now pays \(120\) to each low. Bill \(165\) via each \(Y\), which pays \(215\) to its low. Two \(Y\)'s thus cover a low. For a low between a high vertex and a \(Z\) or \(Y\), bill the high vertex directly \(310\) or \(215\) respectively.

Use the qualification rule of [L], “Costs at high vertices”. A direct bill requires \(s\ge q-2\) or \(q-3\) respectively. For two \(Z\)'s divide the remaining \(190\) equally among their distinct high neighbors qualifying at \(s\ge q-3\). For a \(Z,Y\) pair divide the remaining \(95\) among the distinct qualifying high neighbors of the \(Z\), the \(Y\) and its cubic partner, with thresholds \(q-4,q-3,q-4\) respectively. Use one qualifying incidence per share. Indeed a path through the raised low needs to enter from a cubic neighbor with at most two preceding vertices via a \(Z\), three via a \(Y\), and continue through the indicated high segment. This gives the thresholds and a nonempty list. A sole qualifier cannot be a peak, since inserting from the low to that peak could use the edge only last with too short a prefix. Without the edge the raised peak cannot start the required long high segment, and a segment starting elsewhere still works on undoing the peak raise.

For every remaining isolated low let the ordinary cubic neighbor pay the balance (split evenly between two ordinary cubics). If its other neighbor is high, charge that vertex \(120\) and the ordinary cubic \(310\). The latter payment is at most \(310\) in all cases.

* Bill \(140\) per row interior and zero at the ends. This covers \(860\) already at order six. Refund \(40\) per high incidence on cycles and on paths of order \(q-1\). On the latter \(50m\ge40(m+2)\) for \(m\ge8\).
* For ordinary paths of order at most four bill \(190\) at each high incidence, except at an end with \(g=5\) and two high neighbors, where the bill is zero. At orders one and two there is at most one low and at least two high incidences. At orders three and four there are at least three billed incidences for at most two lows. The exception needs a low at the opposite end of an order-four path.
* At orders \(5\le m\le q-2\) bill \(190\) per internal vertex except when \(g\ge q-2\). At \(m\le q-3\) all interiors qualify, since their prefixes have order at most \(m\). At \(m=q-2\) at most the two extreme interiors are excluded, leaving at least three. Refund \(40\) at every high incidence of an end with \(g=q-1\). Such refunds require \(m=q-2\), with \(50m+570\ge620+160\).

Here are the resulting bounds per lower neighbor.

1. At a vertex of degree at least five or of \(g\le q-2\), all bills except the two direct cases are at most \(190\). At such a vertex a lower input with \(g\ge5\) costs at most zero: a billed interior has a unique high neighbor, and an end with two high neighbors and such a prefix is unbilled. At any high vertex an input with \(g\ge4\) costs at most \(190\). One with \(g=q-2\) costs at most \(140\), and one with \(g=q-1\) refunds \(40\) unless it is a row end.
2. For \(s\le q-5\) every bill is at most \(190\). At \(s=q-4\) the maxima for peaks and nonpeaks are \(285,380\). In general they are \(380,570\). Indeed a \(Z\) can add two shares of at most \(190\), halved for peaks, or only two shares of at most \(95\) at \(s=q-4\). A \(Y\) can add at most two shares of \(95\), also halved for peaks.

## Funding from degree five and above

Send \(H=202\) per degree-four neighbor, giving it a budget of at least \(W=A+H=732\) if it is a nonpeak. Increase to \(400\) for a special neighbor, defined as a degree-four vertex with only one high neighbor and lower costs exceeding \(W\). Here \(s\ge q-3\) and a direct bill is necessary. Indeed if \(g=q-1\) the sole high neighbor is strictly higher and terminal, so \(s=2\) and the three bills cost at most \(570\) in total. Otherwise the only way to exceed \(W\) uses a direct charge. Thus \(A+400=3(310)\) suffices.

The sole high neighbor of a special vertex has degree five and \(g\ge q-1\). It is not a peak. Insert from a directly billed low to this neighbor. A raised peak could only occur last, and the path through the raised low could have at most four vertices through it followed at most by the special vertex and the peak, too few. Without using a new step or the inserted edge the old path would work. Thus the neighbor has a strictly higher neighbor, and also an equal neighbor since it has \(s\ge q-4\) and each strictly higher neighbor is terminal.

At degree five let \(j\) count neighbors of degree at least five.

* At \(j=0\) there are no direct bills or special transfers and \(5H=1010\).
* At \(j=1\) there is no special transfer. Pass a shortfall of at most \(4(310)-1010=230\) to the sole such neighbor. A sender must have a direct bill and \(s\ge q-3\). If its recipient has equal degree, the sender is a peak incident to a bridge, so the recipient is a nonpeak (otherwise the pair would be isolated in the degree class and the sender would have \(s=2\)). In particular the recipient has \(j\ge2\).
* At \(j\ge2\) without special transfers or incoming shortfalls, at most three bills of \(310\) suffice. Otherwise there is a strictly higher neighbor to which to pass any excess. When a special transfer occurs there are at most \(j-2\) incoming shortfalls. At least one equal neighbor must begin a continuation of order at least \(q-4\) counting the present vertex, and a sender with \(j=1\) cannot do this. Hence costs are at most \(400(5-j)+230(j-2)\le1200\). Without special transfers the bound is \(310(5-j)+230(j-1)\le1160\). Thus outgoing shortfalls to strictly higher vertices are at most \(230\) throughout.

At degree six count neighbors of degree at least six by \(j\). With \(j=0\) costs are at most \(6(230)\le1490\), since no direct bill occurs. With \(j=1\) pass any shortfall, at most \(5(310)-1490=60\), to the sole such neighbor. The same bridge argument applies since a shortfall requires a direct bill. For \(j\ge2\) the cost including equal senders is at most \(310(6-j)+60j\le1360\). At degree \(d\ge7\) the bounds without and with direct bills are \(230d\) and \(310(d-1)\) respectively, both at most \(480d-1390\). In the second case an increasing successor takes no transfer.

## Sharing peak deficits

From here on, neighbors counted within a degree class refer to degree four. An isolated peak needs a cubic input with \(g=q-1\); outside rows the refund gives \(3(190)-40=A\), and a row end requires a second such input. A pair of adjacent peaks, one of internal degree one, is a whole pair by the bridge observation. Each supplies the other from an input with \(g=q-2\), paying at most \(140+2(190)\).

A peak with one equal neighbor, a nonpeak, is an **end**. Pass its positive deficit to that neighbor, at most
\[
 F=3(380)-530=610,
\]
reduced to \(325\) if \(s\le q-4\), and \(40\) if \(s\le q-5\). A peak with two equal neighbors and positive deficit is called **short**. Its \(s\ge q-4\ge5\), so any lower input has \(g\le q-5\). Subject to the exception below, charge **half** its deficit to each neighbor, at most \(J=(2(380)-530)/2=115\).

Here is why the split works even at other peaks. If a short peak \(x\) has two peak neighbors \(v,z\), they are adjacent. Otherwise a path of order \(q\) to one avoiding the other would have to use \(x\) penultimately with only a lower input, impossible. Both have at least three equal neighbors. Indeed if \(v\) had just two, a path of order \(q\) to \(z\) must contain \(v,x\), attached to the rest only through \(z\). Hence \(z\) has no further equal neighbor, contradicting \(s(x)\ge5\). If a short peak \(x\) has a peak neighbor \(v\) of internal degree two, its other neighbor \(w\) is therefore a nonpeak. In this case transfer the **entire** deficit of \(x\) to \(w\). This exception takes precedence over every split below, including the later unequal shares. We verify the budgets for these recipients separately in “Adjacent peaks of internal degree two”. Apply the rule to each short peak individually, including when \(v\) too is short. No internal-degree-two peak receives a charge.

**A peak \(v\) with three equal neighbors receives at most one share.** If a short neighbor \(x\) has its other neighbor \(b\) a nonpeak, then \(x\) must be penultimate in every path of order \(q\) to \(v\). Otherwise rotation makes \(b\) a peak. This rules out two such neighbors.

If a second short neighbor \(y\) forms a triangle with \(v\) and another peak \(z\), then the neighbors of \(v\) are \(x,y,z\). Test the nonadjacent peaks \(x,z\). A path to \(x\) avoiding \(z\) must include \(v\), necessarily penultimate since the only alternative equal exit \(y\) leads nowhere. Before \(v\) it can use at most \(y\) and a lower prefix, or just a lower prefix. A path to \(z\) avoiding \(x\) needs both \(v,y\), accessible only as the final pair before \(z\). Neither can reach order \(q\), since \(s(v)\ge4\) via \(x,b\) and a higher neighbor, and \(s(y)\ge5\).

Finally if two short neighbors both form triangles with \(v\) and peaks, they must both use the third neighbor as triangle partner (each partner needs internal degree at least three). That third peak cannot be a cut vertex, so these four form a whole component, contradicting the required continuation. This proves the assertion. Now \(380+J\le A\) and \(4J\le A\) cover internal degrees three and four.

For the moment set aside every nonpeak receiving such an exceptional charge. It has at least two equal neighbors other than ends, as proved below, so cannot be a branch. It has two peak neighbors or one peak neighbor and one further neighbor on a cycle besides the first peak, and cannot be a double attachment. The arguments about paths and bridges at branches and double attachments are independent of the bills at their outside neighbors.

## Branches

For a nonpeak \(w\) of degree four let \(b\ge1\) count strictly higher neighbors, \(t\) equal neighbors other than ends. Its other \(4-b-t\) slots are ends and lower neighbors. An adjacent end forces \(g(w)=q-1\) by its path of order \(q\), and has \(s\le1+s(w)\).

Suppose first \(g(w)=q-1\). Strictly higher neighbors are terminal. With \(t=0\), \(s(w)\le2\), so three slots at \(190\) suffice. With \(t=1\) the edge to the one neighbor counted in \(t\) is a bridge. That neighbor cannot be a peak, hence costs zero. If \(s(w)\le4\), each remaining slot costs at most \(325\), sufficient. For \(b\ge2\) and \(t\ge1\) even \(F+J\le W\) suffices.

At \(t\ge2\) the bounds \(3J\) or \(F+J\) suffice except possibly when \(b=1,t=2\) with both those neighbors short and the remaining slot expensive. We may assume \(s(w)\ge5\), since otherwise \(325+2J\le W\). The two short peaks are then nonadjacent, as adjacency leaves no continuation longer than three. A path of order \(q\) to one avoiding the other must use \(w\) penultimately: its remaining slot leads only to a lower vertex or an end. But any prefix via that slot concatenates with a continuation of order five through a short peak, so cannot have order \(q-1\).

There remains \(b=t=1,\ s(w)\ge5\). Call this a **branch**, with attachment \(p\) its neighbor counted in \(t\). A prefix to \(w\) avoiding \(p\) has order at most \(q-4\) by concatenation with a continuation of order five through \(p\). Thus every prefix of order \(q-1\) arrives through \(p\), giving a prefix of order \(q-2\) to \(p\) avoiding \(w\). Conversely a prefix of order \(q-1\) to \(p\) would have to contain \(w\), else append \(w\) and its higher neighbor. This forces \(w\) penultimately by the bridge, contradicting the prefix bound. Therefore
\[
          g(p)=q-2,\qquad s(p)\ge4.
\]
Pass the positive deficit of \(w\) to \(p\), at most \(M=2F-W=488\).

## The second level

A nonpeak \(p\) with \(g\le q-2\) has no ends and pays at most \(310\) per lower neighbor. Each branch attached to it needs a prefix of order \(q-2\) to \(p\) avoiding that branch. This prefix cannot come through another branch, by the \(q-4\) bound above. Nor can it come from below, since \(s(p)\ge4\). Thus a further equal neighbor is required. In particular there are at most two branches.

Call a vertex \(p\) with two branches a **double attachment**. Its remaining equal neighbor \(u\) must be a nonpeak since \(pu\) is a bridge. We have
\[
               q-3\le g(u)\le q-2.
\]
The prefix to \(p\) yields the lower bound, and a prefix to \(u\) avoiding \(p\) can append \(p\), a branch and its higher neighbor. One through \(p\) has order at most \(q-2\) by the branch bound. In particular **every prefix of order \(q-2\) to \(u\) comes through \(p\)**. Unless \(u\) too is a double attachment, pass the positive deficit from \(p\) to \(u\), at most
\[
                         N=2M-W=244.
\]
A double attachment with a double attachment as neighbor forms a central pair treated separately below.

We need a discount when a path of order \(q-4\) reaches a branch avoiding its attachment. The path either enters from below with \(g\ge q-5\ge4\), costing at most \(190\) in place of \(F\), or through an end with a lower input of \(g\ge q-6\). For \(q\ge10\) the latter input has \(g\ge4\), giving \(s\le6\le q-4\) at the end. Its entire deficit is then at most
\[
                         190+2(285)-530=230.
\]
Thus the branch bound \(M\) drops by at least \(380\). Even at \(q=9\) the end input has \(g\ge3\), costing at most \(260\) (the peak bill via a \(Y\)), saving at least \(120\) from \(380\). In particular at all orders under the initial weights, the branch bound drops by at least \(120\), and the bound \(N\) for its double attachment, if present, drops by at least \(120\) as well.

## Paying at the remaining vertices

Consider a nonpeak \(u\) with \(g\le q-2\) that is not a double attachment. Count adjacent branches by \(i\le1\), adjacent double attachments by \(j\). Each other equal neighbor costs at most \(J\), and if it is the sole equal neighbor outside these \(i+j\), the edge to it is a bridge and costs zero (an end is impossible).

* If \(i=j=0\), with at least two strictly higher neighbors use \(2(310)\); with no equal neighbors use the special transfer when necessary. For one, two or three equal neighbors the costs are bounded by \(2(310),310+2J,3J\) respectively.
* If \(i=0,j=1\), two lower bills require a prefix of order \(q-3\) through \(u\) from below to supply the double attachment. Hence \(s(u)\le4\), giving \(N+2(190)\). With at most one lower bill use \(N+310+J\) or \(N+2J\). For \(i=0,j=2\), if a lower bill is present, \(s(u)\le4\) since each double attachment gives at most four vertices counting \(u\), and \(g(u)\ge q-3\) bounds all strictly higher continuations. Thus use \(2N+190\) or \(2N+J\). For \(j=3\) use \(3N=W\).
* If \(i=1\), then \(g(u)=q-2\), so \(j\le1\) by the mandatory penultimate vertex for each double attachment. For \(j=0\) with two other equal neighbors use \(M+2J\). With just one other equal neighbor, it suffices to exclude a direct bill via a low meeting a \(Z\) when the branch deficit is positive, since \(M+215\le W\). Such a bill gives \(s(u)\ge q-2\) starting away from the branch. At the branch this implies \(s\ge q-1\), so no end is adjacent (it would have \(s\ge q\) despite lower neighbors), and lower inputs have \(g\le1\). Two bills of at most \(310\) leave no deficit. The required prefix rules out having no other equal neighbor.
* If \(i=j=1\), the bound \(M+N=W\) suffices unless there is a positive lower bill. Then \(s(u)\le4\) by the continuation bounds via the double attachment, branch and higher neighbor. The lower bill is at most \(190\), and a positive one has \(g\le4\), so cannot supply the prefix of order \(q-3\) to \(u\) avoiding the double attachment. This prefix must therefore come via its single branch, forcing order \(q-4\) there. Also the prefix of order \(q-2\) to \(u\) through the double attachment needs order \(q-4\) at one of its two branches. Apply the discount twice to give \(M+N-2(120)+190\le W\).

## The central pair

Two adjacent double attachments have four branches in all. The prefix of order \(q-2\) to each attachment must come through the other, giving a prefix of order \(q-4\) at a branch on each side. For \(q\ge10\) the two discounts suffice:
\[
                   4M-2(380)\le2W.
\]
This proves the intermediate bound in that range.

## Order ten

For \(q=9\) put
\[
 r=410/219,\quad a=50+r,\quad L=430-r,\quad
 A=530+r,\quad H=202+r/5,\quad W=A+H.
\]
Add \(r\) to each initial weight, so the sum is \(960(e-(950/657)n)\). A low now needs \(L\), a cubic has \(a\). Set
\[
 B=(A+a)/3,\quad C=L-a,\quad
 P=(a+B)/2,\quad R=L-2P=C-B.
\]
Bill \(B\) initially via each \(Z\), which pays \(P\) per low. Bill \(L/2-a\) initially via each \(Y\), which pays \(L/2\) per low. The two direct bills are now \(L-P\le310\) and \(L/2\le215\); the two remainders are \(R,R/2\). Use the same qualification and sharing. Thus the maximal peak bill via \(Z\) is \(C\), and via \(Y\) it is
\[
                  E=L/2-a+R/2.
\]
In particular \(194<B<195\), \(376<C<377\), \(252<E<254\), and \(122<\delta=C-E<124\). At \(s\le4\) every bill is at most \(195\); at \(s=5\) a peak bill is at most \((B+C)/2<290\). Nonpeak bills are at most \(2C-B\le570\) overall. The bound \(190\) on an input with \(g\ge4\) is unchanged.

Here are the remaining details verifying the new constants.

* The ordinary cubic payment per low remains at most \(310\) and the ordinary high bill at a low remains \(120\). Keep the row bills and all ordinary cubic bills. On cycles refund \(a\) per vertex. On paths of order eight refund \(a\) only per high incidence at the two ends. On paths of order seven increase every required refund to \(a\); \(7a+570\ge620+4a\) suffices. Thus the isolated peak budget is \(3B-a=A\), and for an isolated pair \(140+2B\le A\).
* The high-degree argument uses the increased \(H\), which covers \(195\), with \(5H=1010+r\). Keep the special transfer \(400\) when the new \(W\) is exceeded. The small-continuation cost for three slots is at most \(585<W\). All other high-degree caps \(310,400,230,60\) are unchanged.
* The share bound \(J=115\) still holds. For an end use \(F=3C-A\), which is greater than \(596\) and less than \(610\). Use \(340\) at \(s\le5\), \(55\) at \(s\le4\). Thus the small-continuation tests use \(3(195),2(340),340+2J\), all below \(W\). Use \(M=2F-W\le488\), \(N=2M-W\le244\). For an order-five prefix at a branch the saving from an end input of \(g\ge3\) is at least \(\delta\), and a direct cubic input of \(g\ge4\) saves at least \(F-190>3\delta\). Thus the two discounts of \(120\) still apply, as \(M,N>120\). At the remaining vertices replace the small-continuation cap of \(190\) by \(195\), using \(N+390,2N+195,M+N-240+195\le W\). A positive lower bill there still requires \(g\le4\).
* For the central pair we claim **three** savings of \(\delta\). On each side some branch has a prefix of order five avoiding its attachment. If any such prefix enters the branch from below it alone saves more than \(3\delta\). Otherwise it uses an end with a lower input of \(g\ge3\). Each distinct such end saves \(\delta\) from its slot bound. These savings add since \(M>2\delta\). If there were only two, one on each side, call them \(x,y\). They are nonadjacent peaks. Every path of order nine to \(x\) must use its branch penultimately, and the two successive attachments before that, by the mandatory prefix arguments. It therefore uses a branch on the opposite side with a prefix of order five, necessarily through \(y\). The reverse requirement holds for \(y\), contradicting the nonadjacent peak test. This proves the claim. Finally
\[
      4M-2W-3\delta=123-\tfrac{657}{10}r=0 .
\]
Thus the two attachments cover the discounted total together. All costs are covered at order ten.

## A third prefix step for all orders at least eleven

We now prove \(293e\ge425n\) for \(q\ge10\), still with no restriction on the graph. Use the parameter definitions of the order-ten section, this time with
\[
      r=-730/293,\qquad B=(A+a)/3,\qquad
      F=3C-A,\quad M=2F-W,\quad N=2M-W .
\]
Then \(480d-1390+r\) totals \(960(e-(425/293)n)\). Use \(\delta=C-E=P\) as before. The key identity is
\[
                      3N-2\delta=W.
\]
We verify the modifications in detail. The following strict upper bounds are rounded outward:
\[
\begin{array}{c|rrrrrrrrrrr}
 &B&C&E&2C-B&L-P&L/2&F&M&N&\delta&H\\\hline
 <&192&385&266&579&313&217&628&526&323&120&202
\end{array}
\]
Also \(A>527, W>729, a>47, H>201, F>627,\delta>119\).

**Lower bills and higher degrees.** Keep the order-ten scheme for \(Z,Y\) and the direct bills. Charge \(120\) at a high neighbor of a low with an ordinary cubic neighbor, leaving at most \(313\) for the cubic. Keep the ordinary cubic bills of \(190\) and row bills of \(140\). A row now has at least seven vertices, so \(7a+700>2L\). For ordinary paths of orders three and four, \(3a+570>626\) suffices. At orders five through \(q-2\), at least three interior bills are available and \(5a+570>626\); when refunds are due \((q-2)a+570>626+4a\). Refund \(a\) on every cycle incidence and every high incidence at a path end with \(g=q-1\) outside rows. A path of order \(q-1\) needs no positive bills and pays at most four such refunds. Isolated peaks and peak pairs use \(3B-a=A\) and \(2B+140<A\).

Every bill at \(s\le q-5\) is at most \(192\), and at \(s=q-4\) a peak pays at most \((C+B)/2<289\) per input. Special transfers become \(412\), enough since \(A+412>3(313)\); their structural proof is unchanged. Degree five has \(5H>1007\). Its \(j=1\) shortfall is below \(245\), and at \(j\ge2\) with special transfers or incoming shortfalls the two bounds become
\[
      412(5-j)+245(j-2)\le1236,\qquad
      313(5-j)+245(j-1)\le1184 .
\]
Thus \(245\) covers every outgoing shortfall. Degree six has more than \(1487\), covering \(6(245)\); at \(j=1\) the shortfall is below \(78\), and for \(j\ge2\) use \(4(313)+2(78)\). At \(d\ge7\) use \(245d\) or \(313(d-1)\), covered already at seven, with increasing slack.

**Unequal shares.** Put \(S=2C-A<243\) and \(Q=A-C\), so \(142<Q<143\). For short peaks outside the exception, start by splitting each deficit equally. We now give a rule allowing up to \(Q\) on one side. Call a nonpeak \(w\) constrained if \(g(w)=q-1\), \(b=1,t=2\), it has an end and a short neighbor, and \(s(w)\ge5\).

For each short neighbor \(x\) of a constrained vertex \(w\), **every** order-\(q\) path to \(x\) has \(w\) penultimately. Indeed if \(w\) occurred earlier, the successor could not be its end, and so the other neighbor \(y\) counted in \(t\) would be a peak by rotation. If \(x,y\) are nonadjacent, a path to one avoiding the other must enter from \(w\) penultimately, with its prefix arriving via the end. This contradicts concatenation with a continuation of order five through \(x\) or \(y\). If adjacent, \(x,w\) and the end have no other exits at degree four except through \(y\), which cannot be a cut vertex. Hence \(y\) has no further equal neighbors, contradicting \(s(w)\ge5\). This also shows that \(w\) cannot have two short neighbors.

Thus \(x\) has at most one constrained neighbor. For such \(x\) with deficit \(d_x\), put \(\min(Q,d_x)\) on its other neighbor and the rest on the constrained one. This fits there since
\[
                         F+S-Q<W.
\]
All other splits remain equal. At peaks with three equal neighbors at most one share occurs, covered by \(Q\). A peak of internal degree four can receive at most one increased share: a short neighbor with its other neighbor a nonpeak must be penultimate on every longest prefix to this peak, by rotation. Hence \(Q+3S/2<A\) suffices.

At a nonpeak with \(g=q-1\) and \(s\le4\), all ends have \(s\le5\le q-5\) and cost at most \(3B-A<49\); three slots at \(192\) suffice. For \(s\ge5\), two short neighbors at \(b=1,t=2\) are excluded by the same argument as in “Branches”. With a single short neighbor the only expensive case involving an end is exactly the constrained case. A lower bill plus a share costs at most \(579+143<W\). Three shares fit, and with \(b\ge2,t\ge1\) there is either just one non-\(t\) slot and a bridge, or only shares. This leaves exactly the original branches with cap \(M\).

**Prefix savings.** An order-\(q-4\) prefix at a branch avoiding its attachment saves at least \(380\) from \(M\), since the replacement slot costs at most \(190\) directly or \(190+2(289)-527=241\) via an end. Thus the corresponding double attachment sends zero, as \(N<380\). Central pairs are covered by \(4M-2(380)<2W\).

An order-\(q-5\) prefix there still saves at least \(\delta\). The direct input has \(g\ge q-6\ge4\), or an end input has \(g\ge q-7\ge3\) and costs at most \(E\). The saving passes in full through a double attachment since \(M,N>\delta\). In particular if a double attachment supplies a prefix of order \(q-3\) at its neighbor, it saves \(\delta\): the path runs through one of its branches at order \(q-5\).

**Remaining nonpeaks.** Keep the counts \(i,j\) above and the bridge rule. With \(i=j=0\) use special transfers as before, or \(2(313),313+2(143),3(143)\) as applicable. With \(i=0,j=1\), two lower bills give at most \(N+2(192)\); with one, a remaining equal edge would be a bridge, so use \(N+313\); otherwise use \(N+2(143)\).

If \(i=0,j=2\), the only extra possible expense is a lower bill. If positive it cannot supply the required prefix of order \(q-3\) at the present vertex, since the lower input would need \(g\ge q-4\ge6\). Hence each double attachment must supply that prefix for the other, and \(2N-2\delta+192<W\) suffices, using \(s\le4\) when a lower neighbor is present. With no positive bill \(2N<W\). For \(j=3\) each needs another to supply the prefix, so at least two supply and \(3N-2\delta=W\).

If \(i=j=1\), the prefix of order \(q-2\) through the double attachment forces order \(q-4\) at one of its branches. The attachment sends zero, so \(M+192<W\) suffices. With \(i=1,j=0\) there must be at least one other equal neighbor. If there are two, they cannot both be short. Indeed adjacency between the two would give \(s\le3\) at the present vertex (strictly higher successors also give at most three vertices counting this vertex), whereas a branch forces \(s\ge4\). Nonadjacency forces a path of order \(q\) to one avoiding the other, with the present vertex penultimate since the branch leads nowhere else. This contradicts \(g=q-2\). Thus \(M+143<W\) suffices.

With just one other equal neighbor it costs zero. A remaining lower bill of at most \(192\) fits. A larger one must be direct, forcing \(s\ge q-3\) starting away from the branch, hence \(s\ge q-2\) at the branch. A direct bill via a low touching a \(Z\) again leaves no branch deficit. In the other direct case the charge is at most \(217\); any end at the branch has \(s\ge q-1\), so all its lower inputs have \(g\le1\) and cost at most \(313\) each. Its deficit is at most \(3(313)-527<579\). Thus use \(2(579)-W+217<W\). This proves the strengthened result.

## Adjacent peaks of internal degree two

Here we verify the exception for all three weight systems. In this section all internal degrees and cycles refer to the graph of the fours. Let \(x\) be short with neighbors \(v,w\), where \(v\) is a peak of internal degree two and \(w\) a nonpeak. Write \(z\) for the other neighbor of \(v\). It too is a nonpeak. Otherwise the nonadjacent peaks \(x,z\) require a path of order \(q\) to one avoiding the other. This forces \(v\) penultimately with entry from below, impossible since \(s(v)\ge4\) via \(x,w\) and a higher vertex.

Rotation forces \(v\) penultimate on every path of order \(q\) to \(x\), since its other neighbor \(z\) is a nonpeak. Similarly \(x\) is penultimate on every such path to \(v\). The latter path ends \(w,x,v\), since \(s(x)\ge5\) precludes entry from below at \(x\) that late. In particular \(g(w)\ge q-2\).

Suppose first that \(w\ne z\). In a path of order \(q\) to \(x\), the required neighbor \(w\) has a successor \(y\) which is a peak by rotation. It differs from \(x,v\), is not an end, and is nonadjacent to \(x\). The path segment from \(w\) through \(y\) to \(x\) and the edge \(xw\) give a cycle. Consider the fourth slot at \(w\), besides \(x,y\) and a strictly higher neighbor. If this slot is lower, higher, an end, a branch or a double attachment, it offers no route from \(w\) to \(x\) or \(y\) in the graph of the fours without returning to \(w\). In the last three cases its edge is a bridge. Apply the avoidance test to \(x,y\). A path to \(x\) avoiding \(y\) is impossible since it would have to use \(w\) penultimately. A path to \(y\) avoiding \(x\) would force \(w\) penultimate and \(g(w)=q-1\). A branch or double attachment there contradicts the prefix bounds at its outside neighbor. A prefix arriving from below or via an end can be extended from \(w\) by \(x,v,z\) and a higher neighbor of \(z\), contradicting its length. Thus the fourth slot is an equal neighbor with no end, branch or double-attachment bill.

Now suppose \(w=z\). The triangle \(w,x,v\) has no exits at \(x,v\). We have \(s(x),s(v)\le2+s(w)\). A path of order \(q\) to \(v\) ending \(w,x,v\) needs a prefix of order \(q-2\) to \(w\) avoiding both peaks. A third equal neighbor at \(w\) cannot be an end, since that would give \(g(w)=q-1\), terminal higher successors and \(s(x)\le4\). Nor can it be a branch, which gives at most \(q-4\) vertices before \(w\). If the prefix instead arrives from below, that lower neighbor has \(g\ge q-3\) and costs zero or less. Indeed \(g(w)\le q-2\) in this case, since otherwise again \(s(x)\le4\). For a third neighbor that is a double attachment the longest continuation starting at \(w\) has at most four vertices, since it can pass through that attachment and a branch to an end or a terminal higher vertex, and the strictly higher successors at \(w\) give at most three vertices counting \(w\). Thus \(s(x),s(v)\le6\) in this last case.

In particular all exceptional recipients lie on cycles, have no adjacent ends, and are neither branches nor double attachments. None is constrained. A peak neighbor of internal degree one is impossible here by the cycle or by the above exclusion of an end. Apart from the triangle with a double attachment, at most three full short-peak deficits have to be paid. For the initial and order-ten weights \(3(230)\le732\le W\), and even the triangle with a double attachment costs at most \(2(230)+244\). For the final weights \(3S=213120/293<W=213600/293\). In the triangle with a double attachment use \(6\le q-4\), so the two peak deficits sum to at most \(2(2\cdot289-527)=102\). Adding \(N<323\) still leaves a surplus. This proves that the exceptional payments stop at their recipients.

## Scope and obstruction

The bounds are for unrestricted ready graphs and use [R] only for the statement about the limit. No sharpness for any order is claimed. For comparison [T] gives \(139/96\) at order ten and tends to \(60/41\) as the order grows.

The initial two-level accounting at three double attachments is tight on the degree-four tree in [T] at diameter six. The improved bound at \(q\ge10\) uses the fact that at least two of the three attachments must supply prefixes. The remaining numerical obstruction is the equality \(3N-2\delta=W\), allowing two supplying ends with lower inputs of prefix length three when \(q=10\). At \(q=9\) the analogous obstruction is the shorter central pair with three supplying ends. These are limitations of the estimates, without an assertion of simultaneous realizability. At \(q\ge11\) the required lower inputs at the three-attachment center already have prefix length at least four. Improving the bound there would also require revisiting the near-tight share inequality \(F+S-Q<W\) and the payments at degrees five and six. The present bounds do not converge to \(60/41\).

The optional check `python3 -B -O depth.py` verifies the arithmetic for all three weight choices with rational numbers. It does not test structural claims.

## Sources

* [L] [A lower bound of 10/7 for all orders at least nine](LOWER.md), structural, row-end and qualification lemmas.
* [B] [Conservation at degree four](STRONG.md), the charging scheme and first branch analysis.
* [R] [A reduction to repeatable graphs](../PROOF.md), main theorem identifying the limit.
* [T] [Trees with equal leaf depths](PROOF.md), comparison construction.
