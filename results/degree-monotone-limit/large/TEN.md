# The exact limit at order ten

For degree-monotone path saturation as in [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12), we have
\[
             \lim_{n\to\infty}\frac{h(n,10)}n=\frac{9710}{6707}.
\]
For the upper bound see [A block of density 9710/6707](TEN-BLOCK.md). By [the repeatable graph reduction](../PROOF.md) it remains to prove \(6707e\ge9710n\) for every finite ready saturated graph. We use [L](LOWER.md) and [D](DEPTH.md), specifying which structural arguments are reused. All references to [D] below use its initial system at \(q=9\), before its adjustments of the weights.

Increasing paths are simple and use nondecreasing ambient degrees. There is no such path on ten vertices. Insertion of any missing edge, raising the degrees of both endpoints, gives one. Raising the label at just one vertex must give either such a path or a path of order nine ending at that vertex. Write \(g,s\) for the maximum orders of increasing paths ending and starting at a vertex. At an edge from a strictly lower vertex \(u\) to \(v\), we have \(g(u)+s(v)\le9\).

## Ingredients and weights

We recall [L], “Path constraints” and “Cubic components and rows”.

* A peak has no strictly higher neighbor, has \(g=9\), and every nine-vertex path to it uses every equal neighbor. For nonadjacent peaks of the same degree there is a nine-vertex path to one avoiding the other. A vertex \(v\) with a unique strictly higher neighbor \(u\) has \(d(u)=d(v)+1\) and a prefix of order eight at \(u\) avoiding \(v\). This prefix can also avoid any specified peak other than \(u\) of \(u\)'s degree, by (1) of [L].
* Lows have degree two, the minimum. They form pairs and isolated vertices. Whole cubic components may be set aside since their density is \(3/2\). Otherwise cubic vertices induce paths and cycles of order at most eight. Every cubic vertex has a high neighbor (degree at least four). A **row** has six cubic vertices with a paired low at each end, and each cubic has exactly one high neighbor. All paired lows occur at such ends. A row has prefix orders \(8,7,6,6,7,8\). Other cubic paths can have one isolated low per end, including up to two for a singleton, and no low at order eight. An isolated low must have a cubic neighbor.
* At degree four, a peak with no high neighbor and an incident row end has another input of prefix order eight by [L], “Degree-four peaks”. For the bridge, rotation and non-cut assertions about peaks use [D], “Structural inputs”.

Give each vertex weight \(480d-1390+r\) with \(r=1130/6707\). These sum to \(960(e-(9710/6707)n)\). Put
\[
 L=430-r,\quad a=50+r,\quad A=530+r,\quad H=202+r/5,\quad W=A+H .
\]
A low needs \(L\), a cubic has \(a\), a four has \(A\), and a five has \(5H\). Use the following constants for the bills at high vertices:
\[
 \begin{aligned}
 C&=L-a,& B&=(4a+5A/2+W/3-L)/5,&P&=(a+B)/2,\\
 E&=L-P-a=C-P,& h&=B-A/2,& G&=A+a-2B,\\
 D&=A+W/3-2B,& T&=3B-A.
 \end{aligned}
\]
Here a refund is a negative bill. For orientation,
\[
 268<B<269,\quad 379<C<380,\quad 220<E<221,\quad
 2<h<3,\quad44<G<45,\quad238<D<239,\quad274<T<275.
\]
The key change is that each short cubic support can pay \(P\) at **both** of its lows, even at a peak with no long continuation. This reduces the cost of every length-three supplier to \(E\). The three different prices at the row vertices pay for this change.

## Cubic assignments

Let \(Z\) be a cubic singleton with two lows, and \(Y\) a vertex of a two-vertex cubic path having one low at each end. Their unique high neighbors are fours with \(g\ge8\).

Bill \(B\) for each \(Z\), so it pays \(P\) per low. A \(Y\) pays \(L-P\) when its low meets a \(Z\), and \(L/2\) otherwise, billing at most \(E\). Thus lows between \(Z,Y\) or two \(Y\)'s are paid. At a low between a high vertex and \(Z\) or \(Y\), bill the high vertex directly \(L-P\) or \(L/2\), respectively. These require \(s\ge7\) or \(s\ge6\), by [L], “Costs at high vertices”.

Between two \(Z\)'s there remains \(L-2P=C-B\). Share it equally among the distinct high neighbors of the two \(Z\)'s with \(s\ge6\), using one incidence per share. By [L], same section, there is at least one qualifier and a sole qualifier cannot be a peak. Thus a peak can pay at most \(B+2(C-B)/2=C\) via a \(Z\); at nonpeaks the cap is \(2C-B<492\). If \(s\le5\) the cap is just \(B\).

For an isolated low involving an ordinary cubic path, let the ordinary cubic pay the balance, splitting equally if both are ordinary. If the other neighbor is high, bill that neighbor 120 and the ordinary cubic \(L-120\). Each ordinary cubic payment is at most 310.

Use these remaining rules.

1. On a row bill \(-h,G,D,D,G,-h\) from its six vertices in order. This pays exactly \(2L=6a+2(G+D-h)\) for its two paired low vertices. On cycles refund \(a\) per vertex.
2. On ordinary paths of orders one to four bill 190 at each high incidence except at an end with \(g=5\) and two high neighbors, where the bill is zero. At orders one and two there is at most one low and at least two high incidences. At orders three and four there are at least three billed incidences if there are two lows, and at least three even in the exceptional case (an order-four path with a low at the opposite end).
3. On ordinary paths of orders five through eight bill 190 per interior vertex with \(g\le6\), zero at the other interiors. Bill zero at the ends with the following exceptions. At \(g=8\) refund 275 per high incidence at an end with two high neighbors and 55 at an end with one. At \(g=7\) refund 6 per high incidence at an end with two high neighbors.

For rule 3, orders five and six have at least three billed interiors and require at most \(620+4\cdot6\), with \(5a+570\) available. At order seven there are at least three billed interiors. With two lows use \(7a+570>620+2\cdot55\); with one, only the opposite end needs the large refunds, and \(7a+570>310+2\cdot275\). With no lows only refunds of 6 are possible. At order eight the four middle interiors are billed, and \(8a+760>4\cdot275\).

Consequently the following bounds hold per lower neighbor.

* If the high vertex has degree at least five or \(g\le7\), bills other than the two direct cases are at most 190, and an input of \(g\ge5\) costs at most zero. Indeed all positively billed cubic interiors, row vertices, \(Z,Y\) and ends with just one high neighbor have a unique high neighbor, a four with \(g\ge8\).
* At every high vertex with \(s\le5\) the bound is \(B\). The only bills above \(D\) in this range are \(Z\) bills. An input with \(g\ge3\) costs at most \(E\) if \(s\ge4\), and one with \(g\ge4\) costs at most 190 there, since a \(D\) bill requires \(s\le3\). Inputs with \(g=6,7\) always cost at most \(D,G\), respectively.

## Higher degrees and isolated peaks

Retain the higher-degree transfers of [D], “Funding from degree five and above”. A degree-four nonpeak receives at least \(H\) per strictly higher neighbor, hence has at least \(W\). Increase the transfer to 400 when its only high neighbor is strictly higher and its lower costs exceed \(W\). To check applicability in this special case, if the four has \(g=8\) and no equal neighbors, its strictly higher neighbor is terminal and \(s=2\). An input from below has \(g=7\), so the three bills total at most \(G+2B<W\). Otherwise \(g\le7\), and exceeding \(W\) requires a direct bill and \(s\ge6\). This is exactly the special case in [D]. The two direct bills are at most 310 and 215, and at degree at least five other lower bills are at most \(190<H\). Thus the five still has \(5H\) for five ordinary transfers, and the bounds \(400,230,60\) for special transfers and shortfalls at degrees five and six are unchanged: in [D]'s estimates a 310 bound covers the new \(H\) wherever direct charges are possible, and a 230 bound covers it at degree six and higher.

In the rest of the proof internal degree refers to the graph of the fours. An **isolated peak** of internal degree zero needs a cubic input of \(g=8\).

* If a row end occurs, there are at least two inputs with \(g=8\). Both refund at least \(h\), giving \(2B-2h=A\).
* An input of \(g=8\) with two high neighbors refunds 275, and \(3B-275<A\).
* Otherwise an input of \(g=8\) refunds at least \(a\) and has a unique high neighbor. By (1) of [L], that peak has a prefix of order eight avoiding this input. Thus another input has \(g\ge7\) and costs at most \(G\). Now \(2B+G-a=A\).

A peak adjacent to just one equal neighbor, also a peak, belongs to an isolated pair by the bridge property. Each vertex of the pair needs an input of \(g=7\) to supply the other, and no longer input is possible. If that cubic has two high neighbors it refunds 6, so \(2B-6<A\). Otherwise (1) of [L] gives an eight-vertex prefix to this peak avoiding the cubic and the other peak. It needs another \(g=7\) input. Then \(B+2G<A\).

## Small deficits at peaks of internal degree two

An **end** is a peak with just one equal neighbor, a nonpeak. Pass its positive deficit to that neighbor. It is at most \(F=3C-A<610\), reduced to \(T<275\) for \(s\le5\).

First settle the new case of a peak \(x\) with two equal neighbors \(v,w\), positive deficit and \(s(x)\le4\). Its two lower inputs must be \(Z\)'s, since \(B+D<A\). Its deficit is at most \(2h<6\).

The neighbors \(v,w\) are adjacent. Otherwise a shortest path between them avoiding \(x\) exists by the non-cut property, and has exactly two edges by \(s(x)\le4\). Traversing the four-cycle from \(x\) in either direction shows that \(v,w\) are peaks. But an order-nine path to one avoiding the other must use \(x\) penultimately, with only a \(Z\) entrance, impossible.

In the triangle \(x,v,w\), any further equal neighbor \(z\) of \(v\) must be a peak with no equal neighbors beyond \(v,w\), by the path \(x,w,v,z\). If also adjacent to \(w\), the four-cycle \(x,v,z,w,x\) in both directions makes \(v,w\) peaks with no exits either. A path of order nine to one of \(x,z\) avoiding the other could then have only three fours and at most five lower vertices, since \(s(v),s(w)\ge4\) and both target peaks must use \(v,w\). This is impossible. Hence any such \(z\) is an end and \(v\) is a nonpeak. The same holds interchanging \(v,w\).

If the triangle consists entirely of peaks, it is a whole component. At least one vertex has a lower input with \(g=6\) to start an order-nine path, so its surplus is at least \(A-B-D>2(2h)\), enough to settle all deficits. Otherwise each nonpeak in the triangle has at least one strictly higher neighbor, terminal by \(s(x)\le4\). It has only one remaining slot, which can be lower, higher or an end. Its own continuation has at most four vertices, so the slot costs at most 275. Any other peak in the triangle has \(s\le4\) as well. Pay the at most two deficits in full from one of the nonpeaks, using \(275+2(2h)<W\). This settles the triangle, with no other equal-neighbor obligation at its nonpeaks beyond the ends just covered.

## Remaining peaks and nonpeaks

Call a peak of internal degree two with a positive deficit and \(s\ge5\) **short**, as in the original argument in [D]. The entire section “Sharing peak deficits” after the isolated cases applies to these peaks: its structural arguments use \(s\ge5\), and its numerical bounds use only the peak cap 380, half-deficit bound \(J=115\), and \(A\ge530\). Thus half the deficit is sent to each neighbor, with the full transfer to a nonpeak when the other neighbor is a peak of internal degree two. Internal degrees three and four are covered, and the exceptional full payments fit by [D], “Adjacent peaks of internal degree two”, using \(W\ge732\) and the double-attachment bound of at most 244 proved below. A small-deficit triangle just settled has no such short neighbor and is disjoint from these payments.

For a nonpeak \(w\) put \(b\ge1\) equal to its number of strictly higher neighbors, and \(t\) its number of equal neighbors other than ends. An adjacent end forces \(g(w)=8\). Suppose \(g(w)=8\), so strictly higher neighbors are terminal.

**The case \(t=0\).** Then \(s(w)=2\). Every slot other than the \(b\) higher neighbors costs at most 275, since each end has \(s\le3\). Thus \(b\ge2\) is covered. If a lower input of \(g=7\) occurs, \(G+2\cdot275<W\) suffices. Otherwise every eight-vertex path to \(w\) enters through an end with a lower input of \(g=6\). Call such an end supplying. Each supplying end needs another one for its nine-vertex path through \(w\). Exactly two cannot suffice: they are nonadjacent peaks each needing the other, contrary to avoidance. Since an eight-vertex path exists, there are three supplying ends. Each costs at most \(D+2B-A\), and
\[
                          3(D+2B-A)=W .
\]

**Branches.** For \(t\ge1\) use [D], “Branches”. When \(s(w)\le4\) the slot cap for an end or lower neighbor is 275 in place of 325, giving \(2\cdot275\) or \(275+2J\). Otherwise an individual slot costs at most \(F\), since even a nonpeak \(Z\) bill is less than 492. The tests \(3J,F+J\le W\) and the exclusion with two short neighbors at \(b=1,t=2\) are unchanged. The only possible remaining deficit occurs when \(b=t=1,\ s(w)\ge5\). Such a vertex is a branch with attachment \(p\), its non-end equal neighbor. The edge is a bridge, \(g(p)=7,\ s(p)\ge4\), and \(p\) needs a prefix of order seven avoiding the branch. A prefix to the branch avoiding \(p\) has order at most five. Pass at most \(M=2F-W\) to \(p\).

By [D], “The second level”, an attachment has at most two branches. With two it is a double attachment and its one remaining equal neighbor \(u\) is a nonpeak with \(6\le g(u)\le7\). Every order-seven prefix at \(u\) arrives through this double attachment. Unless \(u\) too is a double attachment, pass at most \(N=2M-W\) to \(u\). Here \(485<M<486\), \(238<N<239\).

An order-five prefix to a branch avoiding its attachment saves at least \(P=C-E\) from \(M\). Direct entry from below costs at most 190 in place of \(F\), since it requires \(g\ge4\) and \(s(w)\ge5\). This saves more than \(2P\). Entry via an end requires \(g\ge3\) at its lower input. That end has \(s\ge6\) by continuing through the branch away from the end, so the input costs at most \(E\). The end thus saves at least \(P\) from \(F\). The discounts are valid after taking positive parts since \(M>2P\), and one such discount passes through a double attachment since \(N>P\).
**Other nonpeaks.** At a four with \(g\le7\) all non-direct lower costs are at most 190, and a positive lower cost still requires an input of \(g\le4\). In particular when \(s\le4\) the old cap of 190 applies here, even though it does not apply at a four with \(g\ge8\). Thus [D], “Paying at the remaining vertices” holds unchanged with its original bounds \(M\le488,N\le244,J=115\), the direct bills bounded by 310 and 215, and the two discounts there at least \(120<P\). In detail, for numbers \(i,j\) of adjacent branches and double attachments the cases there use at most the following amounts in addition to the special transfer provision:
\[
\begin{array}{c|l}
(i,j)&\text{upper bounds}\\ \hline
(0,0)&620,\ 310+2J,\ 3J\\
(0,1)&N+380,\ N+310+J,\ N+2J\\
(0,2)&2N+190,\ 2N+J\\
(0,3)&3N\\
(1,0)& M+2J,\ M+215\\
(1,1)& M+N,\ M+N-240+190 .
\end{array}
\]
They are all at most \(W\). In the \(i=1,j=0\) test, the direct \(Z\) case still forces \(s\ge7\) away from the branch, hence no end there and no branch deficit. In the \(i=j=1\) test a positive lower input cannot supply the length-six prefix at the present vertex, so the two discounts are still forced.

## The central edge

For adjacent double attachments their four branches in total must save \(4M-2W\). Each side needs at least one order-five prefix to a branch avoiding its attachment, by taking the required order-seven prefix to the opposite attachment. If there is a direct such entry on one side, it saves at least \(2P\), and the other side saves at least \(P\).

Otherwise there must be three distinct supplying ends. Indeed, if there were just one on each side, every order-nine path to either would require the other. It arrives via its branch, then tracing backwards via its attachment, the opposite attachment, a branch on that opposite side, and hence the unique supplying end there. This contradicts the nonadjacent peak condition. These discounts add, since a branch has at most two ends and \(M>2P\). They need not pass through individual double attachments since the pair is paid together. The defining identity is
\[
                        4M-2W=3P .
\]
This pays the last deficit. Every vertex is accounted for, proving the lower bound and hence the stated limit.
