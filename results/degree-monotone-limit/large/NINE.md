# The order-nine bound by three entrances and sharing between neighboring peaks

**Claim.** Every ready saturated graph at order nine satisfies \(316e\ge455n\). In particular
\[
                      \lim_{n\to\infty} h(n,9)/n=455/316
\]
by the ready-component theorem [R] and the matching trees [T]. Here \(h\) is the minimum number of edges in a saturated graph. This concerns the unrestricted problem, with no acyclicity assumption.

Graphs are finite, simple and undirected. Increasing paths are simple with nondecreasing ambient degrees. Saturation means there is no increasing path on nine vertices, but inserting any missing edge creates one with the new degrees. Readiness means raising just the label of any one vertex by one produces an increasing path on eight vertices ending there or one on nine vertices anywhere.

For [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12), this proof replaces the discharging in [B], retaining its branch decomposition, high-degree transfers and several local peak arguments. The two changes needed at the tightest vertices are to count **entrance ends** separately even on the same branch, and to cover a possible deficit of two along a cycle. We also change how a mixed low is paid.

## Structural inputs

Write \(g(v),s(v)\) for maximum orders of increasing paths ending and starting at \(v\), before any changes. Thus \(g(u)+s(v)\le8\) on an edge with \(d(u)<d(v)\), since degree ranges separate. A peak has no strictly higher neighbor. We use [L], “Path constraints”, “Cubic components and rows”, “Costs at high vertices” and the row-end observation in “Degree-four peaks”, as in [B]. Here are the precise inputs.

* A peak has \(g=8\), and every such prefix contains every equal neighbor of the endpoint, since an omitted one could be appended. For any two nonadjacent peaks of the same degree one has such a prefix avoiding the other. Indeed their inserted edge must be used last, and the preceding path works under the old labels. If a vertex has exactly one strictly higher neighbor, that neighbor is one degree higher with \(g\ge7\).
* The minimum degree is two. Lows (degree two) induce isolated vertices and pairs. Whole cubic components already have density \(3/2\) and can be set aside. The other cubic vertices induce paths and cycles with a high neighbor (degree at least four) at every vertex. Paired lows each meet a cubic path end. Such paths, called rows, have five vertices, a paired low at each end and a unique degree-four neighbor at every position. All other cubic paths and cycles have order at most seven, with no low entrance at equality. Apart from rows, low neighbors are isolated lows, at most one per end, except a singleton can have two. Cycles have none.
* An isolated low has a cubic neighbor. Write \(Z\) for cubic singletons with two low neighbors, \(Y\) for the vertices of cubic paths of order two with a low at each end. Each has a unique high neighbor \(U\) of degree four with \(g\ge7\). The partner of \(y\in Y\) is \(\bar y\). The values of \(g\) at \(Z,Y\) are two and three respectively.
* A degree-four vertex without high neighbors adjacent to a row end has a second cubic input of \(g=7\). This is the row-end test of [L], by inserting the edge between the low at the opposite end and the given end.

## Lower charges

Assign \(158d-455\) to each vertex, summing to \(316e-455n\). In degrees two through six the weights are
\[
                       -139,\quad19,\quad177,\quad335,\quad493 .
\]
A bill or charge to a vertex is an amount it pays, possibly through an intervening vertex. A refund is a negative bill. Decimal numbers below are exact.

Each \(Z\) bills its high neighbor 63 and contributes 41 to each of its lows. Each \(Y\) bills 50.5 and contributes 69.5 to its low. A low between two \(Y\)'s is covered. For a low between \(Z\) or \(Y\) and a high vertex, bill the latter 98 or 69.5 respectively. These are called direct charges and require \(s\ge6\) or \(s\ge5\) at that vertex.

For a low between two \(Z\)'s, split the remaining 57 equally among distinct qualifying high neighbors, using one qualifying incidence for each share. A high neighbor qualifies at \(s\ge5\). For a low between \(z\in Z\) and \(y\in Y\) the remainder is 28.5 and the thresholds at \(U(z),U(y),U(\bar y)\) are respectively \(4,5,4\).

In each case some vertex qualifies and a sole qualifying vertex cannot be a peak, by [L]. In brief, after raising the low a new path must enter it from a cubic and can have at most two earlier vertices via a \(Z\), three via a \(Y\). Counting onward to the first high vertex gives these thresholds and the direct ones. Inserting the edge from the low to a sole qualifying peak cannot work. The raised peak would be terminal, the new edge gives too short a path, and a continuation beginning at a different high vertex still works on undoing the peak raise.

Pay the mixed remainder as follows.

1. If \(U(z)\) does not qualify, divide 28.5 equally among the distinct qualifying high vertices via the two \(Y\)'s, one qualifying incidence per share.
2. If \(U(z)\) qualifies and is a nonpeak, charge it all 28.5 through \(z\).
3. If \(U(z)\) qualifies and is a peak, charge 12 through \(z\), 6.25 through each partner of the cubic pair, and another 4 through one qualifying \(Y\) incidence with high vertex different from \(U(z)\). Such an incidence exists by the sole-qualifier rule. The two 6.25 payments require no qualification.

This works even when high neighbors coincide, since the accounting is per incidence. Each \(Y\) incidence at a peak now costs at most \(50.5+2(14.25)=79\), and at \(s\le3\) at most \(50.5+2(6.25)=63\). Each \(Z\) incidence at a peak costs at most \(63+2(28.5)=120\), and at \(s=4\) at most \(63+2(12)=87\).

An ordinary cubic is outside \(Z,Y\). For any remaining isolated low let an ordinary cubic pay the balance, splitting equally if both neighbors are ordinary cubics. With a high neighbor charge the latter 41 and the ordinary cubic 98. Each ordinary cubic pays at most 98 per low.

* Bill 11 at each row end, 51 at each position next to an end and 60 in the middle. Then \(5(19)+2(11)+2(51)+60=279\ge278\), enough for half the cost of the pair incident at each end, even if the same pair meets both ends.
* On a cycle or a nonrow path of order seven refund 12 per high incidence. A cycle has one such incidence per vertex, a path at most nine in total.
* For remaining ordinary paths of order at most three bill 50 per high incidence. At order one or two there is at most one low and at least two high incidences. At order three \(3(19+50)\ge196\). At order four bill 60 through each internal vertex, giving \(4(19)+120=196\). At orders five and six bill 50 through each internal vertex. At order six refund 12 per high incidence at an end of \(g=7\). Even \(6(19)+4(50)-4(12)\ge196\).

Thus the bounds per lower slot (one lower neighbor) are
\[
\begin{array}{c|rr}
&\text{peak}&\text{nonpeak}\\\hline
s\le3&63&63\\
s=4&87&120\\
s\ge5&120&177
\end{array}
\]
Here at a nonpeak a \(Z\) can add twice 57, or twice 28.5 when \(s=4\), and a \(Y\) twice 28.5. We will also use the following refinements.

* At a peak an input of \(g\ge3\) costs at most 79. At either type \(g\ge4\) costs at most 60, \(g=6\) costs at most 51, and \(g=7\) refunds 12 unless a row end. Indeed the row values of \(g\) are \(7,6,5,6,7\). Other positive bills through cubic inputs of \(g\ge5\) use internal positions of paths and hence a unique high neighbor.
* At a vertex of degree at least five or of \(g\le6\), apart from direct charges, positive charges cost at most 60 and have lower input \(g\le4\). This follows from the unique higher neighbor property, also excluding \(Z,Y\) there.

## Transfers from above

Every vertex of degree at least five sends 67 to each degree-four neighbor. Increase this to 117 if that neighbor has just one high neighbor and lower costs exceeding \(W=177+67=244\). Call the recipient special. It has a strictly higher neighbor, so \(g\le7\). If \(g=7\) then \(s\le2\) and three slots cost at most 189. Thus \(g\le6\), it needs a direct charge, \(s\ge5\), and \(177+117=3(98)\) suffices.

As in [B], its unique higher neighbor has degree five and \(g\ge7\) and cannot be a peak. Otherwise insert the edge from a directly charged low to this peak. The raised peak could only occur last. The new edge gives too short a path, and entering the raised low gives at most four vertices through it, followed by at most the special vertex and the peak. The degree-five neighbor thus has a higher neighbor, and also an equal neighbor since it has \(s\ge4\) and strictly higher successors are terminal.

At degree five let \(j\) count neighbors of degree at least five.

* If \(j=0\), \(5(67)=335\) suffices as there are no direct charges or special transfers.
* If \(j=1\), there is no special transfer. Send any deficit, at most \(4(98)-335=57\), to the sole neighbor so counted. A sender needs a direct charge and has \(s\ge5\). If the recipient has degree five, the sender is a peak and the recipient must have a higher neighbor. Otherwise an eight-vertex prefix to the recipient uses the sender penultimately and no other degree-five vertex. By the peak condition the recipient has no other equal neighbor, giving \(s=2\) at the sender.
* If \(j\ge2\) without special transfers or incoming deficits from equals, \(3(98)\) suffices. Otherwise a higher neighbor exists and the cost is at most \(117(5-j)+57(j-1)\le408\). Send any excess above 335, at most 73, to one higher neighbor.

At degree \(d\ge6\) each slot costs at most 73 except for direct charges. Without a direct charge \(73d\le158d-455\). With one, an increasing successor takes no transfer and \(98(d-1)\le158d-455\).

## Degree-four peaks

Neighbor counts in this section refer to the graph induced by degree four. A peak incident with a bridge has only that one neighbor, since all its neighbors lie in a single segment of a prefix before reaching it. An isolated peak needs an input of \(g=7\). It pays at most \(3(63)-12=177\) unless this is a row end, when the second such input gives at most \(2(11)+2(63)\). Adjacent peaks with one of internal degree one form a pair by the bridge property. Each needs an input of \(g=6\) to supply the other and pays at most \(51+2(63)=177\).

A peak with sole neighbor a nonpeak is an **end**. Pass its positive deficit to that neighbor. For \(s\le3,s=4,s\ge5\) these bills are at most \(12,84,F=183\) respectively. A bill over 177 forces all three lower neighbors to have \(g\le2\), since \(79+2(120)-177=142\).

A peak with two neighbors and positive deficit is called **short**. It has \(s\ge5\), all lower inputs have \(g\le3\) by concatenation, and the deficit is at most \(S=63\). More generally, whenever a two-neighbor peak has \(s\ge5\) and both neighbors are peaks, they are adjacent and each has at least three neighbors. Indeed if nonadjacent, an eight-vertex prefix to one avoiding the other would have to use the middle peak penultimately with at most three vertices before it. If adjacent but one has just two neighbors, the prefix to the other needs both vertices of this triangle which meet the rest only through the endpoint. The endpoint thus has no further neighbor and the middle peak has \(s\le3\).

Distribute each short deficit as follows, truncating the indicated payments to avoid overpayment.

* With two nonpeak neighbors split equally. With one nonpeak charge it everything, except that if the peak neighbor has at least three neighbors, first take up to 6 from that peak, leaving at most 57.
* With both neighbors peaks, normally split equally. If a neighbor of internal degree three is incident to two short peaks of this last type, the two have the same other neighbor by the triangle property (each needs a common adjacent peak of internal degree at least three). That other neighbor has internal degree four, since otherwise these four vertices form a whole component and the shorts have \(s\le4\). Take up to 23 from the degree-three neighbor for each, leaving at most 40 apiece to the other.

A peak of internal degree three has at least \(177-120=57\) available. It sees at most two of the last type, since each needs another neighbor of internal degree at least three. With two it pays at most 46 and the third neighbor is not short. With at most one it pays at most \(\max(3(6),31.5+2(6))\). A peak of internal degree four pays at most \(4(40)\le177\).

## Degree-four nonpeaks with \(g=7\)

At a nonpeak \(w\), write \(b\ge1\) for the number of higher neighbors and \(t\) for the number of degree-four neighbors other than ends. The budget is at least \(177+67b\). All other slots are ends or lower neighbors. An adjacent end forces \(g(w)=7\), by its own eight-vertex prefix, and has \(s\le1+s(w)\).

Suppose \(g(w)=7\), so all higher successors are terminal. If \(s(w)\le2\), the cost is at most \(3(63)\). If \(s(w)=3\), then \(t\ge1\), giving at most \(2(84)+63=231\). Henceforth let \(s(w)\ge4\), again with \(t\ge1\). Each slot counted by \(t\) costs at most 63 and each remaining non-higher slot at most 183. Thus \(b\ge2\) or \(t=3\) is covered by \(183+63\le311\) or \(3(63)\le244\), respectively.

Consider \(b=1,t=2\). When both neighbors counted by \(t\) are peaks and are nonadjacent, the peak test gives an eight-vertex prefix to one avoiding the other. It contains \(w\) penultimately, since with the other excluded the only possible onward route from \(w\) to the endpoint is the edge itself. Thus a seven-vertex prefix to \(w\) comes through its remaining slot. A lower input there costs at most 51, and an end there must receive a lower input of \(g\ge5\), hence has \(s\le3\) and costs at most 12. This gives at most \(51+2(63)\). With adjacent peaks there is nothing to pay them unless one is short. In that case the other must have at least three neighbors, since otherwise \(s(w)\le3\). Hence the cost is at most \(183+57\).

If one or both of the two neighbors are nonpeaks, at most one short bill occurs. A lower slot costs at most 177, so the only possible excess above 244 is at most two, and requires the following configuration. The degree-four neighbors of \(w\) are an end billed over 177, a short peak \(x\) whose other neighbor is a two-neighbor peak, and a nonpeak \(y\).
Indeed a second nonpeak at \(x\) would halve its bill, and a larger peak there would leave at most 57. Call every \(w\) in this configuration **exceptional**, whether or not it actually needs the two units. Reserve the excess for the last section.

### Branches

The remaining case \(b=t=1,\ s(w)\ge4,\ g(w)=7\) is a **branch**. Write \(p\) for its sole neighbor counted by \(t\), its attachment. The edge \(wp\) is a bridge of the degree-four graph, so \(p\) is a nonpeak, since a peak there would be an end. A prefix to \(w\) avoiding \(p\) has order at most five. Indeed a continuation of order four from \(w\) must go through \(p\) and cannot visit an adjacent end of \(w\), so the two paths concatenate. Thus every seven-vertex prefix to \(w\) comes through \(p\) penultimately. We have \(g(p)=6\), since a seven-vertex prefix to \(p\) avoiding \(w\) could be extended by \(w\) and a higher neighbor, while one using \(w\) would need six vertices to \(w\) avoiding \(p\). No charge enters the branch from \(p\). Pass its positive deficit to \(p\), at most
\[
                           M=2(183)-244=122 .
\]

## Attachments and all nonpeaks with \(g\le6\)

Let \(p\) be such a vertex, using \(b,t\) now for \(p\). No ends occur, lower costs are at most 98, and each slot counted by \(t\) costs at most 63 except an incoming branch. When all but one of the degree-four neighbors are branches, the remaining one cannot be short since its edge is a bridge. This includes \(t=1\) without a branch.

For each branch at \(p\) there must be a six-vertex prefix to \(p\) avoiding that branch, as just proved. Suppose all degree-four neighbors are branches, at least two, and no lower neighbor of \(p\) has \(g\ge5\). Each such prefix passes through a different branch from the one avoided, with a five-vertex prefix there avoiding \(p\). Its **entrance** is either a lower input of \(g\ge4\) to that branch or an end there with some lower input of \(g\ge3\).

**Three-entrance lemma.** Either a branch has a lower entrance, or there are at least three distinct entrance ends. In the first case the total bill from the branches is at most \(M(t-1)\). In the second it is at most \(Mt-123\).

Indeed in the absence of lower entrances at least two branches must have entrance ends. If there were just two such ends \(x_1,x_2\), on distinct branches \(w_1,w_2\), any eight-vertex prefix to \(x_1\) would use \(w_1\) penultimately. Its six-vertex prefix to \(p\) avoids \(w_1\), so must pass through \(x_2\). Interchanging indices contradicts the nonadjacent peak test. A lower entrance costs at most 60 in place of 183, clearing that branch's deficit. Each entrance end costs at most \(79+2(120)-177=142\), saving 41. The savings add for two ends at the same branch since \(2(41)\le122\). This proves the lemma.

If \(b\ge2\), then two slots cost at most \(2(122)=244\le311\). Otherwise \(b=1\), with budget 244 and the special transfer rule for \(t=0\).

* At \(t=1\) two lower charges cost at most 196. If a branch occurs, one lower input must have \(g\ge5\), hence costs at most zero. The total is then at most \(122+98\).
* At \(t=2\) with zero or one branch the bounds are \(2(63)+98\) and \(122+98\). With two and a lower input of \(g\ge5\), the bound is \(2(122)\). Otherwise the lemma gives at most \(\max(122,244-123)+98=220\).
* At \(t=3\) with zero, two or three branches the bounds are \(3(63),2(122),\max(244,366-123)\), respectively.
* At \(t=3\) with one branch only two short peaks together could cause trouble, since \(122+63\le244\). They must be adjacent. Otherwise the nonadjacent peak test on them forces a seven-vertex prefix to \(p\), as the branch leads nowhere else at degree four. When adjacent, the six-vertex prefix to \(p\) avoiding the branch must enter through the triangle, using at most three degree-four vertices. Some short peak thus has a lower input of \(g\ge3\). Its deficit is at most \(79+120-177=22\), giving at most \(122+63+22\).

## The two-unit excess

Take an exceptional \(w\) and its nonpeak neighbor \(y\) as above. The edge \(wx\) to the short peak lies on a cycle in the degree-four graph by the bridge property, and that cycle must also use \(wy\). Its length is at most five. In fact \(w\)'s end has a lower neighbor of \(g\ge2\), since a bill over 177 requires a lower slot costing more than 118 and only a \(Z\) can do this. Prepend those two vertices and the end to a traversal of the cycle starting at \(w\), without repeating \(w\).

We claim \(y\) cannot itself be exceptional. Otherwise its sole nonpeak neighbor is \(w\). On the cycle segment from \(w\) to \(y\) avoiding \(wy\), the first and last interior vertices are distinct short peaks, as each has a peak on its other side. There are two or three interior vertices. With three, the middle one is a two-neighbor peak with \(s\ge5\) by the cycle, whose two peak neighbors are nonadjacent, impossible by the triangle argument. With two, the entire degree-four component is a four-cycle with one end at each of \(w,y\). No eight-vertex prefix can reach a short peak. Entry at a short peak gives at most three lower vertices and four cycle vertices, entry at an end gives at most two lower vertices and five degree-four vertices, and \(w,y\) have no lower neighbors. This proves the claim.

Finally \(y\) can fund two units for **each** adjacent exceptional vertex. All edges in question lie on cycles, so \(t\ge2\) at \(y\), and none of these neighbors charges a short or branch bill. For \(b\ge2\) the earlier bounds give at least \(311-246\) spare. For \(b=1\) use the following checks.

* If \(g(y)=7\) and \(s(y)\le3\), at most 231 is spent. If \(g(y)=7\) and \(t=3\), at most 189 is spent. For \(g(y)=7,t=2,s(y)\ge4\), at most 240 is spent. Indeed with a slot costing at most 177 besides the two neighbors, add at most 63. With a more expensive end the possible short bill is at most 57, since \(y\) is not exceptional. Thus even two requests fit.
* If \(g(y)\le6\), at \(t=2\) at most \(122+98=220\) is spent. At \(t=3\) two branches besides the requesting neighbor are impossible, since the requesting edge lies on a cycle. Thus at most \(122+63=185\) is spent.

These payments cover all excesses. The sum of the weights is therefore nonnegative. This proves the finite inequality. In [T] the order-nine parameters \(D=5,L=8,t=6\) give order \(41t+70=316\) and size \(60t+95=455\). Applying [R] gives the stated equality.

## Scope and dependencies

The finite inequality uses the structural facts from [L] and develops the local method of [B]. The limit statement invokes [R] and the construction of [T] as separate results. The optional check in nine.py verifies the numerical inequalities and mixed allocations. The structural arguments above are separate from that check.

* [B] [Conservation at degree four](STRONG.md).
* [L] [A lower bound of 10/7 for all orders at least nine](LOWER.md).
* [R] [A reduction to repeatable graphs](../PROOF.md).
* [T] [Trees with equal leaf depths](PROOF.md).
