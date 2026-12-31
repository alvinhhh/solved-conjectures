# The diameter-nine bound

For [Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12),
\[
               \lim_{n\to\infty} \frac{h(n,13)}n=\frac{379}{260}.
\]
In fact \(260e\ge379n\) holds for every finite ready saturated graph at \(k\ge13\). The [tree construction](PROOF.md) with \(D=9\) has \(32\) leaves and \(30\) internal vertices in each tree. It gives the matching ratio \(1895/1300\) at order thirteen. The [component theorem](../PROOF.md) then gives the claim about the limit.

We use [L](LOWER.md), [D](DEPTH.md), and the proof at [order twelve](TWELVE.md), denoted by [T]. Here the contribution at an end is larger relative to the budget of its neighbor. We use a payment on a singleton with one low that depends on where long continuations exist. We also need savings at both kinds of adjacent pairs in [T], and one level beyond its centers.

## Weights

Take \(q=k-1\ge12\). The paths are simple and the degrees nondecreasing. Order \(q+1\) is forbidden but required after inserting any missing edge, with degrees updated. Readiness means that raising one label gives an order-\(q\) path ending there or an order-\((q+1)\) path. As in [T] let \(g,s\) be the greatest orders ending and starting at a vertex. We use the structural facts in [T], “Setting and inputs”, in particular rotation, peak avoidance, non-cutness and the unique-higher-neighbor test. Across a strict increase \(u,v\) we have \(g(u)+s(v)\le q\).

Use weights \(650d-1895\), totaling \(5(260e-379n)\). A low needs \(L=595\). A cubic starts with \(a=55\), a four with \(A=705\), a five with \(1355=5H,\ H=271\). Pay from high vertices by the following bills. Negative amounts are refunds.

### Cubic components

Set aside whole cubic components, which have density \(3/2\). Refund 55 at each vertex of an induced cubic cycle. A row consists of \(q-3\) cubics with a paired low at either end. All paired lows occur in rows. The remaining paths have order at most \(q-1\), with at most one isolated low at each end (two possible at a singleton) and none at order \(q-1\). Use \(Z,T\) for singletons with two and one low respectively, and \(Y\) for a cubic on a pair with two low incidences. The unique high neighbor of a \(Z\) or \(Y\) is a four with \(g\ge q-1\).

Put \(B=360,\ C=540,\ P=(a+B)/2=207.5\). Decimal numbers throughout are exact.

1. A \(Z\) bills its four \(B\) and pays \(P\) per low. At a low between two \(Z\)'s split the remaining \(C-B=180\) equally over the distinct high neighbors of those \(Z\)'s with \(s\ge q-3\), one incidence per share. By [L], “Costs at high vertices”, there is at least one, and a peak cannot be the sole qualifier.
2. A \(Y\) pays \(L-P=387.5\) if its low meets a \(Z\), and otherwise \(L/2=297.5\). Bill its high neighbor the payment less 55, at most \(E=332.5\).
3. A \(T\) bills 121.5 to each high neighbor and contributes 298 at its low. If this low also meets a \(Z\), charge the remaining 89.5 to one high neighbor of the \(T\) or the \(Z\) with \(s\ge q-3\). Such a neighbor exists. Indeed on raising the low, at most two predecessors are possible through one of the cubics, and at most one cubic after it before reaching a high vertex. Since the low cannot end an order-\(q\) path, order \(q+1\) is needed. There must be a continuation of order at least \(q-3\) from that high vertex. This extra charge uses the corresponding \(T\) or \(Z\) incidence. Together two \(T\)'s, or a \(T\) and a \(Y\), already suffice.
4. At a low meeting a high vertex and a \(Z,Y,T\), bill the high vertex directly \(387.5,297.5,297\) respectively. As in [T] this requires \(s\ge q-2,q-3,q-2\) respectively. With any other cubic input the direct bill is 121.5.
5. Ordinary cubic paths, excluding the special paths just treated, pay the remaining balances at their low incidences. Divide equally for two ordinary incidences. Each such incidence thus needs at most 473.5.

The \(T\) incidence costs at most 211. A \(Z\) incidence costs at most \(C\) at a peak and \(2C-B=720\) at a nonpeak, since \(89.5<90\). It costs \(B\) if \(s\le q-4\).

Use this table per high incidence for rows and the ordinary paths. Here \(h\) counts high neighbors at the cubic.
\[
\begin{array}{c|rrr}
g&\text{row}&\text{ordinary }h=1&\text{ordinary }h\ge2\\\hline
q-1&-7.5&-55&-488\\
q-2&40&40&-488\\
q-3,\ q-4&288&288&-488\\
q-5&182&182&0\\
5\ \text{through}\ q-6&288&288&0\\
1\ \text{through}\ 4&288&288&121.5
\end{array}
\]
A row of order \(m=q-3\ge9\) receives at least \(9(55)+2(-7.5+40+182)+3(288)>1190\). Indeed an exact prefix order, being the maximum of a strictly increasing and a strictly decreasing affine function of position, occurs at most twice. The same observation applies on each ordinary path. Excluding \(T\), these paths have the following strict bounds.

* At order one with no low there is slack. At order two there is at most one low. When present it has \(2(55)+288+2(121.5)>473.5\). At orders three and four with two lows use \(3(55)+3(288)>947\). With one low we have at least two billed single-high vertices. With no lows the bills are nonnegative at all these orders.
* For \(5\le m\le q-3\) all interiors have \(g\le m\) and bill 288 apart from at most two at 182. Up to \(m=6\) there are no exceptions and \(5(55)+3(288)>947\). Starting at \(m=7\), \(7(55)+2(182)+3(288)>473.5+976>947\), covering even one refunding end. Such an end requires \(m\ge q-5\ge7\). Two require \(m\ge q-4\ge8\) with no lows, and \(8(55)+2(182)+4(288)=1956>1952\).
* At \(m=q-2\) set aside the two extreme interiors, leaving at least six billing 288 apart from at most two at 182. Use \(10(55)+2(182)+4(288)>\max(947+110,473.5+55+976,1952)\), covering two, one or no lows. At \(m=q-1\), \(11(55)+2(182)+5(288)>1952\) suffices.

At \(s\le q-4\) every lower bill is at most \(B\). An input with \(g\ge3\) costs at most \(332.5\), and one with \(g\ge4\) at most 288, dropping to 40 at \(g\ge q-2\). At a vertex of degree at least five, or with \(g\le q-2\), the unique-higher-neighbor test excludes every cubic with \(h=1\). Thus a bill over 121.5 there is direct or uses the extra charge through \(T\), and requires \(s\ge q-3\). A lower input there of prefix order at least five costs at most zero, and one of order at least \(q-4\) refunds 488.

## Paying from higher degrees

Pay \(H=271\) to each adjacent four. Increase this to 460 when that four has just one high neighbor, strictly higher, and its three lower bills exceed \(W=A+H=976\). At \(g=q-1\) the higher neighbor is terminal and the cost is at most \(40+2B<W\). At \(g\le q-2\), without a direct bill the upper bound is \(3(211)\). The special case thus requires a direct bill above 121.5, and \(A+460>3(387.5)\) covers the full cost. As in [T], inserting from that low rules out a peak at the four's higher neighbor, which is a five with \(g\ge q-1\). This five has both a strictly higher and an equal neighbor.

For a five with \(j\) neighbors of degree at least five, at \(j=0\) use \(5H\), since all bills above \(H\) require long continuations. At \(j=1\) there is no special transfer. Pass any shortfall, at most \(4(387.5)-1355=195\), to the sole such neighbor. A direct bill above 121.5 is required, so an equal recipient cannot be a peak by the same insertion. At \(j\ge2\) use \(3(387.5)\) without special transfers or incoming equal shortfalls. Otherwise there is a strictly higher successor. Use
\[
                  460(5-j)+195(j-1)\le1575 ,
\]
passing a shortfall of at most 220 to that successor. At degrees \(d\ge6\), \(271d\) without a large direct bill or \(387.5(d-1)\) with one gives strict slack against \(650d-1895\), first at six and then by growth.

## Peaks of degree four

As in [T] internal degrees and bridges refer to the fours. Isolated peaks meet a lower input with \(g=q-1\). For a row end another such input is needed by [L], so \(2B-15=A\). For an input with two high neighbors use \(3B-488<A\). For a remaining single-high input, a second input of \(g\ge q-2\) is necessary by avoidance, so \(2B+40-55=A\). For an isolated pair use \(2B-488\) or \(B+2(40)\) by the same tests as [T].

An end is a peak with its only equal neighbor a nonpeak. Its positive deficit, sent to that neighbor, is at most \(F=3C-A=915\) or, at \(s\le q-4\), at most \(3B-A=375\). The bounds for a peak of internal degree two are \(S=2C-A=375\) and \(2B-A=15\), respectively.

Settle first positive deficits at such peaks with \(s\le4\). Both inputs are \(Z\)'s since \(B+332.5<A\). Apply the small triangle argument of [T]. All-peak triangles have slack by \(5B+288<3A\). With a nonpeak the cost there is at most \(375+2(15)<W\), since any adjacent end has \(s\le5\), and the triangle's other obligations are only such ends or lower slots. As in [T] a remaining peak of internal degree two with a positive deficit is called short. It has \(s\ge5\).

### Splitting short deficits

Apply the structural results of [T], “Splits and a triangle payment”. Use \(b\) for the number of strictly higher neighbors at a nonpeak \(w\), and \(t\) for its number of equal neighbors other than ends. A short peak between peaks forms a triangle with them, both of internal degree at least three. A peak of internal degree three has at most one short neighbor.

1. If a short peak has an adjacent peak of internal degree two send the full deficit to its other neighbor, a nonpeak. These recipients are treated separately at the end.
2. As in [T] call \(w\) constrained if \(b=1,t=2,s(w)\ge5\) and it has an end and a short neighbor. Start with halves for its unique short neighbor \(x\), decreasing the share on \(w\) as necessary to leave room for the end. The opposite share is at most \(\max(S/2,F+S-W)=314\). The forced penultimate vertex for paths to \(x\) is \(w\), so there is only one constrained side.
3. Otherwise use halves. If exactly one side is a peak of internal degree three give it at most \(A-C=165\), moving the excess to the other side, which then pays at most 210.

A peak \(z\) of internal degree three opposite a constrained \(w\) can pay 314 with a non-\(Z\) lower slot since \(387.5+314<A\). With a \(Z\) at \(z\), the end \(y\) at \(w\) has no \(Z\). Indeed a \(Z\) at \(y\) gives an entrance of order three there from below, so [the path replacement](ELEVEN.md) in “The last increased split” applies unchanged. Therefore \(y\) costs at most \(3(387.5)-A=457.5\). In this case place at most 165 on \(z\) and the rest, at most 210, on \(w\).

A peak of internal degree four pays at most one share from a short peak with a nonpeak on its opposite side, by rotation. If there are only two shares even \(2(314)<A\). If there are three or more, each of the at least two remaining short neighbors needs a common triangle partner of internal degree at least three among the other neighbors of this peak. There can thus be only three shares and the common partner must have internal degree four, since one of degree three has at most one short neighbor. So use \(314+2(S/2)=689<A\).

If the short peak is between two peaks of internal degree three, pool the triangle accounts. Both outside equal incidences lead to nonpeaks by [T]. Pass any shortfall, at most \(4C-3A=45\), to one of those two nonpeaks through its incidence. Such a payment and a short share use different slots.

## Nonpeaks with \(g=q-1\)

We postpone the exceptional recipients of rule 1. All other nonpeak short shares are at most 314. No such share or triangle charge is carried by a bridge. A higher successor here is terminal.

* At \(t=0\) we have \(s=2\), so use \(2(375)\) when \(b\ge2\) and \(40+2(375)\) with a lower input of prefix order \(q-2\). Otherwise as in [T] three distinct ends supply prefixes through their own lower inputs of order \(q-3\). Use \(3(288+2B-A)=909\).
* At \(t=3\) use \(3(314)<W\). For \(b\ge2,t\ge1\) there are two shares at most, or the only non-end equal edge is a bridge and the remaining slot costs at most \(F\).
* At \(b=1,\ 1\le t\le2\) and \(s\le4\), with \(t=1\) use \(2(375)\). With \(t=2\), any short neighbor has \(s\le7\) by the reversible prefix argument of [T], so use \(375+2(45)\).

For \(b=1,\ t=2,\ s(w)\ge5\) we need two details. These are local statements at \(w\).

First, if one of these two neighbors is a short peak \(x\), the other is a nonpeak. If the other were a nonadjacent peak, avoidance forces \(w\) penultimate via the remaining lower or end slot. That prefix could instead continue for five vertices counting \(w\). If the two peaks were adjacent, the other could have no further equal exit by non-cutness, so \(w\) would not have a long continuation. Consequently \(w\) is forced penultimate on every order-\(q\) path to \(x\) by rotation. Its possible end has no exit, and the other neighbor is a nonpeak. Thus \(x\) has no constrained neighbor opposite \(w\). With an end use the constrained rule. Without one, \(720+210<W\) suffices.

Second, if the other two neighbors are both peaks and there is an end, at most one triangle payment can arise. Indeed let one such incident triangle be \(a,x,c\), with \(a\) adjacent to \(w\). A nonadjacent second peak is excluded by the same penultimate-vertex argument. If adjacent to \(a\) it must be \(c\), since \(x\)'s two equal neighbors are \(a,c\). This is a single triangle and only one payment is passed. Thus the bound with an end is \(F+45<W\), and without an end \(720+2(45)<W\).

The remaining case \(b=t=1,s\ge5\) defines a **branch**. It has a bridge to its attachment and two remaining slots, each an end or lower input at cost at most \(F\). Pass its positive deficit, at most
\[
                           M=2F-W=854 ,
\]
across the bridge.

## Prefixes and savings

Recall the structural conclusions of [T], “Successive prefixes” and “Two double attachments at one vertex”. They rely on the path constraints alone.

* An attachment is a nonpeak with \(g=q-2,\ s\ge4\), and needs a prefix of order \(q-2\) arriving neither via a branch nor from below. A branch prefix avoiding its attachment has order at most \(q-4\).
* An attachment \(p\) with two branches is a **double attachment**. Its third equal neighbor \(u\) is a nonpeak across a bridge. Every order-\((q-2)\) prefix to \(p\) arrives through \(u\). We have \(q-3\le g(u)\le q-2\), and every order-\((q-2)\) prefix to \(u\) arrives through \(p\). Pass the positive deficit of \(p\), at most \(N=2M-W=732\), to \(u\), except when pooling adjacent double attachments.
* Outside branches and double attachments, let \(i,j\) count the incident branches and double attachments. Here \(i\le1\), and \(i=1\) implies \(j\le1\). When \(i+j>0\), \(g\le q-2\) and there are no ends. At \(j\ge2\), \(g=q-3\).

The following estimates concern a branch prefix avoiding the attachment.

1. If its order is \(q-4,q-5\) or \(q-6\), direct entrance from below has input order at least \(q-7\ge5\) and costs at most 288. Entrance via an end uses an input of order at least \(q-8\ge4\). That end has \(s\le8\le q-4\), so costs at most \(288+2B-A=303\). Either way we save at least \(F-303=612\) at the branch, passing in full through a double attachment since \(M,N>612\).
2. If the order is \(q-7\), direct entrance costs at most 288 as the input has \(g\ge q-8\ge4\). Entrance via an end uses an input of order at least \(q-9\ge3\), costing at most \(E=332.5\). This saves at least \(C-E=207.5\) from an end slot.

All savings on distinct slots add before taking a positive part. A saving \(d\) on a maximal incoming sum that would leave a deficit \(U>0\) reduces the deficit by at least \(\min(d,U)\). If \(d>U\), there is strict slack at that account.

## Adjacent double attachments

For two adjacent double attachments we need to save \(4M-2W=1464\) in the four incoming branch accounts. On each side, one branch must have a prefix of order \(q-4\) from its own side, by tracing the order-\((q-2)\) prefix on the other side. Call a lower slot or end supplying if it can give this branch prefix.

A direct supply from below uses \(g=q-5\), since the branch has \(s\ge5\). Thus by the special price 182, this saves at least \(F-182=733\), or \(M=854\) after capping if the lower input has two high neighbors. If both sides have direct supplies, this suffices. So does the latter case with even a single opposite saving of 612. Two different supplies on one side also suffice with one on the other. Indeed they save at least \(\min(M,2(612))=854\), even if they reach the same branch, and \(854+612>1464\).

It remains to exclude just one supply on each side, at least one of them an end \(y\). If the opposite supply is a cubic with a unique higher neighbor, there is a prefix of order \(q-1\) to that branch avoiding the specified peak \(y\), by the unique-higher-neighbor test. The prefix can only reach that branch through its attachment. This requires order \(q-2\) at the attachment, \(q-3\) at the other attachment, and \(q-4\) at one of that other's branches, so must use \(y\). If instead both supplies are ends, an order-\(q\) path to either must come via its branch. The same tracing forces the opposite end on each such path, contradicting avoidance for the two nonadjacent peaks.

## Centers

Take \(u\) outside branches and double attachments with \(j\ge2\), so \(g(u)=q-3\). Any order-\((q-3)\) prefix to \(u\) via a double attachment requires a branch prefix of order \(q-5\) there, saving at least 612. When \(j=3\), at least two different double attachments must supply such a prefix, as each requires one avoiding itself. Thus \(3N-2(612)=972<W\).

When \(j=2\) and a lower neighbor is present, \(s(u)\le4\) by the higher-neighbor bound and the structure of a double attachment. That lower slot costs at most 121.5. If supplying the required prefix, it refunds 488 since \(g\ge q-4\), giving \(2N-488=W\). Otherwise \(2N-612+121.5=973.5<W\) suffices. With two strictly higher neighbors use the same estimate without the lower cost.

The remaining case with \(j=2\) is a **center**, with one strictly higher and a third equal neighbor \(v\), a nonpeak across a bridge. For adjacent centers pool their accounts. To save \(4N-2W=976\) consider their order-\((q-3)\) prefixes. If one arrives through a double attachment on its own side, there must be another avoiding that attachment. This uses a different double attachment there or one across the central edge. The latter uses a branch prefix of order \(q-6\). Either way we save \(2(612)>976\). If no center receives such a prefix locally, each side supplies the other by one such order-\((q-6)\) branch prefix, also sufficient.

An unpaired center passes its positive deficit, at most \(O=2N-W=488\), to \(v\). Call such a positive transfer active. By the 612 saving, every order-\((q-3)\) prefix at that center must come through \(v\) if active. As in [T], \(q-4\le g(v)\le q-3\) and every order-\((q-3)\) prefix to \(v\) then enters through that center. For clarity, a prefix avoiding the center can continue through it, a double attachment, a branch and a strictly higher vertex. A prefix to the center avoiding \(v\) has order at most \(q-4\). Consequently an active transfer cannot reach a branch, an attachment of a branch or an exceptional recipient.

## The vertices beyond the centers

Take a nonpeak \(u\) with \(g(u)\le q-2\) outside branches, double attachments, centers and exceptional recipients. We may assume \(i,j\le1\). Let \(\ell\) count active center transfers to \(u\). The counted \(i+j+\ell\) edges are bridges. If there is a single further equal edge, it too is a bridge and costs zero. An inactive center costs zero.

Suppose \(\ell>0\). Then \(i=0\). In fact \(j=0\) as well. Otherwise the double attachment requires an order-\((q-3)\) prefix at \(u\), which must enter via an active center. Tracing back requires an order-\((q-6)\) prefix at one of that center's branches, which saves 612 there and therefore clears its deficit of at most 488.

With \(\ell=2\), \(g(u)=q-4\), since every order-\((q-3)\) prefix would have to arrive via both centers. Without a lower neighbor use \(2O=W\). With one we have \(s(u)\le5\), so its bill is at most 121.5. If that input supplies the order-\((q-4)\) prefix to \(u\), it has \(g\ge q-5\ge7\) and costs at most zero. Otherwise one center supplies the prefix, via a branch prefix of order \(q-7\). The saving of at least 207.5 exceeds the extra 121.5.

With \(\ell=3\), each center needs an order-\((q-4)\) prefix at \(u\) avoiding itself. Hence at least two centers supply such prefixes via branches at order \(q-7\). Direct supply at such a branch from below would save \(F-288>O\), impossible for an active transfer. There are at least three different supplying ends. If there were only two, every order-\(q\) path to either end would have to reach its branch at order \(q-1\), its double attachment at \(q-2\), its center at \(q-3\), and \(u\) at \(q-4\) from a different center. Tracing back three more steps gives the other supplying branch at order \(q-7\), forcing the other end, against avoidance. Select three supplying ends meeting at least two centers. At most two per center are counted, and \(2(207.5)<O<N<M\), so their savings pass through in full and \(3O-3(207.5)<W\).

### Single attachments and the remaining slots

We record two bounds when \(i+j+\ell=1\).

* With two further equal neighbors \(x,y\), each costs at most 45. For this it suffices to exclude a short \(x\) with \(s(x)\ge q-3\ge9\). Rotation as in [T] requires \(y\) to be a peak, since \(u\) cannot be penultimate to a peak on an order-\(q\) path. If \(x,y\) are nonadjacent, avoidance again forces \(u\) penultimately, as its attached bridge leads nowhere else. If adjacent, non-cutness at \(y\) excludes any further equal exit there. The longest continuation from \(x\) now has at most two vertices before \(u\) and at most five from \(u\), since \(g(u)\ge q-4\) and the attached piece gives at most five. This is a contradiction.
* With a branch or double attachment, a lower bill above 121.5 requires \(s(u)\ge q-3\), whether direct or via the extra \(T\) charge. This continuation starts away from that attachment, since a higher step or the attachment gives at most four. At an incident branch we then have \(s\ge q-2\), and at any end there \(s\ge q-1\). All lower inputs at the end have \(g\le1\), costing at most 387.5, so that end costs at most \(3(387.5)-A=457.5\). A lower slot at the branch costs at most 720. Hence the branch sends at most \(2(720)-W=464\). In a double attachment the branches both have \(s\ge q-1\) and can have no end, as an end would have \(s\ge q\) and a lower input. Both lower slots at each branch cost at most 387.5, so the double attachment sends zero.

Now pay as follows.

1. With \(i=j=\ell=0\), use the special transfer for three lower slots if needed. Otherwise use \(2(387.5)\), \(387.5+314+45\) or \(3(314)\). In the middle case \(u\) has two equal neighbors. They cannot both be short. If adjacent this is an exceptional recipient by rule 1. Otherwise avoidance forces \(u\) penultimately on an order-\(q\) path to one, contrary to \(g(u)\le q-2\).
2. For \(\ell=1\), use \(O+2(121.5)\) with two lower slots, since \(s(u)\le5\). Use \(O+387.5\) or \(O+2(45)\) in the other cases.
3. For \(i=1,j=0\), a further equal neighbor is necessary to supply the required prefix. Use \(M+2(45), M+121.5\) or \(464+387.5\). For \(i=0,j=1\), two lower slots force \(s(u)\le4\), so \(N+2(121.5)=975<W\) suffices. Otherwise use \(N+2(45),N+121.5\) or \(0+387.5\).
4. For \(i=j=1\), a prefix of order \(q-2\) at \(u\) must arrive via the double attachment, hence via a branch prefix of order \(q-4\) there. Use \(M+N-612=974<W\) if no lower slot is present. Otherwise the order-\((q-3)\) prefix at \(u\) avoiding this double attachment comes from the lower slot, refunding 488, or via the incident branch, saving a further 612. Either exceeds the lower bill of at most 121.5 when positive, since \(s(u)\le4\).

## Exceptional recipients

Suppose \(w\) pays a full share by rule 1 for the short peak \(x\) with other neighbor \(v\), also a peak of internal degree two. Write \(z\) for the other neighbor of \(v\). By [D], “Adjacent peaks of internal degree two”, \(z\) is a nonpeak, \(v\) is forced penultimate on all order-\(q\) paths to \(x\), and \(g(w)\ge q-2\). No active center transfer is possible.

For \(w=z\) use the triangle argument of [T]. A possible extra lower slot has \(g\ge q-3\) and costs at most zero. A further equal edge must be a bridge with neither an end nor a branch at its other endpoint. With a double attachment use \(N+2(15)<W\), since then \(s(x),s(v)\le6\). Otherwise \(2S<W\) suffices.

For \(w\ne z\), [D] gives three equal neighbors and none is an end, branch or double attachment. With at most two short neighbors use \(2S+45<W\). With three, compare \(x\) with either of the other short neighbors \(y\). They are nonadjacent since \(v\) is the only possible adjacent one and \(w\ne z\). For avoidance, \(w\) must appear. It cannot start the path since the omitted peak could be prepended. It cannot be earlier than penultimate since it has just one available other equal neighbor and no lower slot. Consequently the path ends at \(y\), as \(v\) is forced penultimate to \(x\). This excludes both a second rule 1 charge and a constrained opposite neighbor at \(y\), since each would force a different penultimate vertex. Use \(S+2(210)<W\).

All deficits are covered. The total weight is nonnegative, proving the bound.
