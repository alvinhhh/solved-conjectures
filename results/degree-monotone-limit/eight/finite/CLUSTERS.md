# Degree-four nonpeaks through excess 247

Let \(G\) be a finite simple graph saturated for paths of order eight with
nondecreasing degrees. Paths are simple. No such path exists, and
adding any missing edge creates one after recomputing both endpoint
degrees. Set \(D=718e-1025n\), and suppose \(n\ge364\) and
\(12D\le2964\). Assume the [upper degree reduction][A] and the
[cubic reduction and simultaneous allowance][C].

**Claim.** Every degree-four nonpeak has one neighbor of degree five.
The nonpeaks of degree four induce only the following components,
described together with their adjacent peaks.

* An ordinary pair has \(g=6,s=3\) on both sides. There are three
  or four attached end peaks and at least three distinct peaks supply
  a three-input. Any vacant position on the pair itself is occupied
  by a \(Z\) or a \(Y\).
* A star has a center with \(g=5,s=3\), three arms with \(g=6,s=4\),
  and three to six attached end peaks. Its direct lower positions
  on arms all carry \(Z\).
* A further possible edge \(wa\) has a triangle \(w,u,v\) at one
  end and two end peaks at \(a\). Here \((g,s)\) is \((5,3)\)
  at \(w\) and \((6,4)\) at \(a\). The four peaks have ten lower
  positions, all \(Z\). This group costs at least 2688.

The triangle peaks \(u,v\) are the only possible degree-four peaks
besides terminal peaks, matched peaks and end peaks. The exceptional
one-low singleton is impossible.

The problem is Žarko Ranđelović's Problem 15. The [finite extension][F]
uses Akbar Davoodi's Lemmas 2.1–2.2 on low degrees. We use the
[order-eight proof][O], especially (1)–(9), with the readiness
qualifications of [F], the [row insertion][R], and the [earlier local
argument][N]. No conclusion restricted to excess 135 is assumed.

## Accounting conventions

High means degree at least four and low means degree two. A peak has no
strictly higher neighbor. By [A] the maximum degree is five, all fives
are terminal, there are at least three high peaks and a degree-four
peak has at most two high neighbors. By [F] the minimum degree is
two and each low is ready. Raising just its label to three permits
a seven-path ending there or an eight-path somewhere.
Write \(g,s\) for maximum orders ending and starting at a vertex.
A terminal vertex has \(s=1\). Below, “nonpeak” by itself means
a nonpeak of degree four.
A lower input ends at a strictly lower neighbor and has order at most
\(7-s\). A position is a lower neighbor, classified by the greatest
order of its input. A degree-four peak has \(g=7\), and any seven-path to it
contains all its equal neighbors by extension. For two nonadjacent
degree-four peaks one has a seven-path avoiding the other by insertion.
At a nonpeak of degree four \(g\le6\) by appending a five. Each cubic
with a unique high neighbor forces that neighbor to be a four with
\(g\ge6\) by (1) of [O]. If that cubic has \(g\le5\), the high neighbor
has a six-path avoiding both the cubic and any prescribed degree-four
peak distinct from the high neighbor.

The lows induce pairs and isolated vertices. The paired lows are on
rows, paths of four cubics with a paired low at either end. No row
incidence goes to a nonpeak by [R]. Outside rows the cubics
are singletons with two lows (\(Z\)), pairs with one low at each end
(\(Y\)), and at most one exceptional component, a singleton with one
low or a path of three cubics with lows at both ends. By [C] set aside
respectively \(E=1412\) or \(1784\) for that exception, taking \(E=0\)
in its absence. These sums already include 431 at each of its high
incidences and 215.5 per low incidence. Use the resulting **adjusted**
charges of [C] throughout. In particular an exceptional cubic position
costs 431, and a four-input off rows must be an end of the exceptional
path. A three-input off rows is a \(Y\) or an interior of this path
when its maximum order is exactly three.

For a degree-four nonpeak \(w\) let \(b,\ell,t\) count its adjacent
fives, end peaks (peaks with \(w\) as sole high neighbor) and other
fours, respectively. Here \(b\ge1\). Sum \(w\) with its end peaks,
keeping their full balances. Its budget is \(3081b+1233(\ell+t)\).
An end peak costs at most \(4248=3\cdot1827-1233\) net, or 2154 for
\(s\le3\). A peak with two high neighbors can cost 1188 net, charged
to just one adjacent nonpeak if available. The lower position caps at
\(s\le2,s=3,s\ge4\) are \(431,1129,1827\) for peaks and
\(431,1827,3223\) for nonpeaks. For \(s\ge3\) a three-input costs
at most 683 at a peak and 1381 at a nonpeak. With \(g\le5\) neither
\(Z\) nor \(Y\) is possible, so in the absence of rows the cap is
1307. The simultaneous grouping in [C] leaves only nonnegative balances
after the indicated groupings below. Thus lower bounds on disjoint groups
add to at most \(2964-E\).

We recall the following low rules from [O]. Let \(U\) be the unique
higher neighbor of a cubic when defined. For \(y\in Y\), write
\(\bar y\) for its cubic partner.

* A low between a high vertex and \(Z\) or \(Y\) requires \(s\ge5\)
  or \(s\ge4\) at the high vertex respectively, charging 1307 or 609
  there. A \(Z\) on the other side is charged 215.5 at that incidence.
* For a low between two \(Z\)'s the candidates are their high neighbors
  with \(s\ge4\). Two distinct candidates pay 913.5 each. With one
  candidate the split is 1611.5 on a candidate side and 215.5 on the
  other.
* For a low between \(z\in Z\) and \(y\in Y\), the candidates are
  \(U(z),U(y),U(\bar y)\) with respective suffix thresholds \(3,4,3\).
  Charge 215.5 via \(z\), then 698 to a sole candidate or 349 to
  each of two distinct candidates at qualifying incidences. A \(Y\)
  vertex has 15 credit to offset its charges. A low between two
  \(Y\)'s assigns no charge.
* In the two cases with candidates, one must exist and a sole candidate
  cannot be a peak. Raising the low needs a continuation through a
  candidate, and inserting the edge to a sole candidate peak cuts
  that continuation short.

## First reductions

If \(s(w)\le2\), then \(t=0\). With \(\ell=0\) the residual is at
least \(3081-3\cdot431=1788\), incompatible with any exception.
Then no lower neighbor is possible, since \(g(w)\le4\) off rows with
no equal neighbor and no exception, ruling out \(Z,Y\) by (1)
of [O], and a direct low would need
\(s(w)\ge4\) by [O]. Four fives would cost \(4\cdot3081\).
With \(\ell>0\), each seven-path to an end peak uses \(w\)
penultimately, through another end peak with a four-input. This needs
two such end peaks by taking the first source as target. Both have
\(s=3\), so the group plus the exception costs at least
\[
 3512b-490\ell-1724+2(1129-431)+1784\ge3498.
\]
Consequently \(s\ge3,\ t\ge1\).

At \(g=6\), allowing 1188 per neighbor counted by \(t\), the balance
is at least
\[
 6304b+208\ell+3268t-12892.                                      \tag{1}
\]
Call \(w\) an arm if \(g=6,\ b=t=1\). Its single other four \(p\)
besides end peaks is a nonpeak with \(g(p)\ge5\). Indeed every six-path
to \(w\) uses \(p\) penultimately, else it could be extended by \(p\)
and another high step. If \(p\) were a peak a seven-path to it would
need \(w\) penultimately, impossible. Sum the arm, costing at most
\(2132-208\ell\) net, with \(p\).

For \(g(p)=6\), every six-path to \(p\) must contain the arm or could
extend by it and its five. The arm is penultimate, so it has a five-path
avoiding \(p\) via lower vertices and possibly its own end peak. Thus
\(s(w)=3\), since any longer suffix would go through \(p\) and extend
this path. No further equal neighbor of \(p\) except end peaks is
possible, since it would offer another high step and give \(s(w)\ge4\).
Thus \(t(p)=1\) and \(s(p)=3\). Each side needs a five-path avoiding
its mate, by the same extension test. Each arm side costs at most 572
net by the pair table of [C], as it requires a four-input or an end
peak with a three-input. If \(b(p)\ge2\), even allowing the full 4248
per end peak leaves at least
\(\min(7395-1827,8628-4248)=4380\) at \(p\) before the 572.
Hence \(b(p)=1\). In particular an arm with a six-prefix neighbor
belongs to a disjoint pair. No other \(g=6\) vertex pays for an arm,
and (1) excludes \(b\ge2\) or \(t\ge3\) there by its minimum 2984.

At \(g\le5\) there is no end peak, by its required seven-path.
Group all \(m\) adjacent arms with the vertex, let \(L\) count their
end peaks, \(k=t-m\), and let \(a\) of the \(k\) other neighbors be
nonpeaks. The balance is at least
\[
 4388b+1352t-944m-5228+1188a+208L.
\]
For \(b\ge2\) this is at least 3956 since \(t\ge1\).
For \(b=1\) the expression becomes
\[
 -840+408t+944k+1188a+208L.                                      \tag{2}
\]
For \(k>0\) the only numerical possibilities are \(k=1\) or
\(k=2,a=0\). For \(k=1,a=0\) the sole other peak would need this
vertex penultimately on its seven-path, impossible. The arms can lead
on only to end peaks and terminal fives.

## A triangle and the exclusion of larger clusters

First consider \(g\le5,\ k=2,\ a=0\) at \(w\), with other peak
neighbors \(u,v\). If nonadjacent, one has a seven-path avoiding the
other. Such a path uses \(w\) penultimately, impossible. Thus \(u,v\)
are adjacent and their remaining neighbors are lower. A seven-path to
\(u\) has to end in \(w,v,u\), since it contains both \(w,v\) and
\(w\) cannot be penultimate. Without an arm this needs a four-input
at \(w\), impossible by the unique higher neighbor test.

With an arm there is just one, say \(a_0\). Both \(u,v\) have
\(s=5\) via the other, \(w,a_0\) and a five. The center \(w\)
has no lower position. Each six-path to \(a_0\) uses a five-path
to \(w\) avoiding \(a_0\), necessarily through **both** \(u,v\)
since an entry to either has at most two lower vertices. Such a
five-path is possible at the level of orders. The bound (2) here
is \(2272+208L\), excluding any exceptional cubic. An ordinary
cubic at \(a_0\) would require a six-path to \(a_0\) avoiding
\(u\), by (1) of [O] and the row exclusion. A direct low there
would cost at most 609 at \(s(a_0)=4\), losing more than the
remaining 692. Hence \(L=2\), and \(a_0\) has two end peaks.

This gives one further group with a triangle, costing at least
\(2272+416=2688\). Its four peaks all have \(s=5\), so their
ten lower positions are all \(Z\). Even one direct low would lose
\(1827-1307=520>276\). The same cost follows by summing the two
nonpeaks and four peaks directly.
\[
 2\cdot6780+2\cdot2466+2\cdot1233-10\cdot1827=2688.
\]
There is no other incident edge to a four. Reserve this cost if
present and consider the remaining groups. Its lower positions enter the
[final count](ALL.md) separately.

Now let \(g(w)=6,t=2\). Its two neighbors counted by \(t\) cannot
both be peaks. Indeed if \(u,v\) are such peaks and nonadjacent, a
seven-path to \(u\) avoiding \(v\), say, must contain \(w\) and the
second high neighbor of \(u\). But \(w\) would be penultimate with
only a possible end peak of \(w\) before it at the high level. This
cannot be that second neighbor. Thus \(u,v\) are adjacent, forming a
triangle with \(w\). At each of \(u,v\) we have \(s\ge4\). With
\(\ell=0\), a seven-path to \(u\) requires a four-input at \(w\).
By (1) this costs at least \(-52+(3223-431)+1784=4524\) including
the exception. With \(\ell=1\), write \(H\) for the end peak. A
seven-path to \(u\) avoiding \(H\) or to \(H\) avoiding \(u\) has
at most three high vertices preceded by at most three lower ones
since \(w\) has no lower position. This contradicts avoidance.

It remains to rule out edges between nonpeaks outside the arm cases.
The preceding work gives the following minimum group costs for vertices
on such an edge.

| Vertex | Minimum |
|---|---:|
| \(g\le5,\ k=a=1\) | \(1700+408(t-1)+208L\) |
| \(g=6,\ t=2\), one nonpeak among these two | \(1136+208\ell\) |
| \(g=6,\ t=2\), two nonpeaks | \(2324+208\ell\) |

The last row exceeds the budget with any neighbor in this table.
The first row must meet the second with \(t=1\) in the first row.
But if \(w\) is in the second row with peak neighbor \(u\), its only
other equal neighbors are the first-row vertex and possibly an end peak.
Neither has another equal neighbor. A seven-path to \(u\) must use
\(w\) penultimately and cannot contain the other high neighbor of \(u\).

Finally let \(w,p\) both be in the second row with respective peak
neighbors \(u,v\). The allowance left beyond \(2\cdot1136=2272\)
is 692. If \(u=v\), the single peak was allowed twice, saving 1188,
impossible. Otherwise \(u,v\) are adjacent. Indeed, a seven-path
to \(u\) avoiding \(v\) would have to contain \(w\) penultimately
and the second high neighbor of \(u\). The possible high predecessors
of \(w\) are then only \(p\) and end peaks of \(w,p\), none of which
can be that neighbor. The same holds interchanging the peaks.

Thus there is a cycle \(u,w,p,v,u\). A seven-path to \(u\) needs
both \(w,v\), so its last four vertices are either \(v,p,w,u\)
or \(w,p,v,u\). The former needs a three-input at \(v\), saving
\(1827-683=1144\), too much. The latter needs three earlier
vertices through lower positions or an end peak of \(w\), whereas
\(s(w)\ge5\) via \(u,v,p\) and a five, and any end peak of \(w\)
has \(s\ge6\). Both are impossible.

Consequently outside the triangle group the nonpeaks induce disjoint
pairs and stars. In a star
the center has \(g=5\) by the forced arm prefixes, \(b=1,\ t=m\)
and \(s=3\). A single arm would require a four-input at the center,
impossible. With two or three arms each arm has \(s=4\), and each
of its end peaks has \(s=5\). Every nonpeak has exactly one five.
Except at the triangle, all its degree-four peak neighbors are end peaks.

## The pair bound

Both sides of a pair have \(g=6,s=3\) and their end peaks have
\(s=4\). Write \(h=4-\ell_1-\ell_2\) for the number of missing end
peaks, equivalently the number of lower positions directly on the two
nonpeaks. Write \(f\) for the number of those positions giving a
four-input, \(j\) for the number of three-input positions at the end
peaks, counting positions, and \(q\) for the number among the latter
that are exceptional cubic positions. A peak with a three-input is
supplying. By the forced six-paths, each side must have a four-input
or a supplying end peak.

Assign 1827 per lower position, reduced by 1396 for a four-input,
1144 for a \(Y\) three-input at an end peak, and 1396 for an
exceptional three-input at an end peak. Summing the pair and its peaks
gives at least
\[
  1188h+1144(j-3)+1396f+252q .                                  \tag{3}
\]
Indeed there are \(4-h\) end peaks with net cap 4248 before the
reductions, \(h\) direct positions, and nonpeak budgets totaling
\(2\cdot4314+1233(4-h)\). Any further saving on these positions
adds to (3).

If \(f\ge2\), then \(h\ge2\) and the right side is at least 1736,
incompatible with \(E=1784\). If \(f=1\), the other side needs a
supplying peak. In fact it needs two distinct ones. Apply (1) of [O]
to the cubic giving the four-input, its higher neighbor and any sole
supplying peak across the pair. The six-path avoiding that peak would
have to enter via the opposite side, which has no other source.
Hence \(j\ge2\), and (3) is at least \(1188-1144+1396=1440\),
again impossible with \(E=1784\).

Thus \(f=0\). If both sides had just one supplying peak, each seven-path
to one of these two peaks would need the other, contrary to avoidance.
There are at least three distinct supplying peaks. The full list from
(3) is now

| Missing peaks \(h\) | Three-input positions \(j\) | Minimum before \(252q\) and further savings |
|---:|---:|---:|
| 0 | 3 | 0 |
| 0 | 4 | 1144 |
| 0 | 5 | 2288 |
| 1 | 3 | 1188 |
| 1 | 4 | 2332 |

For \(h=1\) all three peaks supply. The direct lower position must
be \(Z\) or \(Y\), since a direct low costs zero at \(s=3\),
losing 1827, and an exceptional cubic loses 1396 in addition to \(E\).
In particular an exceptional path is incompatible with \(h=1\).
A singleton exception at this stage would leave at most 364 extra.

There are no degree-four peaks with two high neighbors outside the
triangle group. Indeed none of these touches a nonpeak. A degree-four
peak whose sole high neighbor
is a peak is matched to another such peak by the seven-path argument
of [C]. Therefore the peaks with two high neighbors induce cycles.
In a cycle of length at least four the two neighbors of a vertex
violate avoidance. A path to one avoiding the other must use the vertex
penultimately and cannot also contain the target's other high neighbor.
A triangle needs at least two distinct peaks receiving four-inputs,
since every seven-path to a peak uses the other two before its end.
Each of these vertices has \(s=3\), giving combined cost at least
\(3\cdot208+2(1129-431)+1784=3804\) including the path exception.

For later use, a terminal degree-four peak \(A\) has at least two
row ends, and a matched peak \(J\) at least two row interiors by [C].
Each remaining slot has allowance 431 at either type. In particular
a \(Y\) there costs zero and leaves 431. The exceptional allocations
are still included in all these comparisons.

## The star bound

Let \(t=2\) or 3 at the center, and write \(L\) for the total number
of end peaks. Omitting the center's possible lower cost, the group
balance is at least
\[
 3081-899t+208L .                                                \tag{4}
\]
Allow 3223 per lower position on the arms and 1827 at their end
peaks. At \(t=2\) there is one lower position at the center.
It cannot be from a row or from a cubic with a unique higher neighbor,
since the center has \(g=5\). It therefore costs zero, or 431 for
the exceptional singleton. In the latter case include \(E=1412\)
once, so the net increase over (4) is at least 981. In particular
(4) is a lower bound including any needed center adjustment.

Call an arm a source if it can give four vertices through itself
avoiding the center. Every arm needs a different source arm, since
its forced prefix needs five vertices through the center and a direct
four-input there is impossible. A source uses a direct three-input or
an end peak with a two-input. At least two arms are sources.

A direct three-input loses at least \(3223-1381=1842\), too much
for \(t=2\) or for two such inputs at \(t=3\). In the one-input
case at \(t=3\) it must be a \(Y\), since an exceptional position
alone loses 2792. There must be at least two distinct source peaks
on the other arms. Indeed, if there were just one, the cubic giving
this direct input would by (1) of [O] require a six-path to its arm
avoiding that peak, impossible. Hence \(L\ge2\), leaving at most
\(2964-384-1842-416=322\). The cubic partner of this \(Y\) cannot
be at the same arm, and at \(A,J\) it would leave 431. Otherwise its
higher neighbor has \(s\ge3\). For the low at the original \(Y\),
a charge to this \(Y\) then competes with that distinct candidate
through its partner, so is at most 349 instead of 698. This also
holds if the low is not opposite \(Z\), when there is no charge.
The loss of at least 349 is impossible.

Thus the sources are all end peaks. There are at least three
distinct source peaks, since with just two on different arms each
seven-path to one would need the other. Every lower position directly
on an arm is \(Z\). Indeed at \(s=4\) a direct low costs at most 609
and an exceptional position 431, losing at least 2614 beyond the
minimum \(384+3\cdot208=1008\). At an end peak, \(s=5\) permits
only inputs of order at most two. The exceptional singleton would lose
1396 there in addition to \(E\) and (4), impossible. Thus each such
position is \(Z\) or a direct low. A direct low costs at most 1307
and loses at least 520.

For \(t=2\) the remaining lower position at the center is needed.
If a direct low, it must meet an exceptional cubic, since a low
opposite \(Y,Z\) requires \(s\ge4\). Either exception with a
zero-cost position is too expensive by \(1283+624+1412>2964\).
The only possibility is the singleton *itself* adjacent to the
center, and \(L=3\), with cost at least
\(1283+624+1412-431=2888\).
For \(t=3\) the minimum is \(384+208L\) with \(3\le L\le6\).

## Excluding the singleton

This step uses only the local costs and low readiness. Suppose that
the exceptional one-low singleton \(c\) is present. Denote its low by
\(x\). The cubic \(c\) has two high neighbors. One with \(s\ge4\)
must be at a pair's end peak, costing an additional 1396 in (3).
Indeed the arms and end peaks of stars have already excluded \(c\).
Consequently at most one high neighbor of \(c\) can have \(s\ge4\),
and it must be a peak.

Raise \(x\) to three. The only way to get a new path of order eight
is to enter \(x\) from a cubic and continue via its other neighbor.
There are at most three vertices before \(x\), so a seven-path ending
there is also impossible. In checking the alternatives below, if all
possible continuations must enter the high level at a single degree-four
peak \(P\), insert \(xP\). The new edge must be last if used and the
prefix through \(x\) is too short. Off that edge, raising the peak
enables no new step and cuts its continuation to one vertex. Hence
no such sole candidate peak is possible. The peak is nonadjacent to
\(x\) whenever both neighbors of \(x\) are cubic.

* If the other neighbor is high, only \(c\) can precede \(x\), and
  the high neighbor would need \(s\ge6\). All high suffixes have
  order at most five by the preceding structure.
* If it is in \(Z\), at most two vertices can precede \(x\) via
  that vertex. Continuing through \(c\) needs a high neighbor with
  \(s\ge4\). Conversely, going from \(c\) through \(x,Z\) needs the
  high neighbor of the \(Z\) to have \(s\ge5\). The latter would be
  a star end peak, where the adjusted incidence of 215.5 on this
  covered low loses \(913.5-215.5=698\). This gives at least
  \(1412+1008+698>2964\), since star arms have only \(Z\) and
  a two-arm star has even greater cost after its center adjustment.
  Thus the only possible candidate is the sole peak above.
* If it is \(y\in Y\), the full reserve of 913.5 at \(c\) is
  unused, adding \(913.5-215.5=698\) to \(E\). Only 854 remains,
  excluding stars and pairs missing any peak. A continuation via
  \(c\) would need a high neighbor with \(s\ge3\), since at most
  three vertices precede \(x\) through \(y\). The remaining pairs
  have no direct positions, and a position at a pair end peak would
  lose 1396. In reverse, \(c,x,y\) must be followed by a high suffix
  of order five, impossible, or by the cubic partner of \(y\) and a
  high suffix of order four. The latter fixes a single peak.

All cases fail. In particular there is no two-arm star.

## Remaining high positions

Every remaining cubic has a unique high neighbor, which must be a
four. A low with a direct high neighbor must meet a cubic at its
other side. Even if this is the end of the exceptional path there
are at most four predecessors when raising the low. An eight-path
then needs a suffix of order at least three at its high neighbor.
In particular every five has five neighbors of degree four.

[Local checks](clusters247.py) verify the costs and the path tests
on the proposed high components.

[A]: APEX.md
[C]: CUBIC.md
[N]: NONPEAK.md
[O]: ../PROOF.md
[F]: PROOF.md
[R]: NEAR.md
