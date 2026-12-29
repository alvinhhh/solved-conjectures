# Cubic components through excess 247

Let \(G\) be a finite simple graph saturated for paths of order eight with
nondecreasing degrees. Paths are simple and the degrees are recomputed on
insertion. Put \(D=718e-1025n\), with \(n\ge364\) and \(12D\le2964\).
Assume maximum degree five, all fives terminal, at least three high peaks,
and at most two high neighbors at each degree-four peak. High means degree
at least four, low means degree two, and a peak has no strictly higher
neighbor. Cubic components are components induced by the degree-three
vertices.

**Claim.** Apart from rows, singletons with two low neighbors (\(Z\))
and pairs with one low at each end (\(Y\)), there is at most one induced
cubic component. If present it is a singleton with one low or a path of
three cubics with a low at each end. These contribute at least 1412
and 1784 respectively to \(12D\). In the latter case the lows are
distinct and at least one is adjacent to a \(Z\).

Use the [order-eight argument][O], especially (1)–(9), with its
[finite readiness qualifications][F]. This is the setting of Žarko
Ranđelović's Problem 15. The degree-one and degree-two structure used in [F]
is due to Akbar Davoodi, *Degree-monotone path saturation with bounded
average degree*, Lemmas 2.1–2.2. We use the local arguments in the
[lower reduction][L], [nonpeak analysis][N] and [count][C] only where their
bounds are rechecked here. Their classifications at excess 135 are not
assumed.

## First reductions

Write \(g(v),s(v)\) for the maximum orders of increasing paths ending
and starting at \(v\), with increasing understood weakly. A lower input
at \(v\) ends at a strictly lower neighbor, so its order plus \(s(v)\)
is at most seven by concatenation. By [F] the minimum degree is two,
the lows induce pairs and isolated vertices,
and each cubic has a high neighbor. Every paired low is on a row of four
cubics with a paired low at each end. Outside the rows the induced cubic
components are paths or cycles of at most six vertices, with isolated lows
possible only at path ends. A cubic with one high neighbor forces that
neighbor to have degree four and \(g\ge6\) by (1) of [O]. Every degree-four
peak has \(g=7\). Every seven-path to it contains each equal neighbor by
extension, and of two nonadjacent such peaks one has a seven-path avoiding
the other by edge insertion.

Use the nonnegative residuals of [O] totaling at most \(12D\). A cubic's
balance after the initial transfers is \(624+1233h-1842i-3684p\), counting
high, isolated low and paired low neighbors respectively. Rows refund 431
per end and cost 401 per interior at high neighbors. Components outside
rows and \(Z,Y\) reserve 913.5 per low incidence and refund 1293 per high
incidence supplying six vertices. Their other high incidences cost zero.

A singleton without lows retains 4323. A cycle of order \(m\le5\) has no
six-input and retains \(1857m\ge5571\). For \(m=6\) it retains
\(6(1857-1293)=3384\). A six-vertex path has no low entrance and retains
\(4\cdot1857+2\cdot3090-4\cdot1293=8436\).
An end without a low is free. Replacing a low end by a free end adds
\(3090-15+913.5=3988.5\) before refunds, and incurs at most one extra
refund on paths of order at most five. Thus paths of orders three to five
with a free end cost at least \(60+3988.5,1917+3988.5,1188+3988.5-1293\)
respectively. Two free ends at order two cost 6180.

[O]: ../PROOF.md
[F]: PROOF.md
[L]: LOWER.md
[N]: NONPEAK.md
[C]: COUNT.md

## A simultaneous allowance

Call components outside the rows and \(Y,Z\) exceptional.
We can set aside the following sums in addition to their balances.

* At each exceptional cubic incidence with a high vertex, except a
  six-input, set aside **431**, reduced to **401** if the input order
  is five. Input order means the greatest order ending at the lower
  neighbor.
* For each low incidence of an exceptional component set aside **215.5**.
  If the opposite neighbor is in \(Z\), its incidence there has been paid
  out of the 913.5 reserve. Set aside 215.5 at the high neighbor of this
  \(Z\) in its place. Otherwise the reserve has at least
  \(913.5-609=304.5\) unused, since only a direct high needs even 609.
  This includes a low joining two exceptional ends, with both reserves
  unused.

To verify simultaneous feasibility, include the amounts set aside at high
vertices as additional costs, and recompute deficits. An end peak and
its nonpeak neighbor can always be summed, so any excess at the end peak
is retained even when its actual deficit is zero. We show that the
remaining high balances are nonnegative in groups, and record the
restrictions if **at most 140** remains in all.

The position caps from [O] continue to hold. Every new charge is at
most 431, and a covered \(Z\) incidence costs just 215.5, at most half
of even the smallest position cap, as required per low in [O].
At suffix order \(s\le2\) the cap is 431. At \(s=3\) the caps at a peak
and a nonpeak are 1129 and 1827, and at \(s\ge4\) they are 1827 and
3223. For \(s\ge3\) an input of order at least three at a peak costs
at most 683, including the new allowances. An input of order four then
costs at most 431 anywhere. At a four with \(g\le5\) neither \(Y\) nor
\(Z\) occurs, so positions cost at most 1307 and at most 431 for
\(s=3\), where ordinary direct low charges are impossible. The additional
431 used later at a fully paid direct position still respects this cap.

After paying 1848 to each adjacent four, a terminal five retains 615
per lower neighbor before the allowances and at least 184 after them,
so has no such neighbor within 140. A degree-four peak with \(r\) high
neighbors has budget \(1233r\).

* A terminal peak \(A\) needs a six-input. Either one exceptional refund
  of 1293 covers the three other positions, or two row ends are required
  by the row-end insertion of [O] and refund 431 each. Within 140 there
  are exactly these inputs since even an extra row end improves a
  position by 862.
* A peak with \(r=1\) adjacent to a peak must be matched to another such
  peak by the seven-path test at its neighbor. At each matched peak \(J\)
  a five-input is required by the seven-path to its mate. Such an input
  comes from a cubic with a unique higher neighbor by the first reductions.
  Apply the avoidance part of (1) in [O] to that cubic and the mate.
  The resulting six-path to \(J\) avoiding both needs a second five-input.
  These two positions cost at most 401 each and the third at most 431,
  within 1233.
* At \(r=2\) the possible deficit is at most \(2\cdot1827-2466=1188\).
  Charge it to one adjacent nonpeak if present. Otherwise the two
  neighbors must be adjacent. A seven-path to one avoiding the other
  would use this peak penultimately with at most four lower predecessors.
  Indeed neither neighbor can have \(r=1\) by the matched case, so this
  peak starts a high path of order three. Thus there is a triangle with no
  other high neighbors, and each retains at least \(2466-2\cdot1129=208\).
  A peak with \(r=1\) adjacent to a nonpeak is called an end peak and
  is counted with that nonpeak.

### Nonpeaks of degree four

At such a vertex \(w\) let \(b,\ell,t\) count adjacent fives, end peaks and
other fours. Appending a five gives \(g(w)\le6\). Its budget is
\(3081b+1233(\ell+t)\). An end peak costs at most
\(3\cdot1827-1233=4248\) net, reduced to 2154 when its suffix has order
at most three. For \(s(w)\le2\), necessarily \(t=0\), so this group retains
at least \(3512b-490\ell-1724\ge318\).

Suppose \(s(w)\ge3\), so \(t\ge1\). For \(g(w)=6\), allowing 1188 per
other four gives the bound
\[
 6304b+208\ell+3268t-12892.                                      \tag{1}
\]
For \(b\ge2\) or \(t\ge3\) this is at least 2984. At \(b=1,t=2\)
it is \(-52+208\ell\). If \(\ell=0\), any neighbor counted by \(t\)
which is not a peak saves 1188. If both are peaks, nonadjacency is
impossible by avoidance. The seven-path to one avoiding the other
would use \(w\) penultimately with at most four lower predecessors.
Thus they form a triangle with \(w\), giving \(s(w)=3\) and saving
\(3223-1827\) at its lower position. These cases all exceed 140.

Call \(w\) an arm when \(g(w)=6, s(w)\ge3,b=t=1\), and let \(p\) be
its one other four besides end peaks. Every six-path to \(w\) uses \(p\)
penultimately, since otherwise it can be extended by \(p\) and a further
high step, as in (7) of [O]. If \(p\) were a peak a seven-path to it
would require \(w\) penultimately, impossible. Thus \(p\) is a nonpeak
with \(g(p)\ge5\), \(s(p)\ge3\). No 1188 payment is due to it, so (1)
gives at least \(-2132+208\ell\) for the arm and its end peaks.
We group each arm with \(p\) as follows.

If \(g(p)\le5\), use \(b,\ell,t\) for the counts at \(p\). There is
no end peak, as its seven-path would require \(g(p)=6\). With \(m\)
arms among the \(t\) neighbors the combined bound is
\[
 3081b+1233t-2132m-1188(t-m)-1307(4-b-t)
 =4388b+1352t-944m-5228 .
\]
This also covers nonpeaks of suffix at least three and \(g\le5\)
with no arms. For \(m<t\) it is at least 512. For \(m=t\) all these
neighbors lead only to end peaks or terminal fives, so \(s(p)=3\).
Replacing 1307 by 431 gives \(3512b-468t-1724\ge384\).

If \(g(p)=6\), every six-path to \(p\) contains \(w\) or could be
extended by \(w\) and its five. After \(w\) no end peak can lead on to
\(p\), so \(w\) is penultimate. We get
a five-path to \(w\) avoiding \(p\), either by a direct four-input
or via an end peak with a three-input. Consequently \(s(w)=3\):
a longer continuation would start through \(p\), avoid the prefix
apart from \(w\), and give eight vertices. Hence \(t(p)=1\), since
any further equal neighbor of \(p\) besides end peaks would have
an onward high step which cannot return to \(w\). Also \(s(p)=3\).
These are disjoint pairs. Count \(p\) here only, even if \(b(p)\ge2\).

On either side of a pair, a five-path avoiding the mate is required.
Each attached end peak has suffix order four. Call it supplying if
it has a three-input. A supplying peak costs at most
\(2\cdot1827+683-1233=3104\). Allow 1827 on remaining direct positions.

| Side | Minimum residual |
|---|---:|
| \(b\ge2\) | \(7395-4248=3147\) |
| \(b=1\), direct four-input | \(\min(4314-431-1827,5547-431-4248)=868\) |
| \(b=1\), no direct four, one end peak | \(5547-3104-1827=616\) |
| \(b=1\), two end peaks, one supplying | \(6780-4248-3104=-572\) |
| \(b=1\), two end peaks, both supplying | \(6780-2\cdot3104=572\) |

Without direct four-inputs both sides cannot have a unique supplier.
Each seven-path to either supplier would need the other by the forced
prefixes, contrary to avoidance for these two peaks. This proves
nonnegativity in pairs, completing the allowance proof. In particular
the apparent total \(616-572=44\) cannot occur. The one-peak side
and its mate would each have a unique supplier.

Within 140 every nonpeak is in a pair with \(b=1\) on each side and
four attached end peaks, exactly three supplying. No peak with
\(r=2\) remains. Each of the three chosen supplying inputs must be
\(Y\), since even 431 in place of 683 loses 252. All other positions
at these end peaks must be \(Z\), since any other type costs at most
1307 in place of 1827. No covered \(Z\) incidence occurs there, since
it costs only 215.5 in place of 913.5. These comparisons sum the
end peaks with their pair before any truncation.

## Exclusions by counting low incidences

The following table adds the simultaneous allowances. Each low is
counted by incidence, even if repeated.

| Exceptional component | Balance after reserves and refunds | Additional lower bound |
|---|---:|---:|
| Singleton with one low | \(1248-913.5=334.5\) | \(2\cdot431+215.5\) |
| Two cubics, one free end | \(3090+15-913.5=2191.5\) | \(3\cdot431+215.5\) |
| Three cubics, two lows | \(1857+30-1827=60\) | \(3\cdot431+431\) |
| Four cubics, two lows | \(2\cdot1857+30-1827=1917\) | \(2\cdot401+2\cdot431+431\) |
| Five cubics, two lows | \(3\cdot1857+30-1827-2\cdot1293=1188\) | \(2\cdot401+431+431\) |

The two- and four-vertex cases exceed 2964. The other totals are
1412, 1784 and 2852 respectively. Thus the only configurations still
to exclude for the claim are a five-cubic path (input orders
\(6,5,4,5,6\)) or two one-low singletons. They leave at most 112 or
140 respectively, so the preceding restrictions apply.

Both exceptional low incidences must be opposite \(Z\) at \(A,J\).
Otherwise either the whole 913.5 reserve is unused or a direct high has
a zero-cost lower position after the 609 payment from the reserve.
Indeed at \(A,J\) a direct low or \(Y\) costs zero at suffix at most two,
wasting 431, and all other high positions are already restricted.
This also excludes a low shared by the two exceptional ends.

Let \(R\) count rows, \(M\) nonpeak pairs and \(A,J\) also count the
respective vertices. Each \(A\) has exactly two row ends or exactly one
exceptional six-input. The rows and exceptional cubics all enter \(A,J\).
All remaining positions there contain \(Z\). Counting these positions gives

| Configuration | \(A\) | Number \(Q\) of \(Z\)'s at \(A,J\) |
|---|---:|---:|
| Five cubics | \(R+2\) | \(4A+3J-4R-5=3J+3\) |
| Two singletons | \(R\) | \(4A+3J-4R-4=3J-4\) |

The \(2Q-2\) remaining low incidences at these \(Z\)'s must meet \(Y\).
With a second \(Z\), only its high neighbor could have suffix order
at least four, and it would be a peak, impossible by the unique-candidate
insertion in [O].

Conversely **every** \(Y\) low must meet one of these \(Z\)'s. By the
assignment in [O], each \(Y\) position on a supplying end peak needs two
charges of 349 to attain \(683=2\cdot349-15\), one from each low incidence
of its cubic pair. Missing one loses at least 349. Hence each such low
meets a \(Z\). If this \(Z\) is itself at a pair's end peak, its incidence
costs at most \(215.5+349\) instead of 913.5, again losing at least 349.
Here a sole candidate cannot be a peak and a split uses distinct high
vertices, even when some cubic neighbors share a high vertex.

There are exactly \(3M\) vertices in \(Y\), one per supplying end peak.
Thus \(3M=2Q-2\), equal to \(6J+4\) or \(6J-10\), both impossible modulo
three.

Finally, on a three-cubic path suppose neither end low meets \(Z\).
The 215.5 per low can be raised to 913.5 except opposite a direct high,
where it can be raised to \(913.5-609+431=735.5\). Indeed the direct
position, fully paid from the reserve, can also be charged 431 throughout
the allowance proof since its input order is one. Even one full reserve
now gives \(60+3\cdot431+913.5+735.5=3002\), excluding also a common
low. Two direct highs give 2824, leaving 140. Both must then be at
\(A,J\), since the extra 431 still falls short of 1827 at an end peak.
But on raising either low to three, a new path has at most four vertices
before it via the cubic end, and at most two after it via the high.
This violates readiness. Thus the lows are distinct and at least one
meets \(Z\). Realizability of either remaining type is open here.

[Arithmetic checks](cubic247.py) verify the budget comparisons and both
counts.
