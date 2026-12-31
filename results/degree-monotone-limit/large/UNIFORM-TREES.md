# The center determined by the lower inputs

Retain the [uniform accounts](UNIFORM.md), in particular \(q\ge13,\ D=q-3\ge10,\ X\ge48,\ z=1/X\), and \(W=30.5\). We prove that every remaining tree has nonnegative balance. In the absence of an ordinary cubic path, the only zero case is the full tree of diameter \(D\) with all leaves at maximum depth, each with three \(Z\)'s at price \(C\). All internal vertices then have one strictly higher neighbor and no lower input.

Let \(T\) be a component of the fours which is a tree on at least two vertices, excluding the pair of two peaks. Also allow the tree obtained by [deleting a terminal block](UNIFORM-BLOCKS.md), with one special leaf \(w\) of balance greater than \(4.5\). Ordinary peaks in \(T\) have to be leaves by non-cutness. Every other ordinary vertex has at least one strictly higher neighbor.

### The special leaf

Here and below this paragraph is needed only if \(w\) exists. Write \(\delta=2\) for a terminal triangle, \(\delta=3\) for a terminal diamond. In the latter case all four lower inputs to the three peaks are \(Z\)'s. In either case there is a prefix of order \(q-\delta\) to \(w\) from outside the deleted block. Indeed a witness to a triangle peak must visit both its neighbors, the other peak and \(w\). Starting its fours at the other peak would require a lower input of order \(q-3\) there, impossible since one can start at that other peak, traverse the two remaining triangle vertices and continue beyond \(w\). Thus it enters via \(w\) and uses the other peak penultimately. In the diamond a witness to the degree-two peak cannot start its fours at a block peak, since there would be at most six vertices. Its final block segment starts at \(w\) and must visit both common neighbors before the peak.

Consequently every strictly higher continuation at \(w\) has at most \(\delta\) vertices. If the sole neighbor of \(w\) in \(T\) is a peak, then \(T\) has just two vertices. Each four has \(s\le 2\delta+2\le q-4\), since any increasing continuation goes through at most \(\delta+2\) fours and can only leave the fours at \(w\). Then \(w\) retains at least \(W-B\) even after absorbing both deficits \(2B-A\) of a triangle or the smaller possible block cost in a diamond. Its neighbor needs at most \(3B-A<W-B\).

Otherwise that neighbor is a nonpeak. A prefix to \(w\) entering from inside the block can continue for at least two more vertices using this neighbor and a higher successor, so has order at most \(q-2\). At a diamond it has at most six vertices anyway. Every prefix arriving from outside the block extends by \(\delta\) vertices within the block. We conclude
\[
                         g(w)=q-\delta .
\]
Thus every output from \(w\) into the block or to a higher vertex uses at most \(q-g(w)\) vertices after \(w\).

## The radius

For an ordinary vertex \(v\) of \(T\), let \(t_v\) be the largest prefix order of a lower neighbor, zero if there is none. At the special leaf let \(t_w\) be the largest number of predecessors on an entrance from the deleted block. For every \(v\) in the tree we have
\[
       g(v)=1+\max_{u\in T}\big(t_u+d(u,v)\big).
\]
Indeed every entrance can be continued along a simple tree path, and each prefix arises in this way, possibly shortened. At \(w\) the formula includes all paths from either side.

View tree edges as unit intervals. Minimize the maximum \(f(c)=\max_u(t_u+d(u,c))\) over this compact tree, and put \(R=f(c)\) at a minimizer. Call a maximizing vertex there a source. Either \(c\) itself is a source, or sources lie in at least two components of \(T\setminus\{c\}\). Otherwise moving a short distance towards all sources decreases the maximum, since there are finitely many other vertices. A source at \(c\) or on the opposite side from \(v\) realizes
\[
              g(v)=1+R+d(c,v)=q-r+d(c,v),\qquad r=q-1-R.
\]
The upper inequality follows from the triangle inequality. If \(c\) is interior to an edge, equality of the two source values and integrality put it at the midpoint. Thus \(r\) is an integer for a vertex center and a half-integer for an edge center.

Write \(d_v=d(c,v)\). Ordinary peaks have depth \(r\). All other vertices have depth at most \(r-1\), with \(d_w=r-\delta\) at the special leaf. A continuation leaving the tree at a vertex \(v\) uses at most \(q-g(v)=r-d_v\) further vertices. For an ordinary exit this follows from the strict increase, and for \(w\) we proved it above. Consequently at every vertex
\[
             s(v)\le 1+d_v+r\le1+2r,\qquad
             t_v\le R-d_v=D+2-r-d_v.                       \tag{2}
\]
In particular an ordinary nonpeak with a single-high cubic input has \(g=q-1\) and depth \(r-1\), by the unique-higher test.

## Credits

Adjust the balance at each leaf by adding \(W\), at each degree-three vertex by subtracting \(W\), and keep it at degree two. Call these adjusted amounts credits. Our target sum is \(2W=61\), since there are two more leaves than degree-three vertices. Degree-three vertices have nonnegative credit. At a peak leaf the credit is at least
\[
                    61/X+\sum_{\text{three inputs}}(C-\text{bill}).
\]
At each ordinary nonpeak \(v\) reserve one higher slot, accounting for the budget \(W\). For each of the \(3-\deg_T(v)\) remaining slots besides tree edges, the credit includes \(W\) less the lower bill, taken as zero if there is no lower bill there. This gives at least \(W-U=7.6+40z\) per slot. At a special leaf the total credit exceeds 35.

### When \(2r\ge D+1\)

At every peak leaf \(t_v\le1\), so no input costs more than 12.2. Its credit is therefore at least \(W+A-3(12.2)\ge15.9\). For \(N=|T|\ge7\) we are done, since the sum of \(3-\deg_T(v)\) over all vertices is \(N+2\), and \(7.6(N+2)>61\). If \(N\le6\), there is no peak leaf since \(r\ge5.5>N-1\). Unless there is a single-high cubic input, every ordinary vertex already has positive balance by \(2(12.2)<W\). If such an input occurs, its vertex has depth \(r-1\), so \(N=6,\ r\le6,\ D\le11,\ X\le64\). Now \((7.6+40/64)(N+2)>61\).

### When \(2r\le D-2\)

By (2), \(s\le q-4\) on \(T\), so bills at ordinary vertices cost at most \(B\). Thus each peak leaf has credit at least \(W+A-3B\ge16.2\) and each slot at an ordinary nonpeak has at least \(W-B=18.4\). Count one unit for each peak leaf, two for every other leaf and one for each degree-two vertex. Four units suffice, even at a special leaf which contributes more than 35 for its two units.
Only the following cases still need checking.

* For a peak and a nonpeak forming one edge, the special case has already been settled. Otherwise the nonpeak needs an input of order \(q-2\) to supply the peak. Its cost is at most \(-0.8\). Hence the balance of the nonpeak is at least \(W+0.8-B>3B-A\).
* On the three-vertex path with both leaves peaks, one leaf has a witness avoiding the other. The middle vertex thus has an input of order \(q-2\) and can pay both leaf deficits since \(W>2(3B-A)\).
* For three peak leaves at one center, each witness enters via another leaf with an input of order \(q-3\). The center has no lower slot. At least two leaves supply such inputs, and with only two they would be unable to avoid each other. Thus all three supply, each paying at most \(2B+7.9\). Now \(3(2B+7.9-A)<W\).

### Completing the tree when \(2r=D\) or \(D-1\)

Complete to a full tree about \(c\) with all leaves of depth \(r\). Use three children at a vertex center, or two each at the endpoints of a central edge, and two children elsewhere until depth \(r\). The number \(Y\) of final leaves is \(X\) for \(2r=D\), and for \(2r=D-1\) it is \(2X/3\) if \(D\) is even and \(3X/4\) if \(D\) is odd.

Each original peak leaf is one final leaf. Each other vertex has \(3-\deg_T(v)\) missing children. The added subtrees are disjoint, with
\[
               \lambda_v=2^{r-d_v-1}
\]
final leaves per missing child. The exponent is integral because the depths and \(r\) are either all integers or all half-integers with the same fractional part. The groups and the original peak leaves partition the final leaves. Each such group has size at most \(Y/3\) at a vertex center, and \(Y/4\) with an edge center. We allocate \(61/X\) per final leaf.
The original peaks afford this by their credits. At each ordinary missing child the allocation leaves strictly positive slack:

* If \(d_v=r-1\), only one final leaf needs payment, and \(7.6>61/48\).
* At smaller depths \(g(v)\le q-2\). A credit of \(W-6.875\) per slot exceeds \(61/3\). The only exception needing attention is a direct \(J\), which would force \(s(v)\ge q-2=D+1\). But \(1+d_v+r<1+2r\le D+1\), so even this is impossible.

At a special leaf the two missing groups together have \(2^\delta\le8\) leaves, so the credit leaves more than \(35-8(61/48)>61/3\) to spare. This proves the bound for \(2r=D\) and gives precisely the asserted zero case there.

### Paying for the difference of one

Suppose \(2r=D-1\). We still need
\[
                G=61(1-Y/X)=
                \begin{cases}61/3&D\text{ even},\\61/4&D\text{ odd}.\end{cases}
\]
A special leaf already covers this with strict slack. We may assume none. Every source \(v\) has
\[
                   t_v=R-d_v=r+3-d_v\ge3 .
\]
In particular it has an actual lower input of this order.

If a source is not a peak then it has at least one missing child. At depth \(r-1\) its supplying slot leaves at least \(W-7.9-61/48>G\). At depth at most \(r-2\), the supplying input has order at least five and \(g(v)\le q-2\), so costs at most zero. Use the one missing child corresponding to this input. If \(D\) is even the center is an edge midpoint and \(\lambda_v\le Y/4=X/6\). Otherwise \(\lambda_v\le Y/3=X/4\). In either case \(W-61\lambda_v/X\ge G\). Equality here would require a lower input of order at least five with two or more high neighbors. This belongs to an ordinary cubic path, whose own account is strictly positive.

It remains that all sources are peak leaves. Each witness at a peak leaf has to enter the tree via a source, by equality in the maximum formula. A supplying leaf cannot supply its own witness, since its entrance order is three and a simple path cannot return to the leaf. Hence there are at least two sources. If there were just two, all witnesses at either one would contain the other. They are nonadjacent so avoidance excludes this case. At least three distinct peak leaves therefore have a supplying input of order three. Each saves \(C-E=P\) or more. But
\[
                         3P\ge20.4>61/3\ge G .
\]
This proves the tree estimate. In this last radius case, a zero tree account would force an ordinary cubic path with strict surplus in its own account. In a global equality graph, ordinary paths are excluded by their strict accounts. Thus every component of the fours is a full tree of diameter \(D\), and every lower incidence at a leaf costs \(C\), as claimed.
