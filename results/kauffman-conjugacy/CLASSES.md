# Diameter of every primary class

Use the [square reductions](PRIMARY.md) and the [single-circle width argument](DIAMETER.md). Here a class means a connected component of the graph of one-step primary conjugacy. Its diameter is the maximum of the shortest path lengths in that component.

Write $d=(n-s)/2$. The diameter of a nonempty class $(s,t)$ is

* zero if $d=0$;
* $2d$ if $s>0$, $d>0$ and $t=1$;
* $2d-1$ if $s>0$, $d>0$ and $t\ne1$;
* zero if $s=0$ and $n=2$;
* $d+\lfloor(d-2)/t\rfloor$ if $s=0$ and $n=2d\ge4$.

For $s=0,n>0$ one always has $t\ge1$. Full rank and the two-string rank-zero case are singletons. The second line is [the single-circle result](DIAMETER.md).

## Positive essential count

### Upper bound when $t\ne1$

Stop the reductions of [the reduction proof](PRIMARY.md) as soon as the smaller object has size $s$ or $s+2$. At most $d-1$ steps suffice. At size $s+2$ the current rank must be $s$, since it is at least $s$ and full rank is impossible. In either case write the element as $c^m u v$ through rank $s$. Then $v u=c^i 1_s$ with $i\in\{0,1\}$, since the eventual rank is $s$ and the interface has at most one hook on each side. Thus $m=t-i$. Embedding back into $K_n$ preserves this description, since $q_{n,r}p_{n,r}=1_r$.

For the two resulting elements $c^{t-i}u v,c^{t-j}u' v'$ we have $t\ge i+j$, including $t=0$. The square factors $c^{t-i-j}u v'$ and $u' v$ give these two products in opposite orders. The cost is at most $2(d-1)+1$.

### Lower bound for every $t$

Follow the leftmost essential circle $E$ and orient it to wind positively, from one seam to the next in the stacking direction. Its lift is a proper line preserved by the deck translation, which advances along the oriented line. At seam $i$ in the cover mark the leftmost and rightmost intersections $L_i,R_i$ with this line, ignoring all other components. Take all seam crossings transverse. The sequences $(L_i)$ and $(R_i)$ each increase strictly in the order along the line. This also holds for the interleaved seams of a two-factor drawing. Indeed the segments from the left boundary to the first hits are disjoint arcs on the left side of the line. They preserve order between the two boundary lines of that strip, by planar separation. The right side gives the other sequence. Equivalently, cutting the annulus along $E$ gives two annuli, each lifting to a strip.

Put $w=0$ when $L_0=R_0$. Otherwise set
$$
 w=k+\tfrac12\quad\text{where}\quad L_k<R_0<L_{k+1}.
$$
The line order and seam incidences are unchanged by the isotopies used in evaluating a product. No essential circle can be stored, and their left-to-right order is preserved.

In one primary step number the interleaved seams by all integers, even for the first cut and odd for the second. When both cuts have distinct extremes write
$$
 L_{2k}<R_0<L_{2k+2},\qquad L_{2h+1}<R_1<L_{2h+3}.
$$
Using $R_0<R_1<R_2$ and shifting the first inequality by a deck translation gives $k-1\le h\le k+1$. If $L_0=R_0$, then $L_0<R_1<L_2$, so the other value is $0$ or $\pm1/2$. The reverse case follows by exchanging cuts. Thus $|\Delta w|\le1$.

On the first $2d+1$ strings take the matching with top hook $(1,2)$, bottom hook $(2d,2d+1)$ and through strings $i\mapsto i-2$ for $3\le i\le2d+1$. Append $s-1$ straight strings and $t$ stored circles. Starting at position 1 on seam zero, follow the top hook to position 2, then backwards through the previous copies to positions $2j+2$ on seam $-j$ for $1\le j\le d-1$. The bottom hook leads to position $2d+1$ on seam $1-d$. The forward strings visit every odd position down to position 1 on seam 1. This uses all seam positions of the block once modulo translation, giving a single essential circle. In particular $L_0<R_{1-d}<L_1$ and $w=d-1/2$. Reflecting this block alone exchanges left and right on the same essential circle, hence negates $w$. The distance is at least $2d-1$.

## Zero essential count

Let $n=2d\ge4$, $e=\lfloor(d-2)/t\rfloor$ and $N=d+e$.

### Upper bound by simultaneous reductions

For $x$ write $X_i$ for the circle-free part after $i$ rectangular compressions, on $r_i$ strings, and $A_i$ for its number of visible closed components in the annulus. The stored count is $t-A_i$. At object zero continue with $1_0$ forever. Thus
$$
 X_i=u_i v_i,\qquad v_i u_i=c^{A_i-A_{i+1}}X_{i+1},
$$
where $u_i:r_i\to r_{i+1}$ and $v_i:r_{i+1}\to r_i$ cut through rank. The counts $A_i$ are nonincreasing. They are positive exactly at positive object sizes.

Every visible contractible circle uses at least one top hook. Otherwise, orient a through string downward if it has one. Every next passage into a rectangle must continue downward by a through string, contrary to contractibility. A circle with no through string uses hooks on both sides of the seam. Consequently $r_{i+1}\le r_i-2A_i$. In particular
$$
 r_i\le 2\max(d-i,0),\qquad (i+1)A_i\le d .
$$
Let $a$ be the first index of size zero. The square path to the common representative costs at most $a$ by [the reduction proof](PRIMARY.md) and at most $d-1$ by [the single-circle result](DIAMETER.md). Use $Y_j,\rho_j,B_j,u'_j,v'_j,b$ for $y$.

If $A_e=t$, the first $e+1$ reductions each remove at least $2t$ vertices. Since $(e+1)t\ge d-1$, the size after these steps is at most two. The common representative is reached in at most $e+1$ square steps, since a remaining size-two element is already the required one. Combining with the other endpoint's $d-1$ steps suffices. The same holds for $B_e=t$. Also, if $a+b\le N$ use the two ordinary paths.

It remains that $A_e,B_e<t$ and $a+b>N$. Then
$$
 A_i+B_j\le t\qquad(i,j\ge0,\ i+j=N-1).
$$
Indeed a violation needs both counts positive. If $A_i=t$, then $i<e$, while $j\le d-1$, a contradiction. The symmetric case is identical. Otherwise both counts must be at least two, implying $(i+1)+(j+1)\le d$, also impossible.

Let $\oplus$ denote horizontal juxtaposition. At stage $i=0,\ldots,N$ use
$$
 Z_i=c^{t-A_i-B_{N-i}}(X_i\oplus Y_{N-i}),\qquad
 m_i=r_i+\rho_{N-i}.
$$
The preceding inequality and monotonicity give nonnegative exponents, with the endpoints using $A_N=B_N=0$. Each $m_i$ is positive by $a+b>N$, even, and at most $n$ by the size bounds and $N\ge d$. The endpoints are precisely $x,y$.

For $0\le i<N$ put $j=N-i-1$. Take rectangular factors
$$
 F=c^{t-A_i-B_j}(u_i\oplus v'_j),\qquad G=v_i\oplus u'_j.
$$
Direct multiplication gives $FG=Z_i$ and $GF=Z_{i+1}$. To obtain square steps use
$$
 p_{n,m_i} F q_{n,m_{i+1}},\qquad p_{n,m_{i+1}} G q_{n,m_i}.
$$
These link the fixed embeddings $E_{n,m_i}(Z_i)$ and $E_{n,m_{i+1}}(Z_{i+1})$. Thus the path takes $N$ steps.

### Two measurements of one contractible circle

In a square step, identify the $t$ contractible circles on both sides using the common two-sector drawing. A circle missed by a cut corresponds to one stored unit at that cut. Stored units of factors give stored units on both sides. Across successive steps choose any bijection of indistinguishable stored units at an intermediate vertex. Visible components match by the boundary-fixing isotopy of the evaluated matching. Thus individual circles can be followed along a path, although no canonical identification of stored units is needed.

For a visible circle $C$, let $b(C)$ be the number of distinct seams met by one lift of $C$, as in [the single-circle result](DIAMETER.md). Number the lifts by integers, increasing by one under the positive deck translation. On one fixed lifted seam let $\ell$ and $r$ be the **lift indices** of the leftmost and rightmost hits of $C$, ignoring other circles. Define $w(C)=r-\ell$. Changing the indexing origin or the lifted seam does not affect $w$. For a stored circle put $b=w=0$.

Both measurements change by at most one per step for each tracked circle. For $b$, the connected lift meets a consecutive block of alternating seams. If one cut misses $C$, then $b\le1$ at the other cut and $w=0$ there as only one lift can meet that seam. For $w$ when both cuts see $C$, take consecutive lifted seams $P_0,Q_0$ with $Q_0$ between $P_0$ and $P_1$. Put $\delta=\ell_Q-\ell_P$. In the annulus draw the two segments from the left boundary to the first hits of $C$ on the two cuts. Their interiors avoid the closed disk bounded by $C$, since they start outside that disk. Join their endpoints by a simple arc inside the disk. This gives a simple arc between the two left boundary points. Its lift starting at $P_0$ ends at $Q_{-\delta}$ because the joining arc stays in one lifted disk. Closing by either of the two boundary arcs gives simple closed curves with windings $-\delta$ and $1-\delta$. A simple closed curve in the annulus has winding $0$ or $\pm1$, so $\delta\in\{0,1\}$. The same holds for $r_Q-r_P$ on the right, proving $|\Delta w|\le1$.

One further fact is essential. If a visible $C$ lies inside a visible $D$ and $C$ stays visible at the next cut, then $D$ remains visible and still encloses $C$. Indeed nesting of the surviving curves is preserved by the evaluation isotopy. Every seam hitting $C$ must cross $D$ because the seam runs from boundary to boundary. This argument is independent of the placement of stored circles.

### Extremal examples

For an integer $a\ge1$ one can draw a contractible circle with $b=a$, $w=a-1$, and exactly $2a$ seam hits. In the universal strip with coordinates $(z,h)\in(0,1)\times\mathbb R$, seams $h\in\mathbb Z$ and deck translation $h\mapsto h+1$, take a thin closed disk around a straight segment of small **negative** horizontal slope $dz/dh$. Its ends are at heights $-1/4$ and $a-1+1/4$. Choose the slope so the segment stays away from the strip boundaries, and then the thickness so all its translates are disjoint and the horizontal slices at integer heights have disjoint, strictly ordered horizontal projections. This is possible since intersecting height ranges occur for only finitely many translates. The disk boundary meets seams $0,\ldots,a-1$ twice each. At seam zero the leftmost hit is on translate $1-a$ and the rightmost on translate zero. Reflection reverses the sign. Inside the disk one can place any finite number of disjoint thinner parallel disks spanning prescribed initial blocks of $1$ through $a$ seams, by shortening and slightly offsetting their axes and taking sufficiently small thicknesses.

For instance one can take the outer parallelogram
$$
 -\tfrac14\le h\le a-1+\tfrac14,\qquad
 \left|z-\left(\tfrac12-\lambda(h-(a-1)/2)\right)\right|\le\epsilon,
 \qquad \lambda=1/(4a),\quad 0<\epsilon<\lambda/4.
$$
For inner disks of width $e$ use heights $-1/8$ through $e-1+1/8$ and pairwise disjoint closed subintervals of the offset interval $(-\epsilon,\epsilon)$.

Cutting such configurations produces ordinary planar matchings, since all displayed circle boundaries cross the seam. A common increasing reparametrization puts the seam points in standard positions. Take $y$ with one reflected circle of width $d$ and $t-1$ stored units. Thus its visible circle has $w=1-d$. If $e=0$, take $x$ with one unreflected circle of width $d$ and $t-1$ stored units. Tracking the final visible circle backwards, if it was ever stored then at least $d$ steps are needed by $b$. Otherwise $w$ requires $2d-2\ge d$ steps.

If $e>0$, put $a=d-(t-1)e\ge e+2$. Take $x$ with one outer circle as above of width $a$ and $t-1$ inner circles of width $e$, with no stored units. The number of seam hits is $2a+2(t-1)e=n$. Track the final visible circle backwards along any path. If it was stored at some vertex, reaching that vertex takes at least $e$ steps from $x$ and at least $d$ steps from $y$, by $b$. Otherwise it was visible throughout and must have started as the outer circle. An inner circle staying visible would force the outer circle also to remain visible at $y$. Thus $w$ requires at least
$$
 (a-1)-(1-d)=a+d-2\ge d+e
$$
steps. This proves the matching lower bound in all cases. $\square$
