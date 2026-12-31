# Diameter at stable rank zero

In the Motzkin monoid on $n$ positions the stable-rank-zero class
has diameter $n$ for $n\ge2$. For $n=0,1$ it is a singleton.
We use the [compression, padding and two-cut conventions](POSITIVE.md)
of the positive-rank proof. A through edge goes from a top position
to a bottom position. Both rows are numbered from the left.

## Upper bound

Compress two rank-zero-in-the-limit diagrams $X,Y$ independently,
obtaining diagrams $X_i,Y_i$ of sizes at most $n-i$ for $0\le i\le n$.
Indeed every compression before reaching zero size decreases the size
by at least one. Continue with the empty diagram once zero is reached.
For $0\le i\le n$ put $X_i$ beside $Y_{n-i}$, in that order. The sum of
the sizes is at most $n$. Consecutive pairs differ by a rectangular
swap. If $X_i=ab$, $X_{i+1}=ba$ and $Y_{n-i-1}=cd$, $Y_{n-i}=dc$,
use the two side-by-side factors $a\oplus d$ and $b\oplus c$.
Padding their two objects with singletons makes this a path of at most
$n$ square swaps from $X$ to $Y$.

## A compact path across the cuts

Represent singletons by stubs, as in the two-cut construction. A
compact lifted path $C$ meeting a cut has two integer data. The
first, $b$, is the number of distinct lifted seams of that cut
meeting $C$. The second, $w$, is defined at one lifted seam.
Take the leftmost and rightmost hits of the entire orbit of $C$
on that seam. If they belong to $\tau^\ell C$ and $\tau^r C$,
put $w=r-\ell$. A different choice of lift or of seam shifts the
two indices equally. Evaluation and expansion at this cut preserve
the data because they preserve all seam hits with their order,
connections and deck translates. In particular a visible compact
path remains a path, including when it is reduced to two stubs
meeting at a single seam position.

In a two-sector drawing for one swap, consecutive cuts change $b$
by at most one. A connected path meets exactly the seams in its
height range, and the two families interleave. If the path disappears
at one cut, its $b$ at the other is at most one.

As long as both cuts see the path, $w$ also changes by at most one.
Here are the details, since intersections with a seam need not
be monotone along a path. Take $A_0,B_0,A_1$ in this order, and put
$\delta=\ell_B-\ell_A$. In the annulus take the two segments along
the cuts from the left boundary to their first hits on the projected
path. Connect the hits by the subarc of that path. This is a simple
arc between two points of the same boundary. The two segments have
disjoint interiors and neither interior meets the projected path.
That path is embedded because distinct translates of a compact
component in the cover are disjoint. The lift of the connecting
subarc beginning on $\tau^{\ell_A}C$ stays on the same lift, hence
the entire arc lifts from the boundary on $A_0$ to the boundary on
$B_{-\delta}$. Closing by the two possible boundary intervals gives
simple closed curves of windings $-\delta$ and $1-\delta$ in the
annulus. Each winding is $0$ or $\pm1$, so $\delta\in\{0,1\}$.
The same argument on the right gives $r_B-r_A\in\{0,1\}$.
Subtracting gives $|w_B-w_A|\le1$.

## Sharpness

Take the shift $i\mapsto i+1$ for $1\le i<n$, with the unmatched
positions singletons, and its left-right reflection. Both have
stable rank zero. The closure of each has just one path meeting the
seam, visiting all positions successively on consecutive lifted
seams. Thus $b=n$. For the shift, position $i$ on seam zero lies
on translate $1-i$ of the path beginning at position one there,
so $w=1-n$. Reflection gives $w=n-1$.

Track the initial path through successive swaps. If at any step
it ceases to meet the new cut, reaching $b=0$ takes at least $n$
steps. Otherwise it is still present at the final diagram and must
be its only visible path. Then the change of $w$ takes at least
$2n-2\ge n$ steps. This proves sharpness for $n\ge2$.
For $n=0$ there is only the empty diagram. At $n=1$ the sole
stable-rank-zero diagram consists of two singletons.
