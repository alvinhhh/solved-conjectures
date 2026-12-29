# Two short consequences of the cover

Use the notation of the [classification](PROOF.md).

## Periods

Every exceptional domain has trivial period group. A period with a
nonzero vertical component would pair the eight layers by translation.
The members of each pair would have the same direction. Four
directions can cover at most 28 of the 35 required points.

A horizontal period $h$ would lie in every direction and so be polar
orthogonal to their union. For $h\ne0$ the polar hyperplane has
32 elements, fewer than the 36 points in $\{0\}\cup Z$. Hence
$h=0$. This proves the period assertion in the [count](COUNT.md)
without enumeration.

## An alternative quotient argument

The appeal to the dimension-eight result in the first reduction
can also be replaced by the elementary steps of the proof. Suppose
$\sigma=\sum_{t\in T}t$ is nonzero and quotient by its span. The
projected eight labels are distinct and now sum to zero. They
complement the projected 32-point set in dimension eight.

If the affine dimension $r$ of the labels is at most five, the
support argument in the proof supplies a dual space of dimension
$r-3$ on their span. Its inverse image in the dual of the quotient
has dimension $8-r+r-3=5$. The annihilator therefore gives a
three-dimensional subspace complement in the quotient. Otherwise
$r=6$ and the labels are an affine circuit. The projected domain
has four affine layers in the resulting six-dimensional horizontal
space. Together their directions miss at least seven points of $Z$.
Choose one of these and use the horizontal three-space meeting
$Z$ at that point alone, as constructed in the proof. This again
gives a subspace complement. Lifting a basis in either case gives
a subspace complement upstairs because the domain is invariant
under translation by $\sigma$.
