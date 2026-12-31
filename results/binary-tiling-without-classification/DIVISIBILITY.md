# Reduction to weights divisible by four

Let $B$ be **any** set of 32 points of a binary eight-space $V$.
For $x\in V^*$ write
$$
 w(x)=|\{b\in B:x(b)=1\}|,\quad W(x)=32-2w(x),\quad
 S=\{x:W(x)\ne0\}.
$$

**Theorem.** If some weight $w(x)$ is not divisible by four, then
$S$ contains a linear three-space. We make no assumption that $B$
has an orthogonal partner.

We use two observations. On a subspace $H$ of the frequency space,
the restricted transform is the transform of the multiplicities $f$
of the projection of $B$ onto $H^*$. Thus if $H$ meets $S$ only
at zero these multiplicities are constant $32/|H|$.

Also, if $S\cap H$ contains no linear plane, then $f$ is an
indicator provided $\dim H\ge6$. Indeed $g=f-\mu$ for
$\mu=32/|H|\le1/2$ has mean zero, and $\sum g^3=0$ by expansion
in characters: three nonzero frequencies summing to zero would
form a supported plane. Consequently
$$
 0=\sum f^3-3\mu\sum f^2+2\mu^2\sum f
   =\sum f(f-1)(f+1-3\mu)+(1-\mu)(1-2\mu)\sum f .
$$
The summands on the right are nonnegative and the first sum is
strictly positive if any multiplicity exceeds one. In dimension
seven the second term is strictly positive too, forcing a plane.

If any weight is odd, $w\bmod2$ is nonzero linear. Its kernel
contains a supported plane by the preceding observation, and the
other coset lies entirely in $S$. Adjoining any point of that coset
proves the theorem.

## The quadratic

Assume all weights even, and put $q=w/2\bmod2$. This is a nonzero
quadratic since half the weight of an even word agrees modulo two
with the number of pairs of ones. Its polar form is denoted by
$\beta$, and $q=1$ implies membership in $S$. Let $r$ be the rank
of $\beta$ and $K=\{x:\beta(x,-)=0,\ q(x)=0\}$. Here and below,
a supported singular point means a **nonzero** $x\in S$ with $q(x)=0$.

The basic construction uses a supported singular point $x$ and a
plane in $x^\perp$ on whose three nonzero elements $q=1$. We call
such a plane anisotropic. Its span with $x$ lies in $S$.

Recall the elementary forms used here. Splitting into symplectic
pairs gives a nonsingular part of even dimension $r$ and a radical,
on which $q$ is linear. Each nonsingular pair is either hyperbolic
($ab$) or anisotropic ($a+b+ab$) in suitable coordinates. Two
hyperbolic pairs together contain an anisotropic plane: if their
paired bases are $e_i,f_i$, use $e_1+f_1$ and $e_1+e_2+f_2$.
Thus any nonsingular part of dimension at least four suffices to
find such a plane. Two anisotropic pairs are equivalent to two
hyperbolic pairs: split off the hyperbolic pair $e_1+e_2,f_1+e_2$
and use the sign sum $+4$ to see that the other pair is hyperbolic.
When the radical takes both values, one can adjust the two members
of any symplectic pair by a radical vector to prescribe their values.

### Rank at least six

Choose a nonsingular six-space $H$ for $\beta$. It must contain
a supported singular point. Otherwise on $H$, with $s=(-1)^q$,
$$
                 sW=64\,1_{\{0\}}-W .
$$
Use $\beta$ to identify $H$ with its dual and let $f$ again count
the projected points. Completing the square gives
$\widehat s=\varepsilon 8s$ for a sign $\varepsilon$ (also clear
from the three symplectic pairs). Taking transforms of the last
identity yields
$$
 \sum_{z\in H} f(z)(-1)^{q(z+t)}
               =\varepsilon\,8(1-f(t))\qquad(t\in H).
$$
Thus the weighted number of ones of $q(z+t)$ is divisible by four
for every $t$. Complementing all bits preserves this, since their
total multiplicity is 32. The same holds for $q(z)+\beta(z,t)$.
Subtract the weight of $q(z)$ and divide by two modulo two. We get
$$
           q(t)=\sum_z f(z)q(z)\beta(z,t) \pmod2 ,
$$
since the weight of $\beta(z,t)$ on the projected multiset is
$w(t)$. This would make $q$ linear on $H$, a contradiction.

For the supported singular $x$ just found, $x^\perp\cap H$ contains
a nonsingular four-space, by splitting off a symplectic pair
containing $x$. The basic construction applies.

### Rank four

If $K$ contains a supported nonzero point, apply the basic
construction. Otherwise the fibers of $B$ above $K^*$ are uniform.
Write $E=V^*/K$, so each fiber can be viewed after translation as a
subset of $E^*$. For each $u\in E$, the coefficients on the coset
over $u$ are the transform across the fibers of their individual
signed character sums. In particular a missed coset means each
fiber has sum zero at $u$.

If $q$ is nonzero on the radical, then $\dim E=5$ and the fibers
have size four. Every supported singular point would suffice,
as its orthogonal space contains a symplectic pair and the radical
allows adjustment of their values. Suppose none exists. Take one
fiber $C$. On $E$ we then have $s\widehat{1_C}=8\,1_{\{0\}}-\widehat{1_C}$.
Here $q$ on $E$ is a nonsingular four-variable quadratic plus the
last bit, so $\widehat s$ equals $\pm8$ at frequencies with last
bit one and vanishes elsewhere. Transforming again gives
$$
             \sum_{c\in C}\widehat s(c+z)=8-32\,1_C(z).
$$
For $z\in C$ this is $-24$, forcing each of the other three points
to differ from $z$ in the last bit. This cannot hold for all four.

Now $q$ vanishes on the radical, so $\dim E=4$ and each fiber
is a pair. In the elliptic case (one pair of each kind), the
orthogonal quotient by any nonzero singular point in $E$ is
anisotropic. Indeed one may split off a hyperbolic pair containing
that point and compare sign sums. Hence it suffices to hit one
nonzero singular coset. Otherwise every fiber difference would
evaluate to one on all five nonzero singular points. This is
impossible since they sum to zero: in hyperbolic and anisotropic
coordinates these are the two hyperbolic basis vectors and their
sum plus each nonzero anisotropic vector.

In the hyperbolic case identify $E$ with two-by-two matrices
with determinant $q$. The nine nonzero singular points form a
three-by-three array $ab^\mathsf{T}$ indexed by the nonzero
vectors in each two-space. Mark an entry if its coset meets $S$.
Each row and column has a mark, since its three points together
with zero form a plane whose inverse image has dimension six.
If three marks occupy distinct rows and columns, select a supported
lift of each. Each pair has polar pairing one (its sum has rank
two), so all pair sums and the triple sum have $q=1$. The three
lifts thus generate a supported three-space.

Otherwise by the three-by-three marriage condition two rows have
only one neighboring column. Their other four entries are unmarked
and form a basis of $E$, being products of two bases. Every fiber
difference evaluates to one on this entire basis, so it is the
same vector $v$ in all fibers. Then $B+v=B$, forcing $q$ to
vanish wherever $x(v)=1$ since $W$ does. A quadratic with zero
constant term vanishing on that affine hyperplane has the form
$(1+x(v))l(x)$ with $l$ linear, by separating the coordinate
$x(v)$. This contradicts rank four.

### Rank two or zero

If $q$ is nonzero on the radical and $r=2$, the quotient by $K$
has form $ab+c$. A supported nonzero point in $K$ suffices by
adjusting the symplectic pair. Otherwise $B$ has one point in
each fiber over $K^*$, and every coset of $K$ meets $S$ by
inversion of its nonzero sign vector. Lift the three nonzero
singular points $(1,0,0),(0,1,0),(1,1,1)$ to supported points.
Their pair sums and triple sum have value one, as required.

If $q$ vanishes on the radical and $r=2$, then $\dim K=6$ so $K$
has a supported nonzero point. This settles the anisotropic case.
For a hyperbolic pair $e,f$ we have $e+f+K\subset S$. If $K$
contains a supported plane, extend it by $e+f$. Otherwise the
projection onto $K^*$ is an indicator by the third-moment argument
above. Fix a supported nonzero $t\in K$. On $e+K$, the coefficients
are the transform of a signed function on $K^*$ whose square is
that indicator. The transform of its square at $t$ is $W(t)\ne0$.
Thus by convolution both $u,u+t$ are supported for some $u\in e+K$.
Likewise $v,v+t$ are supported for some $v\in f+K$. Then $t,u,v$
generate the desired three-space.

When $r=0$, $q$ is nonzero linear. As for the odd-weight case,
extend a supported plane in its kernel by a point in the other coset.
