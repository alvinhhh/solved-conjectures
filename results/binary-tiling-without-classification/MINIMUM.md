# How many partners can prevent a common linear complement?

Fix one of the two [exceptional sets](AFFINE.md). Among lists of
its partners with **no** common linear tiling complement, the least
possible length is

* two for the circuit,
* five for the tetrahedron.

Partners in these statements are unrestricted sets of size 32.
They may all be required to contain zero. In both cases even the
entire family has a common nonlinear complement.

Use the [description of all partners](PARTNERS.md). A three-space
works for a list if and only if it misses the union of the partners'
nonzero differences. Each proof finds complements in a single
horizontal space for all shorter lists, then constructs a list
whose differences obstruct even complements leaving that space.

## Two in the circuit case

In the six-space $H$ of even words of length eight modulo constants
let $q$ be half the weight modulo two. A partner consists of four
sections in the four cosets of $H$, each a coset of a totally
singular three-space. Thus its nonzero horizontal differences use at
most $4\cdot7=28$ of the 35 weight-four classes. Choose a missed
class $w$ and three positions among the four ones of a representative.
The three pairs on these positions form the nonzero elements of a
plane. Adding $w$ to any of the pairs gives another pair. Adjoining
$w$ therefore produces a three-space with just the one nonzero
singular element $w$. It works for this partner.

Use coordinates $H=\mathbf F_2^3\oplus\mathbf F_2^3$ in which
$q(u,v)=u\cdot v$. For completeness, start with a basis $e_i$ of
a totally singular three-space, which exists by the circuit count.
Choose $f_j$ dual under the polar pairing. Adding $e_j$ to $f_j$
as needed makes $q(f_j)=0$. For each $i<j$ add $e_i$ to $f_j$
as needed to kill its pairing with $f_i$. These adjustments preserve
the dual pairings and the quadratic values and affect no other
pair of distinct $f$'s. This gives the stated coordinates.

For $a\ne0$ in the three-dimensional coordinate space set
$$
 M_a=\{(u,ta): u\cdot a=0,\ t\in\mathbf F_2\}.
$$
These seven totally singular three-spaces cover the singular points,
by taking $a=v$ when $v\ne0$ and any nonzero $a$ perpendicular to
$u$ otherwise. Fix $b\ne0$ and take
$D=\{(sb,v):b\cdot v=0,\ s\in\mathbf F_2\}$.
It is totally singular and complementary to $M_a$ whenever
$a\cdot b=1$. Choose three distinct such $a$.

Make one partner by putting $D$ over zero in $V^*/H$ and the three
chosen $M_a$ over the other labels in a fixed splitting. Make a
second by using the other four $M_a$ over the four labels. Both
are partners by the independent choice of sections. Differences
of the first fill every nonzero coset of $H$ by complementarity.
Within $H$ the two partners together cover all singular points by
differences. This leaves only supported points for a possible
common complement. They contain no three-space.

## Five in the tetrahedron case

Write $q$ for the quadratic form on the four-dimensional label space
$U^*$ whose zero set is $Y$, and $b$ for its nondegenerate polar form.
A partner uses an isotropic direction plane $M$ for $b$. Its
horizontal differences are precisely $(q(y),y,0)$ for $y\in M$.
Here horizontal means $\beta=0$ in coordinates $(e,y,\beta)$.

With fewer than five partners some nonzero $h$ lies in none of
their planes, which have only three nonzero labels each.
Set $P=h^\perp$ for $b$. On $P$ choose a linear function $f$ such
that $q+f$ has zero set $\{0,h\}$. Indeed, take $h$ and two further
vectors forming a basis of $P$, with the last two paired to one
under $b$. This is possible since the radical of $b$ on $P$ is
$\langle h\rangle$. Specify $q+f$ on these three basis vectors
to have values $0,1,1$. Then it is one at the sum of the last two,
unchanged by addition of $h$. The graph of $f$ over $P$ in the
horizontal space is a common linear complement.

Take five isotropic planes $M$ partitioning the 15 nonzero labels.
To construct them, use symplectic coordinates $(r,s)$ in two
pairs of bits so $b((r,s),(r',s'))=r\cdot s'+r'\cdot s$. Such
coordinates follow by splitting off a pair of vectors paired to one
and then taking another such pair in its perpendicular. Use the
vertical plane and the four graphs $s=Ar$ with
$$
 A=0,\ I,\ J,\ I+J,\qquad J=\begin{pmatrix}0&1\\1&1\end{pmatrix}.
$$
The matrices are symmetric and all nonzero differences are invertible.

For each $M$ let $a_M+M$ be its unique coset disjoint from $Y$.
Take the partner
$$
 A_M=\{(q(y)+c(\beta),y+\beta(v)a_M,\beta):\
                       y\in M,\ \beta\in L^*\},
$$
where $v$ is the fixed nonzero tetrahedron sum, and $c$ is the
indicator of a single nonzero point of $L^*$. These are normalized
partners by the description in [the count](PARTNERS.md).
Every nonzero $\delta\in L^*$ gives both values of
$c(\beta)+c(\beta+\delta)$ as $\beta$ varies. Thus at last
coordinate $\delta$ the differences of $A_M$ give **both** bits
over each label in $\delta(v)a_M+M$, using linearity of $q$ on $M$.

For $\delta(v)=0$ with $\delta\ne0$ the five planes cover the label
space. For $\delta(v)=1$ the five empty cosets cover all labels
outside $Y$. Indeed, for $z\notin Y$,
$$
                \sum_M |(z+M)\cap Y|=6,
$$
since each of the six nonzero differences $z+y$ with $y\in Y$
belongs to exactly one plane. Each summand is zero or two, so
precisely two planes give a coset missing $Y$ at $z$. Horizontally
the five planes cover all the nonzero unsupported points too.
Hence every element outside the Walsh support is a difference in
some member of the list. Again no supported three-space exists.
