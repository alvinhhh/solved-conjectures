# All partners and all common complements in the two exceptional classes

Use the coordinates and notation of [the affine-section theorem](AFFINE.md).
A partner $A$ has size 32 and avoids all nonzero differences in $S$,
the Walsh support of $B$. A common complement $T$ tiles with every
partner. The difference coverage proved there gives the equivalence
$$
 T\text{ is a common complement}\quad\Longleftrightarrow\quad
 |T|=8\quad\text{and}\quad T+T\subseteq S.
$$
In fact the coverage already holds using only **linear** partners.
In the second construction one may take the bits $c_\beta$ there
to be a linear function of $\beta$, since to realize a specified
difference at nonzero $\beta$ one only needs to prescribe its value
there. In the first construction the partners used were already linear.

Here are the counts in fixed coordinates. A normalized set contains
zero. No equivalence relation is imposed.

| Construction | All partners | Normalized partners | Linear partners | Common complements | Normalized common complements |
|---|---:|---:|---:|---:|---:|
| Circuit | $240^4$ | $30\cdot240^3$ | $1920$ | $256$ | $8$ |
| Tetrahedron | $15\cdot4\cdot2^8$ | $1920$ | $120$ | $1024$ | $32$ |

## The circuit

Fix a splitting of $V^*$ over $H=K^\perp$. In any one of its four
cosets, each nonzero difference within a partner has weight four
in the model of even words modulo the constant word. On the
six-space $H$ the function $q(w)=\operatorname{wt}(w)/2\bmod 2$
is well defined, with polar pairing the ordinary dot product.
That pairing is nondegenerate since on even words the radical is
exactly the constant words. Translate a nonempty section of a partner
to contain zero. Now $q$ vanishes on its members and their sums in
pairs. Hence the members span a totally singular space of dimension
at most three, by the pairing. Each section has at most eight points,
so all four are full cosets of totally singular three-spaces.
Conversely any four such choices work independently because the
support is contained in $H$.

There are 30 such three-spaces. For an ordered basis the first
weight-four class has 35 choices. A second one must meet the first
in two places, giving $\binom42^2/2=18$ choices. These representatives
cut the eight places into four cells of size two. A weight-four word
meeting both in two places either is their sum up to complement or
takes one position in each cell, giving $2^4/2=8$ choices for a
third independent class. Division by the $7\cdot6\cdot4$ ordered
bases proves the count. Each direction has eight cosets. A linear
partner uses a single direction $D$, and over the two-dimensional
space $V^*/H$ it selects the graph of a linear map to $H/D$.
This gives $30\cdot2^6$ possibilities.

A normalized common complement consists of zero and seven pairs
of positions, mutually intersecting. They must be the seven edges
at one position. Indeed if two edges meet there and a third avoids
it, the three form a triangle and no fourth edge can meet them all.
Thus there are eight choices.

## The tetrahedron

Use $(e,y,\beta)$ as in the construction. The function
$q(y)=1+\lambda(y)$ off zero, extended by $q(0)=0$, has zero set
$Y$. In the basis $y_1,\ldots,y_4$ it is $\sum_{i<j}t_it_j$ on
coordinates $t_i$, by evaluating on the five possible weights.
Its polar form $b$ is nondegenerate, since the matrix with zeros
on the diagonal and ones off the diagonal squares to the identity
over $\mathbf F_2$.

In a fixed $\beta$-fiber of a partner no label $y$ repeats because
$\xi$ is supported. Translate the fiber to contain $(0,0)$ in
the first two coordinates. The bit above $y$ must be $q(y)$,
and the same difference rule between any two points forces
$b(y,y')=0$. The labels therefore span an isotropic space for $b$
of dimension at most two. Each of the eight fibers must have four
points. Its labels fill an affine isotropic plane and the bits are
fixed up to a common flip.

For fibers with opposite values of $\beta(v)$ all sums of labels
must lie outside $Y$. If the direction planes are $M,M'$, this
makes $q$ constant one on a coset of $M+M'$. Taking two differences
shows $b$ vanishes on $M+M'$. Thus $M=M'$, and comparison across
the two groups gives a single direction throughout. There are
$15\cdot6/(3\cdot2)=15$ such planes, choosing a nonzero vector
and then a second outside its span in its perpendicular. The
restriction of $q$ to $M$ is linear, and nonzero because $Y$
contains no plane. Consequently $|M\cap N|=1$.

There is exactly one coset $a+M$ disjoint from $Y$ by the pair
argument in [the construction](AFFINE.md). All fibers with
$\beta(v)=0$ must therefore use the same coset of $M$ and all the
others its shift by $a$. Conversely these conditions suffice because
different fibers of the same parity have no restrictions between
them. This gives four initial coset choices and eight independent
bit flips. Normalization fixes the initial coset and one flip. With
representatives $0,a$ fixed, the linear partners are precisely
$$
 \{(q(y)+c(\beta),y+\beta(v)a,\beta):y\in M,\ \beta\in L^*\}
$$
for $c$ linear. Indeed $q$ is linear on $M$, so additivity is
equivalent to that of $c$. This gives $15\cdot8$ linear partners.

For a common complement the projection to $\beta$ uses at most
two labels, because every difference between distinct labels
must take value one on $v$. In one fiber either the two lifts
over a single $y$ occur with no other point, or the $y$ labels
are all distinct. Indeed at a nonzero horizontal difference of
labels only one bit is supported. In the latter case translate
one point of the fiber to zero. The remaining $m$ points have
bits $1+q(y)$, and every pair of distinct remaining labels has
$b(y,y')=1$ by the horizontal sum rule. Their pairing matrix has
rank at least $m-1$, being the identity plus a rank-one matrix,
and at most four. Hence the fiber has size at most six.

Two fibers are therefore necessary. All cross sums of their
$y$ labels lie in $Y$. For any $d\ne0$, $Y\cap(Y+d)$ has size two
by uniqueness of pair sums. If each fiber has at least two distinct
labels, the other has at most two, giving at most four points total.
It follows that one fiber consists of both bits over one label $h$
and the other consists of six points above $h+Y$. Their bits are
determined up to one common flip, and both choices work by the
explicit eight-point example in [the construction](AFFINE.md).

In a normalized complement the two last coordinates are $0$ and
one of the four $\beta$ with $\beta(v)=1$. If the origin is in
the two-point fiber, then $h=0$ and the flip is free. If the origin
is in the six-point fiber, then $h\in Y$ and the flip is fixed.
This gives $4(2+6)=32$ choices. For either construction double
counting a common complement with a marked member multiplies the
normalized count by $256/8$ to get the total.

## Finite verification

[check_cut.py](check_cut.py) constructs one representative of each
type and computes its full Walsh transform. It tests the displayed
common complement of each type, excludes a supported three-space
and computes the number of linear partners and the union of their
nonzero differences. The enumeration uses the 97,155 reduced row
echelon bases in each of dimensions three and five. Run it with
`python3 -IB check_cut.py`. The counts of nonlinear partners and
all common complements follow from the proof above.
