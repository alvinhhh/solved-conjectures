# A geometric derivation of the cover counts

The numbers of covering **sets** of six, seven and eight directions
are respectively
$$
             210,\qquad 5\,070,\qquad 65\,820.
$$
We give an enumeration by hand, classifying the inclusion-minimal
covers of size at most eight along the way. This independently
gives both the multiset count and the ordered count used in the
[affine enumeration](COUNT.md).

## The line model

Use projective three-space over $\mathbf F_2$. Its points are the
15 nonzero vectors of $W=\mathbf F_2^4$, its lines are the 35
two-dimensional vector spaces, and its planes are the 15 vector
hyperplanes. Choosing a point covers the seven lines through it.
Choosing a plane covers its seven lines. We must cover all lines.

Here is the elementary Klein correspondence identifying this with
the direction problem. On $\bigwedge^2 W$ take the quadratic form
$$
       z_{12}z_{34}+z_{13}z_{24}+z_{14}z_{23}.
$$
It is the sum of three hyperbolic pairs. The same holds for $Q$
in the [structural proof](PROOF.md). Indeed take a basis of a
generator and choose a polar dual triple. Adding generator basis
vectors to the dual triple can first kill the off-diagonal mutual
pairings, one per entry above the diagonal, then the quadratic
values, one per diagonal entry. In this basis $Q$ is split as
claimed.

A line spanned by $u,v$ gives $u\wedge v$, independent of the basis
since the only nonzero determinant is one. Its six minors satisfy
the displayed quadratic by expansion. The line is recovered as
the kernel of $w\mapsto w\wedge u\wedge v$, so the 35 lines exhaust
the nonzero singular vectors. For a point $u$ and a plane $D$,
the three-spaces $u\wedge W$ and $\bigwedge^2 D$ represent the two
types of seven-line sets. These 30 different three-spaces exhaust
the generators. Indeed, the lines represented by any generator
meet pairwise, since the polar pairing is the determinant of the
four spanning vectors. Fix two lines meeting at $p$ and spanning
a plane $D$. Any family line missing $p$ lies in $D$ and excludes
every line through $p$ outside $D$. Thus all seven lines are in
$D$ or all seven pass through $p$.

Two generators of opposite types are
neighbours in [the flat calculation](FLATS.md) precisely when the
point is on the plane.

Write $X$ for the chosen points, $B$ for the chosen planes and
$a=|X|$, $b=|B|$. By duality take $a\le b$. Any plane containing
no chosen point must be chosen if $b<7$, since every other plane
covers only one line of that plane. The dual rule holds for points
when $a<7$. Six choices are necessary, and by the
[six-cover calculation](FLATS.md) equality means two points and
the four planes avoiding both, or the dual configuration.

The minimum case is classical. Eisfeld, Storme and Sziklai
classify minimum covers over arbitrary finite fields in
[Minimal covers of the Klein quadric, Theorem 2.3](https://doi.org/10.1006/jcta.2000.3157).
Their Remark 2.1 credits Bose and Burton for covers of just one
type. We give binary arguments here to count also the larger
covers through size eight.

## No chosen point

The complement of $B$ in the dual space is a set without a line,
of size at least seven. It spans dimension four. Indeed a nonempty
set without a line is disjoint from its translate by any member
and so occupies at most half its vector span. Pick a basis in it.
No weight-two vector can occur. If the weight-four vector occurs,
no weight-three vector can occur and the size is at most five.
Thus all its vectors have odd weight and it lies in an affine
hyperplane of size eight. The corresponding seven planes through
a point already cover all lines. The only minimal covers in this
case have size seven. There are 15 choices and 15 duals.

## One chosen point

We first show $b=7$. In the dual write $P$ for the vector hyperplane representing
the chosen point. Split the complement of $B$ into $K$ inside $P$
and $U$ outside. Any line in this complement must lie entirely in
$P$, precisely the condition
$$
           K\cap(U+U)=\varnothing .
$$
The set $U$ is nonempty. Since $|K|+|U|\ge 8$ and
$|U+U|\ge |U|$, equality holds throughout, giving $b=7$.
A translate of $U$ through zero is contained in $U+U$ and has
the same size, so is closed under addition. Thus $U$ is a coset
of a subspace $T\le P$, and $K=P\setminus T$.

For $|T|=8$ the chosen dual points form the plane $P$. For
$|T|=4$ they form the plane spanned by $T$ and the other exterior
coset of $T$, omitting zero. Both give a smaller cover. For
$|T|=1,2$ the set $K$ contains a line, because its size is at
least six in a three-dimensional vector space. The chosen primal
point is therefore essential. All planes are essential since
$b<7$ would be impossible. For each chosen point there are eight
singletons and $\binom82=28$ pairs outside $P$. Including duals
gives $2\cdot15(8+28)=1\,080$ minimal covers of size eight.

## Two or three chosen points

For $a=2$ the four planes avoiding both points are forced, giving
a six-cover.

Suppose $a=3$. If $X$ is a line $L$, the lines still to cover are
the 16 lines disjoint from $L$. For each $p\in L$ the four planes
meeting $L$ only in $p$ partition those lines into four sets of
four. Planes from different groups share exactly one of these
lines. If no complete group is chosen, take an unchosen plane
in a group with the largest number $m$ of selected planes.
Its four disjoint-from-$L$ lines require four choices in the other
groups. This gives $m\le b-4\le 1$, hence at most three choices
in the groups, a contradiction. A complete group already gives
a six-cover with the other two points on $L$.

For $X$ noncollinear let $S$ be its plane. The four remaining points
of $S$ consist of a line $L$ of pair sums and the point $t$ equal
to the sum of all three members of $X$. The two planes through $L$
other than $S$ are forced. They cover $L$ and all lines meeting
$S$ precisely at a point of $L$. Only the four lines through $t$
outside $S$ remain to cover among lines missing $X$.

For clarity, for **any** $t\in S$ the four exterior lines at $t$
are the pairs of exterior points differing by $t$. They form an
affine plane of labels by quotienting the exterior coset by
$\langle t\rangle$. A plane other than $S$ through $t$ covers an
affine line of two labels. The six such planes give the six lines
of the label plane. Two lines are parallel exactly when the
corresponding planes cut $S$ in the same projective line.

A parallel pair covers all four labels. Its common line in $S$
through $t$ contains just one member of $X$. Together with the two
planes through $L$ this gives the four planes avoiding the other
two members of $X$, hence a six-cover. Without a parallel pair,
three lines are necessary and sufficient precisely when concurrent.
There are four choices of the common label. These covers are
minimal. The three planes each meet $X$ in a different single
point, so no two points of $X$ are avoided by four chosen planes.
All smaller covers with at most three points and at most five
planes would contain such a six-cover by the cases above.
There are $\binom{15}3-35=420$ noncollinear triples, giving
$2\cdot420\cdot4=3\,360$ minimal covers including duals.

## Four points and four planes

Suppose first $X$ is in a plane $S$. If the remaining three points
of $S$ are collinear, the two other planes on that line are forced.
The four selected points are precisely the points avoiding those
two planes, giving a dual six-cover. Otherwise each of the three
remaining points needs at least two selected planes other than $S$
through it, by the label-plane argument. Any plane other than $S$
contains at most two of the three points. Thus one of the three
lies on just two such planes. They must form a parallel pair,
cutting $S$ along a common line. A remaining point off that line
requires the other two choices to be a second parallel pair.
Their two lines of intersection with $S$ cover all three remaining
points. The two points of $S$ outside the union of these lines
belong to $X$ and are avoided by all four planes, giving a six-cover.

Otherwise use $X$ as the coordinate basis. The all-ones covector
defines a forced plane covering all lines of even-weight points.
Every other line avoiding $X$ consists of two weight-three vectors
and their sum. So the other three planes must cover the edges of
a complete graph on the four weight-three vectors by proper
cliques. These vectors $t_i=\mathbf1+e_i$ form a basis with
$t_i\cdot t_j=\delta_{ij}$, hence each proper vertex subset
specifies one plane by its intersection with these four vertices.

At least two distinct triangles are needed. If they omit vertices
$i,j$, respectively, the edge $ij$ is missing. Let $k,l$ be the
two complementary indices. Taking just that edge for the third
clique gives the covector $t_k+t_l=e_k+e_l$, since it vanishes
on $t_i,t_j$ and on neither remaining vertex. All three covectors
$t_i,t_j,t_k+t_l$ take the value one on both $e_k,e_l$, as does
the forced all-ones covector. Thus all four planes avoid those
two coordinate points, giving a six-cover. Otherwise
there are three distinct triangles. Their planes meet $X$ in three
different singletons, and only the forced plane avoids $X$. Thus
neither orientation of a six-cover occurs. Nor is there a seven-cover,
by the earlier cases. This gives four minimal choices per unordered
basis, or $(15\cdot14\cdot12\cdot8/24)\cdot4=3\,360$ covers.

## Removing multiple counts

There are 210 minimal six-covers, 30 minimal seven-covers and
$1\,080+3\,360+3\,360=7\,800$ minimal eight-covers.

Two distinct six-covers of the same orientation have union of
size at least nine. For distinct pairs of points, the planes
avoiding both pairs satisfy at least three independent equations
with right hand side one, or the equations are inconsistent.
Indeed a line among the points gives inconsistency. Thus at most
two planes are shared. Six-covers of opposite orientations can
fit together only in a $(4,4)$ cover, necessarily one per
orientation. Choose the two points of the first and then two
of the four planes avoiding them. These two planes determine the
four points avoiding both, including the original pair. This gives
$\binom{15}2\binom42=630$ double counts. Minimal seven-covers
cannot occur together or with a six-cover in at most eight places,
by their single-part description.

Consequently the counts of covering sets are
$$
 c_6=210,\quad c_7=210\cdot24+30=5\,070,\quad
 c_8=210\binom{24}{2}-630+30\cdot23+7\,800=65\,820.
$$
Filling eight places with repetitions gives $21c_6+7c_7+c_8
=105\,720$ multisets. For a six-cover one direction can appear
three times or two directions can each appear twice. Restoring
orders therefore gives
$$
 8!\left[c_6\left(\frac6{3!}+\frac{15}{2!2!}\right)
          +c_7\frac7{2!}+c_8\right]=3\,409\,560\,000 .
$$
