# Two planes and a quadratic graph

All spaces and functions below are binary. Write $q(x)=x_1x_2$ on
a two-space and $b$ for its polar form. Use coordinates $(j,u,w,z,r)$
of dimensions $1,2,2,2,1$. Consider the 32-point set
$$
 B=\{(0,u,0,z,q(u)+q(z))\}\ \cup\
   \{(1,0,w,z,q(w)+q(z))\},
$$
where the indicated two-space variables range freely. We call this
the split example. It has a common nonlinear tiling complement for
all its orthogonal partners and no common linear one. We give all
partners and common complements, then determine the smallest lists
that prevent a common linear complement.

## Support

Use dual coordinates $(i,h,k,p,t)$ in the same order, and call $t$
the parity. The Walsh support $S$ consists exactly of the following.

* The origin.
* Even points with $p=0$ and exactly one of $h,k$ nonzero. Either
  $i$ is possible.
* Odd points with $i=Q(h,k):=q(h)+q(k)$, for every $p$.

Indeed at even points the coefficient is
$16[ p=0 ] ([ h=0 ]+(-1)^i[ k=0 ])$. At odd points it is
$4(-1)^{q(p)}((-1)^{q(h)}+(-1)^{i+q(k)})$ by summing the
quadratic on a two-space. The two nonconstant magnitudes are
16 and 8, with counts 12 and 64 respectively. The smaller side
of every magnitude-16 cut uses two of the four $u$'s or two of
the four $w$'s in one half. It cannot be affine, since restricting
further to one of these values gives the graph of $q$ up to a
constant. This distinguishes the example from the two in
[the affine-section theorem](AFFINE.md).

An orthogonal partner is a 32-element set $A$ in the dual with
$(A+A)\cap S=\{0\}$. A common complement is an eight-point set $T$
that tiles with every partner. By size, tiling here means
$(A+A)\cap(T+T)=\{0\}$.

## All partners

**One parity.** In a fixed $(t,p)$ section of $A$, distinct
$(h,k)$ must differ in both coordinates. There are at most four
such pairs, and both bits $i$ can be used. For a partner of one
parity all four sections must attain eight. Thus one takes any
permutation $k=\pi_p(h)$ independently in each, with both bits.
Every choice works. Each permutation on a binary two-space is
affine, as there are $4\cdot6=24$ affine bijections.

**Both parities.** If both occur, no section can use both bits at
one pair, by comparison with any point of opposite parity. Thus
all eight sections have four points. For a pair $(h,k)=x$ and its
bit $i$ in an even section and $(h',k')=y$ with bit $i'$ in an odd
section, the condition is
$$
 (i+Q(x))+(i'+Q(y))=1+\langle x,y\rangle ,
 \qquad \langle (h,k),(h',k')\rangle=b(h,h')+b(k,k').
$$
Taking rectangular differences, the spans of all pair differences
within the even parity and within the odd parity are orthogonal.
Each contains the two-dimensional direction of a permutation graph,
so each has dimension two. A permutation direction
$D_M=\{(h,Mh)\}$ for an invertible linear $M$ is its own orthogonal
complement, since every invertible two-by-two binary matrix preserves
$b$. Consequently each parity uses just one coset of the same $D_M$,
repeated over every $p$. The displayed condition fixes the bits
up to simultaneous complementation. It is consistent, as the
pairing on these two cosets has zero rectangular differences.

After translating to contain zero we can describe this partner
as a linear space. Take all $p$ freely. The even section uses
$(h,Mh)$ with bit
$$
 i=q(h)+q(Mh)+b(Mh,d),
$$
a linear function since the polar terms cancel. The odd section is
its translate by $(1+q(d),0,d,0,1)$. This follows by taking the
odd point above $(0,d)$ and then using the displayed condition.
Conversely these choices give partners for all six $M$ and all four
$d$.

Here and below normalized means containing zero, with counts in fixed
coordinates.

| Partners | Total | Normalized | Linear |
|---|---:|---:|---:|
| One parity | $2\cdot24^4$ | $6\cdot24^3$ | $6\cdot16$ |
| Both parities | $6\cdot4^2\cdot2$ | $6\cdot4$ | $6\cdot4$ |

For the first linear count the permutations have the form
$Mh+Lp$ with $L$ an arbitrary linear map of two-spaces. In the
second total the factors besides six select two cosets and the
common bit choice.

## Common complements

Even just the linear partners cover by differences every point
outside $S$. For even points with $p\ne0$ choose $L$ freely to
realize the desired pair, and for $p=0$ use $Mh=k$ when both are
nonzero. Both bits at the zero pair are automatic. For odd points
use $d=k+Mh$ in the mixed construction. It follows that a set of
eight points is a common complement precisely when $T+T\subseteq S$.

Within a parity of $T$ the value of $p$ is fixed, the pairs are
distinct and they agree pairwise in at least one coordinate. They
all lie on a row or a column, since two distinct pairs agreeing in
one coordinate force that coordinate for every third pair. Thus
there must be four points of each parity. Their varying coordinates
must be opposite. Indeed across parities we need $i+i'=Q(x+y)$, so
the two directions are orthogonal by rectangular differences.
Each coordinate two-space is nondegenerate and they are orthogonal
to one another. Conversely take one full row and one full column,
one in each parity, assign $p$ freely in each and choose the bits
by this equation. There are two choices, as the right hand side
is the sum of a function of the row variable and a function of
the column variable. This gives $2\cdot4^2\cdot4^2\cdot2=1024$
complements, of which $1024\cdot8/256=32$ contain zero by
translation. None is linear, since its bit on the even section
is a translate of $q$ plus a constant. In particular $S$ contains
no linear three-space.

## How many partners are needed?

**The sharp minimum is five for arbitrary partners and six for
linear partners.** One may translate each partner independently
without changing its differences.

Every list preventing a common linear complement must cover every
unsupported odd point $\delta=(i_0,h_0,k_0,p_0,1)$ by differences.
Indeed put $\ell(0)=0$ and $\ell(h)=1+q(h)$ off zero, which is linear.
The supported even plane
$$
 E=\{(b(h,h_0)+\ell(h),h,0,0,0):h\in\mathbf F_2^2\}
$$
and its translate by $\delta$ form a three-space with only $\delta$
outside the support. For nonzero $h$ the offset $1$ in
$i_0=1+q(h_0)+q(k_0)$ is canceled by the $1$ in $\ell(h)$.

Each mixed partner covers one matching $k=Mh+d$ of the 16 odd pairs,
with all $p$ and the unique unsupported bit. So at least four mixed
partners are needed. At least one single-parity partner is needed too,
since all mixed difference spaces miss the nonzero elements of
$\{(i,h,0,0,0)\}$. This proves the lower bound of five.

Four mixed partners with fixed $M$ and all offsets cover every
unsupported odd point. For a fifth take a single-parity partner whose
four permutations are the three powers of an order-three linear map,
one repeated. The three powers act transitively on the three nonzero
vectors. At $p=0$ this covers all unsupported even differences,
including the bit at zero. For each nonzero difference of $p$'s
some pair of sections has different powers. Their sum as linear
maps is invertible, so every pair difference $(h,k)$ is possible
with either bit. This proves sufficiency. For six linear partners take
the same four mixed ones with $M$ the identity. They cover both bits
over $(h,h)$ for $h\ne0$ at every $p$, by varying $d$. Use the other
two powers for two single-parity linear partners with $L=0$. They
cover both bits at $(0,0)$ for all $p$, and both bits for the other
two choices of nonzero $k$ at each nonzero $h$. To see that this
suffices, project a putative common linear complement by dropping $p$.
The projection is injective by the coverage at $(0,0)$. All its
nonzero points must lie in the support with $p=0$ by the coverage
just proved, impossible for a three-space.

Finally, if five linear partners sufficed, four mixed matchings
would partition the 16 pairs. Their linear parts agree on some
fixed nonzero $h_*$. Indeed for any two distinct parts their sum
is singular, or the matchings would intersect. After composing on
the left by the inverse of one part, all the parts are the identity
or transpositions on the three nonzero vectors, since each relative
permutation has a fixed point. Two different transpositions cannot
occur, since their relative permutation is a three-cycle. This gives
$h_*$. The one single-parity partner at $p=0$ uses just one further
image of $h_*$. Take a nonzero $k_*$ missed by these images. On
$U=\langle(h_*,0),(0,k_*)\rangle$, $Q$ is linear. Take the even
graph of $i=Q(x)$ for $x\in U$, $p=0$, and its translate by
$(0,0,0,0,1)$. Its odd points are supported, and the only possible
unsupported even point is above $(h_*,k_*)$, missed by the list.
This gives a common linear complement, a contradiction.
