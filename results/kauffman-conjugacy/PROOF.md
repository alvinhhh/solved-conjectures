# Conjugacy with a free circle scalar

We use [Araújo et al., §1.2 and Problem 7.3](https://arxiv.org/pdf/2301.04252v3#page=50).
Here $K_n$ is the Kauffman monoid, with the nonnegative exponent
retained. Write $x=c^mD$ for a noncrossing matching on $n$ upper
and $n$ lower points. Multiplication stacks the first factor
above the second, adding the old exponents and one per new internal
circle. This is [Lau and FitzGerald, Theorem 2.1](https://doi.org/10.1080/00927870600651414).
We distinguish the Jones quotient $J_n$ where circles are erased.

Put $r_j(x)=\operatorname{rank}(x^j)$, the number of through strings,
and $e_j(x)$ equal to the stored exponent in $x^j$. Thus $r_0=n$,
$e_0=0$ and $e_1=m$. Use $s$ for the eventual rank and $t$ for
the eventual increment $e_{j+1}-e_j$. These can be computed
without generating an unbounded sequence.

The [distance formulas](CLASSES.md) below concern diagrams that
retain every internal circle. For partial matchings with the internal
components erased, see the separate [Motzkin theorem](MOTZKIN.md).

## Classification

For $K_n$, the criteria for two elements are as follows.

| Relation | Criterion |
| --- | --- |
| Unit | Equality |
| Natural | Same scalar and same reduced planar diagram from [the selection rule](NATURAL.md) |
| Primary, one step | [Complementary cuts with a nonnegative scalar balance](PRIMARY.md) |
| Primary closure and shift | Same $(s,t)$ |
| Left, Otto and zero-avoiding | Same $t$ |
| Similarity in every finite-dimensional representation over every field | Same $r_j,e_j$ for all $j$ |

The last row applies the representation condition itself to an infinite
monoid. The source states its linear-conjugacy criterion for finite
semigroups, with a separate convention for epigroups. The unrestricted
Kauffman monoid is neither. We prove the representation result directly.
Trace conjugacy in (1.10) of that paper is defined for epigroups,
and inverse-semigroup conjugacy in (1.7) has a separate domain.
We do not apply these as general definitions on $K_n$.

For $n=0$ there are just powers of the scalar. All comparisons in
the table reduce to equality. Below $n\ge1$.

## The power reduction

Split the matching at its $r$ through strings, giving
$x=c^muv$ with $u:n\to r$, $v:r\to n$ full-rank halves.
For $r<n$ pass to $z=c^mvu$ on $r$ strings, including the circles
in this product. Then
$$
 x^{j+1}=c^m u z^j v,\qquad
 r_{j+1}(x)=r_j(z),\qquad e_{j+1}(x)=m+e_j(z).
$$
The outer halves attach injectively to all boundary points of $z^j$.
Continue until reaching a full-rank object $c^t1_s$. This proves
existence of the two eventual values and shows that the entire
matching, after erasing stored circles, is constant for large
powers. The computation takes at most $\lfloor n/2\rfloor$ strict
reductions. The factorization method and eventual scalar behavior
have prior treatments in [Kauffman](https://arxiv.org/pdf/2609.34282v2)
and [paper 158](https://rstation.ai/problems/math/papers/158).
See [the profile calculation](PROFILES.md) for the simultaneous
classification of the two sequences.

The unit assertion follows because rank cannot increase and exponents
cannot decrease under multiplication. The primary assertions are
proved in [the cut and reduction argument](PRIMARY.md), which also
identifies $(s,t)$ with the annular closure data. The natural assertion
is proved [separately](NATURAL.md).

## Intertwining, with and without a lag

Use $xg=gy$ for the left condition. Then
$x^j g=g y^j$ for every $j$. In either product the extra number
of circles at one interface lies between zero and $\lfloor n/2\rfloor$.
Thus $e_j(x)-e_j(y)$ remains bounded. Their eventual increments
agree.

Conversely write the stabilized matching of $x$ as $ab$, split
through $s(x)$, so
$$
                    x^j=c^{e_j(x)}ab
$$
for all sufficiently large $j$. Computing the next power on the
left and on the right gives
$$
                    xa=c^{t(x)}a,\qquad bx=c^{t(x)}b .
$$
For the first equality, cancel the common scalar and strip off $b$
from the bottom. This is legitimate because each of its upper points
leads to a distinct lower point, and this attachment creates no
circles. The other equality follows by stripping $a$. The argument
also works for the empty intermediate row.

Write $a'b'$ for the corresponding matching for $y$. If $t(x)=t(y)$,
choose any circle-free rectangle $w:s(x)\to s(y)$. Such a matching
exists because both ranks have the parity of $n$. Then $g=awb'$
solves $xg=gy$. Interchanging the roles gives the reverse
intertwiner. This proves the criteria for left and Otto conjugacy.
Since multiplying by $c$ changes every element, $K_n$ has no
absorbing zero. The zero-avoiding relation agrees with Otto.

For shift conjugacy we also require $gh=x^k$, $hg=y^k$ for a
positive lag $k$, with $yh=hx$. Necessity of equal $t$ is already
proved. From $x^{j+k}=g y^j h$ and the reverse formula we obtain
equal eventual ranks. Conversely each primary step gives shift
witnesses of lag one, and two successive shifts compose by
multiplying the forward witnesses in order and the return witnesses
in reverse, adding their lags. Thus the primary paths already give
sufficiency.

## Representation criterion

We need that equal ranks and exponents imply $\mathcal J$-equivalence.
This follows from [Lau and FitzGerald, Theorem 5.1](https://doi.org/10.1080/00927870600651414).
Here is a direct verification of the required direction.

A full-rank upper half $u:n\to r$ with $r>0$ has a return
$q:r\to n$ with $qu=1_r$ and no stored circles. Peel off an
innermost adjacent hook, factoring through $n-2$ points. The first
half in this factorization has just that hook. Use for its return
the lower hook shifted one place in either available direction.
Their product is a three-vertex path and straight strings, hence
the identity with no loop. Such a shift exists since the current
size is at least three. Iterate, and reflect for lower halves.
Thus for two upper halves $u,u'$ of the same positive rank there
is a square $p$ with $pu=u'$, namely $p=u'q$.

For upper halves of rank zero, open one exposed outermost hook
of each to obtain halves $\tilde u,\tilde u'$ of rank two.
These have a common last factor, the cap $2\to0$, upon closing.
The positive-rank argument gives $p\tilde u=\tilde u'$ and so
$pu=u'$. The lower-half modification is independent by reflection.
This proves mutual two-sided ideal membership at equal rank and
exponent.

Suppose some $x^j,y^j$ differ in their rank or exponent. The sets
of diagrams of exponent at least $H$ and of rank at most $b$
are two-sided ideals. For an exponent difference take $H$ the larger
exponent. For a rank difference with equal exponents take $H$ larger
than that common exponent and include the rank ideal with $b$ the
smaller rank. In either case the ideal used has finite complement
and contains exactly one of $x^j,y^j$. The right regular action on
the vector space with basis the complement, sending entries into
the ideal to the zero vector, is a finite-dimensional representation.
One of the two powers acts as zero and the other does not, as seen
on the identity. The two original matrices cannot be similar.

Conversely equal profiles give a shift and $\mathcal J$-equivalent
powers. In any finite-dimensional representation, write the matrices
as $X,Y$ and the shift witnesses as $G,H$, acting on the right.
Each power of $X$ has the same matrix rank as the corresponding
power of $Y$, by the two-sided factorizations. On the eventual
images, $G$ and $H$ intertwine the two operators and map each
eventual image into the other. Their two composites are positive
powers of the respective invertible restrictions, so $G$ is an
isomorphism there. On the complementary eventual kernels the
operators are nilpotent. Their identical power ranks determine
identical nilpotent blocks over any field, since the drop at step
$j$ counts blocks of size at least $j$. Use the ambient dimension
as the zeroth matrix rank, even for nonunital representations. Together the two parts
give similarity. This is the same linear algebra underlying the
[finite criterion of Steinberg](https://arxiv.org/pdf/1807.09321).

Finally an element has some power in a subgroup if and only if
$t=0$. Indeed, all powers of a subgroup element have zero
exponent by multiplication with their inverses and the zero
exponent of the subgroup identity. Conversely when $t=0$ the
powers eventually become constant and hence idempotent. In
particular $c1_n$ rules out the epigroup hypothesis.
