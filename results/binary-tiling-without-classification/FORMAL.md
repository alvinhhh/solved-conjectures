# Formal arguments for the two direct proofs

[Overview](README.md) · [Imports and order-32 application](../../lean/BinaryTileAnswer.lean)

The namespace throughout is `BinaryTile`. Two arguments here use
equivalent forms of the corresponding steps in the written proofs.

## Disjoint quadratics

[Triangle](../../lean/BinaryTileTriangle.lean),
[Shear](../../lean/BinaryTileShear.lean) and
[Rank](../../lean/BinaryTileRank.lean) give another proof of the
polar rank step of [the sixteen-point proof](PROOF.md#three-elementary-tools).
A form consists of its value function and its alternating biadditive
polar form, with the quadratic addition law. Rank at least six is
expressed by three mutually orthogonal symplectic pairs.

For $q(x)=0$ one needs $a,b\in x^\perp$ with
$q(a)=q(b)=q(a+b)=1$. If the three pairs already lie in $x^\perp$,
use any two. Otherwise select a member $t$ with $B_q(x,t)=1$
and replace the vectors $u$ of the two other pairs by
$u+B_q(x,u)t$. The two pairs are now in $x^\perp$ and have
unchanged pairings. Within one pair choose an anisotropic member
of its span and a vector pairing to one with that member. If the
latter has value zero, add an anisotropic vector from the second
pair. This gives the desired triangle.

Suppose $p$ vanishes on the one-set of $q$. For $u=a,b,a+b$ one
has $q(x+u)=q(u)=1$, hence $p(x)+B_p(x,u)=0$. Adding the three
equalities gives $p(x)=0$. The reduction from the evaluation codes
to disjoint quadratics is in the written proof.

## Projection by a disjoint translate

[Character](../../lean/BinaryTileCharacter.lean) uses a finite table
of integer signs. The hypotheses are the character law, the values at
zero, the character sum at each point and $x+x=0$ in the ambient
group. These hold for the usual binary Walsh table by pairing
characters against a fixed character taking value $-1$ at a given
nonzero point. The points $a_i$ are indexed injectively. The formal
conclusion `LinearTile` gives an additively closed set containing
zero and, for each $x$, a unique index $i$ with $x+a_i$ in that set.
In a binary vector space this says exactly that the set is a subspace
and gives unique representations.

Put $N=|A|=2m$ and $|V|=2^jN$. The two inversion identities give
$|V|1_A(v)$ and $|V|r(v)$ by summing $\chi_s(v)W_A(s)$ and
$\chi_s(v)W_A(s)^2$ respectively, where $r(v)=|A\cap(A+v)|$.
For $s\ne0$ assume $W_A(s)\in\{0,m,-m\}$. The summand
$$
 (1-\chi_s(v))\big(W_A(s)^2-mW_A(s)\big)
$$
is a multiple of $4m^2=N^2$, also for $s=0$. Since $r(0)=N$ and
$N^2$ divides $m|V|$ when $j>0$,
[Divisibility](../../lean/BinaryTileDivisibility.lean) gives
$N^2\mid |V|r(v)$. Every positive $r(v)$ is therefore at least
the mean $N^2/|V|$. At zero it is strictly larger, so for some
$v$ it vanishes, as shown in [Average](../../lean/BinaryTileAverage.lean).

[Project](../../lean/BinaryTileProject.lean) doubles the set by this
disjoint translate. Its transform acquires a factor $1+\chi_s(v)$,
so the same hypothesis holds with doubled $m$. Induction on $j$
ends at the full group. [Lift](../../lean/BinaryTileLift.lean) turns a
complement $H$ of the doubled set into $H\cup(H+v)$ for the original
set. This is the [short projection argument](ORDER32.md#a-short-projection-argument)
carried out inside a fixed group. The final application uses
$W_A(s)=32-2\operatorname{wt}_A(s)$, weights divisible by eight,
and the spanning hypothesis that every nonprincipal weight is
strictly between 0 and 32.

## Integer bound and rank-one diagonals

[Moment](../../lean/BinaryTileMoment.lean) takes the moment identities
and support constraints of the [fourth-moment argument](ORDER32.md#a-fourth-moment-forces-a-small-cubic)
as hypotheses. It sums $5k\le k^2+6$ on the supplied indices
and deduces $w\le40$. With $w\ge32$, $w+4m_A=112$ and
$w^2+8192=256w+32p$, it forces $w=p=32$. Derivation of the
identities and identification of the resulting flat are on paper.

[Diagonal](../../lean/BinaryTileDiagonal.lean) establishes the
[common diagonal step](ORDER32.md#removing-mixed-terms). It starts
with factorizations $(x,y)\mapsto n_i(x)m_i(y)$ into additive
binary forms, allowing the zero map. A nonempty common one-set
of two linear forms forces any other linear form identically one
there to equal one of them. Thus three distinct normals, or one
zero normal, force the common diagonal to vanish. Every product
then vanishes even off the diagonal. The section geometry giving
these factorizations and the subsequent removal of mixed terms
are part of the written proof.
