# Flats inside an exceptional domain

The domain determines the horizontal direction $H$ by the
[classification](PROOF.md). A **flat** is an affine subspace.
Write $m_U$ for the number of labels with direction $U$.

**Theorem.** The four-dimensional flats in the domain are precisely
the unions of two layers with the same direction. There are
$\sum_U\binom{m_U}{2}$ such flats. There are no larger flats.

This has a direct geometric proof. In particular a domain with eight
distinct directions has largest flat size eight. All other domains
have largest flat size sixteen.

## The two families of generators

Call two generators neighbours if they meet in a plane through zero,
of vector dimension two. Each plane in a generator has exactly one
other extension, as in the [construction](PROOF.md). Hence each
generator has seven neighbours.

For any fixed generator $X$, neighbouring generators $U,V$ have
intersection dimensions with $X$ differing by exactly one. Indeed
put $B=U\cap V$ and $d=\dim(X\cap B)$. Nondegeneracy and
$X^{\perp_\beta}=X$ give
$$
 \dim(X\cap B^{\perp_\beta})=1+d.
$$
The image of this intersection in $B^{\perp_\beta}/B$ is one
singular line. It is precisely one of $U/B,V/B$, proving the
claim. There is a path from $U$ to $X$ of length $3-\dim(U\cap X)$.
If $U\ne X$, take $x\in X\setminus U$. Then $U\cap x^{\perp_\beta}$
is a plane containing $U\cap X$. Adjoining $x$ to the plane gives a
neighbour with intersection dimension one larger.

Thus the neighbour graph has two parts, given by the parity of
distance to a fixed generator. Its regularity and the
[total of 30 generators](COVERS.md) give 15 generators per part.
Two different generators in the same part meet in dimension one.
Two in opposite parts are either neighbours or intersect only in
zero. This follows by applying the path formula with either of the
two generators as $X$.

## The smallest covers

Here is a direct binary proof of the [classical minimum-cover
theorem](COVERS.md) in the form we need.

At least six distinct generators are necessary to cover $Z$. Every
cover by six consists of two generators in one part and the four
generators in the opposite part that are neighbours of neither.
In particular no two of the six meet in dimension two.

To prove this, first consider a cover by six and let $a\le b$ be
its two part sizes. A generator in the second part outside the cover
must have its seven nonzero points covered. Each of the $b$ chosen
generators in its part accounts for one point and each neighbour
among the $a$ chosen opposite generators accounts for three.

* If $a=0$, each of the 15 generators in the first part needs at
  least three neighbours among the six chosen generators. This
  would require $45$ incidences, whereas there are only $6\cdot7=42$.
* If $a=1$, each of the ten unchosen generators in the second part
  needs the single chosen generator in the first part as a neighbour.
  It has only seven neighbours.
* If $a=3$, each of the twelve unchosen generators in the second
  part needs at least two neighbours among the three in the first
  part. This requires $24$ incidences and there are only $21$.
* If $a=2$, write $U,V$ for the two chosen generators in the
  first part. Their intersection consists of zero and one point $z$.
  A common neighbour contains $z$, since its two intersection planes
  meet nontrivially. Conversely every opposite generator containing
  $z$ is a common neighbour. There are three, one for each plane
  through $z$ inside $U$. Thus $7+7-3=11$ generators are neighbours
  of at least one. All eleven unchosen generators in the second part
  must be among them, since $b=4<7$. This forces exactly the stated
  four choices.

Conversely these six suffice. A point $x\in Z$ outside $U\cup V$
belongs to three generators in the second part. Indeed any
generator through $x$ has three neighbours through $x$ in the
other part, so both parts have three. Exactly one in the second
part is a neighbour of $U$, obtained by adjoining $x$ to
$U\cap x^{\perp_\beta}$. The same holds for $V$. Therefore one
of the four selected generators contains $x$. This also gives
$2\binom{15}2=210$ distinct six-element covers before taking
orbits. A cover by fewer could be enlarged to six containing
neighbours by adjoining a neighbour of a chosen generator and
then filling any remaining places. This contradicts the description
of all six-element covers.

## Classifying the flats

If a four-flat projects onto a flat of dimension $d$ in $Y$, its
$2^d$ nonempty horizontal sections have a common direction $B$ of
dimension $4-d$. Each corresponding layer direction contains $B$.

For $d=0$ this is impossible by size. For $d=3$ a nonzero vector
$v$ lies in all eight generators. Their union then lies in the
32-element hyperplane $v^{\perp_\beta}$, but the union contains
all 35 points of $Z$ and zero. For $d=2$ a plane $B$
can extend to only two generators. The four labels involved thus
use at most two directions, leaving at most six overall. Equality
is forced, so the six-element cover contains two neighbours.
This is impossible.

The remaining case $d=1$ gives two entire layers with the same
direction. Conversely the union of any two such layers is a
four-flat, since the two distinct parallel cosets are over the
binary field. The projection distinguishes the pairs. A five-flat
would contain a four-flat projecting in dimension at least two
if its own projection had dimension at least two, by extending
two independent projected vectors to a four-dimensional direction
inside it. A smaller projection would give a horizontal section
of dimension at least four. Both are impossible.

## Consequences for the list

| Number of four-flats | Multiplicities above one | Affine classes |
|---:|---|---:|
| 0 | None | 437 |
| 1 | One pair | 242 |
| 2 | Two pairs | 30 |
| 3 | One triple | 14 |

The counts read off the repeated direction indices in the
[enumeration](COUNT.md). A direct check using [flats.py](flats.py)
also counts flats in each point set. To count a positive-dimensional
flat, partition all pairs of points by their sum $v$. In the branch
with $v$ the smallest nonzero direction of the flat, pass to the
quotient by $v$ by retaining the smaller member of each pair. This
clears the leading bit of $v$. The next smallest direction must
have a strictly higher leading bit. Conversely each flat obtained
this way lifts to a unique flat with smallest direction $v$, by
restoring both members of every pair. Recursing to dimension zero
counts each flat exactly once.

There is also a direct interpretation of the zero vector in each
offset quotient. A domain contains a
three-flat projecting bijectively to $Y$ exactly when the offsets
can be chosen to be a single affine function of the label. This is
precisely the zero class in the quotient. The stabilizer fixes zero,
so **187 classes** have such a flat and the other **536** do not.
When it exists, the number of these flats is the number of affine
maps whose graph would give that section, namely $2^k$ for offset
quotient dimension $k$. Indeed the affine maps taking the required
values modulo each direction form a coset of the kernel counted in
the [stabilizer calculation](COUNT.md). In the direct check one
starts in dimension three and restricts the first direction to be
at least 64. This excludes exactly the flats containing a nonzero
horizontal direction.
