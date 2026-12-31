# Two product reversals in a transformation monoid

Let $X$ be finite and $G\leq\operatorname{Sym}(X)$. Multiply maps in
application order, $x(ab)=(xa)b$. Call $a,b$ **adjacent** if $a=uv$
and $b=vu$ for some $u,v$ in the monoid in question. This is
one-step primary conjugacy $\sim_p$, including its diagonal. Its
transitive closure need not coincide with it.

**Theorem.** Primary conjugacy is transitive in $\langle G,t\rangle$
for every transformation $t$ of $X$ if and only if
$$
              G=1
      \quad\text{or}\quad
              (|X|\le 3\ \text{and}\ G=\operatorname{Sym}(X)).
$$
This answers [Araújo et al., Problem 7.2](https://arxiv.org/pdf/2301.04252v3#page=50).
For $|X|\ge4$ a rank-three witness works using any single prescribed
nonidentity permutation of $G$. Nonadjacency holds even in the full
transformation monoid. The argument therefore survives adjoining
the rest of $G$.

## A moved three-set

Fix $g\in G$ moving a point $x$. Take a set $Y$ of size three
containing $x$ and avoiding $xg$. Choose
$$
              c\in Y\cap Yg\cap Yg^{-1}
$$
if $|Y\cap Yg|=2$. Such a point exists since $Y\cap Yg^{-1}$ also
has size two. For smaller overlap take any $c\in Y$. Call the
other two points $a,b$.

On $Y$ prescribe $t$ by
$$
                    c\longmapsto b\longmapsto a\longmapsto a.
$$
We can choose $t$ on the remaining points so that $X t=Y$ and
$h=gt$ permutes $Y$ with $ch\ne c$. Indeed, the prescription on
$Y\cap Yg$ is injective, because in the two-point case it includes
$c$. Thus the already specified images under $h$ are distinct
members of $\{a,b\}$. In the two-point case $ch$ is already
specified. In the other cases, if it is not yet specified, at
least one of $a,b$ is still available. Complete to a permutation
of $Y$ and prescribe $t$ accordingly on $Yg$. Send all remaining
points to $a$.

Put $e=h^6$. This map has image $Y$ and is the identity there.
Consequently $te=t$, and reversing the two factors gives $y=et$.
The image of $y$ is $\{a,b\}$, and $ay=by=a$, $cy=b$.

The set $\{ah,bh\}$ contains $c$ and exactly one of $a,b$.
Hence $yh$ has image $\{ah,bh\}$ and restricts to a permutation
of this two-element set. Its square $f=(yh)^2$ fixes the set
pointwise. It has the same kernel as $y$ since $h$ is injective
on the image of $y$ and the second application of $yh$ merely
permutes the first image. Since $f$ is idempotent, $x$ and $xf$ have the same $f$-image
and hence the same $y$-image. Thus $fy=y$, while $yf$ is constant
because $af=bf$. This gives a second reversal.

For any maps $u,v$ we have $(uv)^2=u(vu)v$. If $vu$ is constant,
so is $(uv)^2$. But $t^2$ has rank two. The two ends of
$$
                  t=te\ \sim_p\ et=y=fy\ \sim_p\ yf
$$
are therefore not adjacent, as claimed.

## The obstruction in degree three

Use $X=\{0,1,2\}$ and write $ijk$ for the transformation with
the indicated successive images. Every nontrivial proper subgroup
of the symmetric group of degree three is generated, after
relabeling, by either $g=210$ or $g=120$. In both cases take
$t=001$. The following products, with both factors in $\langle
G,t\rangle$, give the two required steps.

| $g$ | $u$ | $v$ | $uv$ | $vu$ |
| --- | --- | --- | --- | --- |
| $210$ | $t$ | $(gt)^2$ | $001$ | $000$ |
| $210$ | $t$ | $gt$ | $110$ | $000$ |
| $120$ | $t$ | $gt$ | $001$ | $000$ |
| $120$ | $gt$ | $g^2tg^2$ | $020$ | $000$ |

In each case the two rank-two maps have constant squares.
If $uv,vu$ both have rank two and $u,v$ are both singular,
then $u,v$ each have rank two and $Xuv=Xv$, $Xvu=Xu$.
Thus $X(uv)^2=Xvuv=Xuv$ and $(uv)^2$ still has rank two.
So an adjacency between the rank-two maps in the table would have
to use a unit, necessarily in $G$ since any word using $t$ is
singular. This would make them $G$-conjugate. For $g=210$ their
unique fixed points are $0$ and $1$, in different orbits. For
$g=120$ both have unique fixed point $0$, whose stabilizer is
trivial, yet they are different. This rules out both adjacencies.

## The positive cases

If $G=1$ the generated monoid is commutative. If $t$ is a permutation
the generated monoid is a finite group, where primary conjugacy is
ordinary conjugacy. In any finite transformation monoid a product
is a permutation only if both factors are permutations. Thus units
are separated from singular maps. If all singular maps are constants,
they form a clique since the product of two constants is the second.
This settles degrees at most two, including the empty set, and
the rank-one case in degree three.

It remains to take the full symmetric group of degree three and
a rank-two $t$. Pre- and postcomposition by permutations give
every rank-two map, since the two kernel blocks have sizes two and
one. Squaring $001$ and postcomposing gives all constants. The
monoid is therefore the full transformation monoid.

For adjacent maps $uv,vu$ the numbers of fixed points of each
positive power agree. Indeed $u$ takes the points fixed by
$(uv)^j$ bijectively to those fixed by $(vu)^j$, with inverse
$v(uv)^{j-1}$. Among singular maps the numbers for $j=1,2$
separate the following three families.

| Fixed points | Singular maps |
| --- | --- |
| $(2,2)$ | Rank-two idempotents |
| $(0,2)$ | A two-cycle and a point entering it |
| $(1,1)$ | A constant or a chain of length two into a fixed point |

Each separate shape is a permutation-conjugacy class, hence a
clique. To join the two shapes in the last row it suffices to join
$001$ to every constant. The product $001\cdot010$ equals
$001$, and $010\cdot001=000$. For a general permutation $p$,
replace the two factors by $001\cdot p$ and $p^{-1}\cdot010$.
The first product stays the same and the second becomes
$p^{-1}\cdot000\cdot p$. This gives every constant. Simultaneous
conjugation of the two factors now joins every chain of length two
to every constant, finishing the proof. $\square$
