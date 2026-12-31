# Six linear partners are necessary and sufficient

Fix either [exceptional set](AFFINE.md). The least size of a list
of **linear** partners with no common linear tiling complement is
six. This differs from the [unrestricted minima](MINIMUM.md).
Allowing translates of linear partners leaves the answer unchanged,
since the differences of an affine space form its direction space.

## A six-dimensional covering lemma

Let $F$ be a binary six-space with a nondegenerate quadratic form
$Q$ having a totally singular three-space. Thus one can write
$Q(u,w)=u\cdot w$ on two copies of $\mathbf F_2^3$ by the paired
basis argument in [the circuit case](MINIMUM.md). A three-space is
totally singular if $Q$ vanishes on it. For a collection of such
three-spaces the following are equivalent.

1. No three-space is disjoint from all of them except at zero.
2. Their union contains every singular vector.

For the forward implication, any missed nonzero singular vector $z$
can be the only nonzero singular point of a three-space. Indeed,
after a swap if needed its $u$ part is nonzero. Change dual bases
to make $u$ the first coordinate vector $e_1$. Then $w$ has zero
first coordinate. A shear $w\mapsto w+Ru$ by a symmetric matrix
with zero diagonal and first column $w$ in these coordinates sends
$z$ to $(e_1,0)$ and preserves $Q$. Adjoin
$(e_2,e_2)$ and $(e_2+e_3,e_3)$. The two new vectors and their sum
have value one, unchanged on adding $(e_1,0)$. For the reverse
implication every three-space contains a nonzero singular vector.
Otherwise the polar pairing of any two distinct nonzero elements
would be one, contrary to bilinearity on a basis and its pair sums.

There are $7+7\cdot4=35$ nonzero singular vectors. A cover by five
totally singular three-spaces would partition them. But three such
spaces cannot be pairwise disjoint outside zero. Make the first
two the two coordinate spaces by choosing dual bases in them under
the polar pairing. The third would be the graph of an invertible
symmetric matrix with zero diagonal in dimension three, impossible
by the determinant.

Six suffice. Write coordinates $(u,w)=(u_1,u_2,u_3,w_1,w_2,w_3)$.
Take the following spaces:
$$
 \begin{split}
 &\{(u,0):u\in\mathbf F_2^3\},\qquad
   \{(u,(u_2,u_1,0)):u\in\mathbf F_2^3\},\\
 &\{((a w_3,b w_3,a w_1+b w_2),w):w\in\mathbf F_2^3\},
       \quad a,b\in\mathbf F_2 .
 \end{split}
$$
Direct substitution gives zero in each. For $w_3=1$ the last four
spaces run through all $u$ perpendicular to $w$. For $w\ne0$
with $w_3=0$ they give the two choices with $u_1=u_2=0$.
The second space gives the other two, and the first covers $w=0$.

## The two transfers

For the circuit use $F=H=K^\perp$ with the half-weight form from
[the partner count](PARTNERS.md). Each linear partner intersects
$H$ in a totally singular three-space. Any five thus have a common
linear complement within $H$. Conversely take the six covering
spaces above, enlarged by one and the same two-dimensional linear
supplement of $H$. These are partners by the section description.
A common three-space complement must project injectively to $H$
along the supplement, and its image must avoid every covering
space off zero. This is impossible.

For the tetrahedron write the coordinates as $(e,y,\beta)$, with
quadratic form $q$ on the four-space of labels and $Y=q^{-1}(0)$.
Choose $\gamma(v)=1$ and take
$$
 F=\{(e,y,t\gamma): t\in\mathbf F_2\},\qquad
 Q(e,y,t)=q(y)+e+et+t.
$$
The polar pairing is nondegenerate, being the sum on separate
coordinates of the pairing for $q$ and the pairing between $e,t$.
At $t=0$ the singular vectors have $e=q(y)$. At $t=1$ they are
exactly the points with $y\notin Y$ and either bit $e$. Thus
the nonzero singular vectors in $F$ are exactly the frequencies
in $F$ outside the Walsh support.

Every linear partner projects onto the entire last coordinate
space by [the count](PARTNERS.md). Its intersection with $F$ has
dimension three and is totally singular by the difference condition.
This also supplies the existence hypothesis in the lemma.
Consequently any five linear partners have a common three-space
complement inside $F$.

Conversely enlarge the six covering spaces in $F$ by the same
two-space
$$
 K_0=\{(0,0,\beta):\beta(v)=0\}.
$$
Each enlarged space has dimension five. Every nonzero vector in
it is unsupported. Indeed if the last component is zero this
follows from the horizontal condition, if nonzero and annihilating
$v$ it holds automatically, and if it takes value one on $v$
the label lies outside $Y$. Thus these are linear partners.
Projecting along $K_0$ to $F$ rules out their common linear
complement as before.
