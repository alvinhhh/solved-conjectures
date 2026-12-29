# One spectrum family for every exceptional binary tile in dimension nine

We answer [Ferguson and Iosevich, Question 10.3](https://arxiv.org/pdf/2610.42005v1#page=23).
The classification rule and the common families below are independent
of the finite count. The [count of 723 classes](COUNT.md) concerns affine classes of the *domains*.

Use the standard dot product to label characters. Write
$G=H\times Y$, with $H=\mathbf F_2^6$ and $Y=\mathbf F_2^3$. Put
$$
 C=\{0,e_1,\ldots,e_6,\mathbf1\},\qquad
 S=C+C,\qquad Z=H\setminus S.
$$
The 35 members of $Z$ have weight 3 or 4. Call a three-dimensional
linear subspace of $H$ with nonzero part in $Z$ a generator.

**Classification.** Up to affine equivalence, the 64-point tiles
with no subspace complement are exactly
$$
 A=\bigcup_{y\in Y}(b_y+U_y)\times\{y\},\qquad
 \bigcup_y U_y=\{0\}\cup Z,
$$
with $U_y$ generators and $b_y$ arbitrary. Repetition is allowed.
Every one is spectral. In these coordinates their complete lists are

* the 512 translates of $C\times\{0\}$ as tiling complements,
* the 64 sets $(C+a)\times Y$, $a\in H$, as spectra.

Every spectrum has Wiener norm $15/8$, so this is the only possible
minimum. Two such stacks are affinely equivalent precisely under
the following operations.

1. Apply the same permutation of the eight vertices of $C$ to all
   directions and offsets, via its affine extension on $H$.
2. Relabel the eight layers by an affine bijection of $Y$.
3. Add to the offsets any affine function $Y\to H$.

In the first operation the linear part acts on directions. Offsets
are always read modulo their corresponding direction spaces.

The layer reduction uses [Lin, Propositions 7.2–7.3](https://aixiv.online/pdf/2611.03171#page=14)
and the geometry in [Ferguson and Iosevich, §7](https://arxiv.org/pdf/2610.42005v1#page=16).
Their Appendix A gives the displayed lists for linear layers under
an extra hypothesis on *all* missing differences, covering their
example and [Goyal's example](https://github.com/dvgyl/math-and-theory/tree/main/papers/mathematics/binary-spectral-tile).
Our main step is the incidence inequality below. It uses no
restriction on differences between distinct layers.

## Reduction and geometry

First suppose $A$ is a 64-point tile without a subspace complement.
Take **any** eight-point complement $T$. We recall why it has the
circuit form $C$ in its affine span.

Write $W_X(s)=\sum_{x\in X}(-1)^{s(x)}$. By the tiling identity
$W_A(s) W_T(s)=0$ for $s\ne0$. If $\sigma=\sum_{t\in T}t$ is
nonzero, every $s$ taking value one on $\sigma$ takes value one
on an odd number of members of $T$, hence $W_T(s)\ne0$.
Inversion gives $A+\sigma=A$. Factoring by $\langle\sigma\rangle$
gives a 32-point tile in dimension eight with the same eight
distinct translation labels. Indeed, labels equal in the quotient
would give identical translates upstairs. By Ferguson and Iosevich,
Proposition 7.6, this quotient tile has a subspace complement.
Lift a basis of it to obtain a complement upstairs, a contradiction.
Thus $\sigma=0$.

Translate $T$ to contain zero and let its span have dimension $r$.
Then $3\le r\le6$. If $r\le5$, a subspace of dimension $r-3$
lies in the support of $W_T$ on the dual of its span. This is
immediate for $r=3,4$ by inversion. For $r=5$ take a nonzero
$s$ in that support. The identity $W_T*W_T=32W_T$ forces a term
at $s$ besides those from $0,s$, which contribute just $16W_T(s)$.
This supplies the plane. Pulling the subspace back under restriction
to the span gives a 64-element subspace of the dual on which $W_A$
vanishes off zero. Its annihilator complements $A$, by inversion
on the quotient. Hence $r=6$. The relation summing all eight points
is the only nontrivial affine dependency, giving exactly $C$ after
a coordinate change.

Set $Q(x)=\operatorname{wt}(x)+\binom{\operatorname{wt}(x)}2$
modulo two. Its zero set is $\{0\}\cup Z$ and its polar form is
$\beta(x,z)=x\cdot Jz$, where $Jz=z+(\sum z_i)\mathbf1$.
This involution preserves $Z$ and sends $C$ to $C+\mathbf1$.
Thus $\beta$ is nondegenerate, each generator is its own
$\beta$-orthogonal space, and its ordinary annihilator is $JU$.

Once $T=C\times\{0\}$, each section of $A$ tiles $H$ with $C$,
so has size eight and all pairwise differences are zeros of $Q$.
Move one point to zero. The resulting vectors are singular and
mutually $\beta$-orthogonal, so they span a totally singular space
of dimension at most three. Size forces equality and a full coset.
If any $z\in Z$ is missed by all eight directions, there is a
three-space $K$ meeting $Z$ in $z$ alone. For weight three take
the coordinate space on the support. For weight four take $z$
and the two unit vectors outside the support. Thus $K\times\{0\}$
complements $A$, a contradiction. This gives the asserted cover.

Conversely, every such stack tiles with $C\times\{0\}$ by the
difference test and cardinalities. Also $(C+a)\times Y$ is a
spectrum. Indeed $W_C(u)=7-2\operatorname{wt}(u)+
(-1)^{\operatorname{wt}(u)}$ vanishes on $Z$, and summing in $Y$
kills all nonhorizontal differences. Thus the 64 character rows
indexed by $A$ are orthogonal on this spectrum. The square sign
matrix has orthogonal columns as well.

One such cover can be constructed without enumeration. Start
from the generator $U$ spanned by $7,25,42$ in six-bit notation.
For each of its seven planes $B$ through zero there is exactly
one more generator containing $B$. Indeed $B^{\perp_\beta}/B$
is a nondegenerate binary quadratic plane with the singular
line $U/B$. Adding the nonzero point of this line interchanges
the other two nonzero points and reverses the value of the form.
The other singular line thus lifts to the required generator.
Each singular $z$ outside $U$ lies in the new generator for
$B=U\cap z^{\perp_\beta}$, since $U^{\perp_\beta}=U$ and
$\langle B,z\rangle$ is totally singular. This gives eight
generators covering all of $Z$.

## Incidence rigidity

Take any spectrum $\Gamma$ of a stack satisfying the cover. Use
polar coordinates for its horizontal frequencies. Define
$$
 c(v)=|\{t\in Y:(Jv,t)\in\Gamma\}|,\qquad
 n(z)=|\{y:z\in U_y\}|\quad(z\in Z).
$$
Row orthogonality gives $\sum_v c(v)(-1)^{\beta(v,z)}=0$
for every $z\in Z$, since all these horizontal differences occur.
For every generator $U$ and every $v$ this gives
$$
 \sum_{z\in U}c(v+z)=8 .
$$
Indeed the character sum over $U$ detects membership in $U$ by
self-orthogonality, leaving just $|\Gamma|/|U|=8$.

Fix $v$ with $c(v)>0$ and put $k=8-c(v)$. Over all generators,
each $z\in Z$ occurs equally often. To see transitivity, label
an element of $H$ by an even subset of $C$, taking its sum.
The kernel consists of the empty and full subsets, and $Z$
corresponds to the four-subsets modulo complements. Every
permutation of $C$ acts linearly on these sums and preserves $Z$.
There is at least one generator, and each has seven nonzero
members among 35 points. Averaging the last display therefore gives
$$
 \sum_{z\in Z}c(v+z)=5k .
$$
If $c(v+z)>0$ for $z\in Z$, there is some vertical frequency $t$
with $W_A(Jz,t)=0$ by column orthogonality. But
$$
 W_A(Jz,t)=8\sum_{y:z\in U_y}(-1)^{\beta(z,b_y)+t\cdot y}.
$$
The cover makes the sum nonempty, and its vanishing requires
at least two terms. Apply the generator identity this time to
the eight chosen directions with their multiplicities. It gives
$$
 8k=\sum_{z\in Z} n(z)c(v+z)\ \ge\ 2\sum_{z\in Z} c(v+z)=10k .
$$
Thus $k=0$. This holds at every occupied $v$.

Consequently $\Gamma=D\times Y$ for an eight-set $D$. Distinct
points of $D$ have no difference in $Z$, by the generator identity
and $JZ=Z$. Hence $D$ is a translate of $C$, as in Ferguson and
Iosevich, Lemma 4.3. Directly, translate $D$ to contain zero and
represent its seven remaining points by edges on the eight vertices
of $C$. Two disjoint edges would sum to a member of $Z$.
A pairwise intersecting edge family of size seven is a full star,
since without a common vertex it is contained in a triangle.

In particular no spectrum is linear, since $C$ affinely spans
dimension six. A subspace complement would give a linear spectrum
by taking its annihilator. This proves the converse.

## Recovering the complements and the affine action

The 28 nonzero differences of $C$ each come from exactly one
unordered pair. Hence $C$ has no nonzero period. Each spectrum
just found has period space $\{0\}\times Y$, precisely the
annihilator of the direction of the affine span of the initial
complement. Repeat the reduction starting with **any** complement.
The set still has no subspace complement, so the same proof applies.
Under an affine change of coordinates with linear part $L$, spectra
transform by $L^{-\mathsf T}$, and period spaces transform with them.
Thus the span direction of every complement is the same horizontal
$H\times\{0\}$. Moving its vertical coordinate to zero gives an
eight-set avoiding $Z$ in its differences, hence a translate of $C$.
This also proves the stated counts of distinct translates.

Any affine equivalence now preserves the horizontal direction. Its
linear part has block form $(x,y)\mapsto(Px+Ry,By)$ with $P,B$
invertible, and $PC$ must be a translate of $C$. Such $P$ are
exactly the linear parts of the affine extensions of permutations
of $C$. Indeed seven vertices form an affine basis and the eighth
is forced by the unique relation. Translation and the block $R$
give the arbitrary affine shift of offsets. Conversely all three
listed operations come from ambient affine maps.

Finally each spectrum has absolute Walsh coefficients 64 at the
origin, 32 at the other 28 points of $S\times\{0\}$, and zero
elsewhere by the formula for $W_C$. The normalized sum is
$(64+28\cdot32)/512=15/8$, invariant under affine changes.
