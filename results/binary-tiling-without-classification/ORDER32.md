# Thirty-two characters in eight binary dimensions

**Theorem.** Every spectral set of size 32 in a binary vector space
of dimension at most eight has a linear tiling complement.

This proves the Lemma 6.1 component of [Ferguson and Iosevich,
Question 8.3](https://arxiv.org/pdf/2610.36417v1#page=17) without
the classification of order-32 Hadamard matrices. The companion
[proof for sixteen points](PROOF.md) treats Lemma 6.5. We give
the needed special cases of the projection and half-density results
of [Ferguson and Iosevich, §6](https://arxiv.org/pdf/2610.30712v1).
For the cubic and its quadratic derivative map we follow their
§§4.8 and 6.5 and [Lin, Lemmas 2.5 and 2.6](https://aixiv.online/pdf/2611.03171).
No catalogue of trilinear forms is needed.

To see the implication for Lemma 6.1, factor a dephased binary
log-Hadamard matrix of rank $d\le8$ as a $32\times d$ matrix times
a $d\times32$ matrix of full rank. The second factor gives a canonical
column set in coordinates on the column space, and the first gives
its characters. Orthogonality of the original sign matrix prevents
any repeated column or row. Thus the theorem applies, independently
of the choice of coordinates.

## Setup

Let $A\subset V$ and $B\subset V^*$ be spectral partners. Thus
both have size 32, and the real sign matrix with entries
$(-1)^{b(a)}$ has orthogonal rows and columns. Write
$W_A(x)=\sum_{a\in A}(-1)^{x(a)}$, and similarly for $B$. In
particular $W_A$ vanishes on every nonzero difference from $B$,
and conversely. A subspace in the support of $W_B$ whose size is
$|V|/32$ complements $A$, since no nonzero difference from $A$
can lie in that space. Translating either member preserves the problem.

In ambient dimension seven the support of $W_B$ contains a plane
by the [indicator-square argument](PROOF.md#three-elementary-tools),
since the density is one quarter. In dimension six a line suffices and in dimension five
there is nothing to prove. If $A$ has proper affine span we may work
on its span after translation, restricting the characters. Distinct
characters of $B$ stay distinct by orthogonality. Extend the resulting
complement by a supplement of the span. If $B$ has proper affine
span, use the quotient by its annihilator instead. The image of $A$
is injective for the same reason and a complement lifts by inverse
image. Hence we may assume both sets affinely span in dimension eight.

Take both sets to contain zero. A frequency in $B\setminus\{0\}$
has evaluation weight 16 on $A$. Two distinct such words have
intersection size eight. The linear evaluation code of $A$ is thus
doubly even and self-orthogonal, since $B$ spans. The analogous
statement holds for $B$. In particular every affine hyperplane
section of either set has size divisible by four and has point
sum zero, the latter by pairing its indicator with each linear word.
A four-point section is therefore an affine plane.

## A short projection argument

Let $X$ be an affinely spanning set of size $N=2^n$ in dimension
$\log_2N+j$ for $j\ge1$, with each nontrivial Walsh sum
zero or $\pm N/2$. It has a linear tiling complement.
Indeed let $S$ be its nonzero frequencies of nonzero Walsh sum.
Parseval gives $|S|=4(2^j-1)$. For a direction $v$, write
$m(v)=|\{s\in S:s(v)=1\}|$. This number is even. To see this,
subtract Fourier inversion at $v$ from inversion at the origin.
The signed sum of $m(v)$ signs is a multiple of $2^j$.
By autocorrelation,
$$
 |X\cap(X+v)|=\frac{N}{2^j}
        \left(1+\frac{|S|-2m(v)}4\right).
$$
Hence $m(v)\le 2^{j+1}$, whereas its average over nonzero
directions is strictly greater than $|S|/2=2^{j+1}-2$.
Some direction attains the upper bound and gives zero overlap.
Project along it. The projected set has the same size and the
same restriction on Walsh coefficients, which are inherited from
the frequencies that annihilate $v$. Induct on $j$, lifting each
complement by inverse image. For $j=0$ the set fills its space.
In particular this argument handles any affinely spanning set of
size 32 whose evaluation weights are divisible by eight. Affine
spanning rules out Walsh sums $\pm32$ away from zero.

## Cubic and projection of a four-point section

On $V^*$ put $q(x)=\operatorname{wt}_A(x)/4\bmod2$. In a basis
from $B$ it is a squarefree homogeneous cubic. Indeed use the
integer inclusion-exclusion formula for the weight of a binary
sum. The singleton terms are 16, the pair coefficients are $-2\cdot8$,
the triple coefficients are four times the intersection sizes,
and all higher terms are divisible by eight. In the same basis let
$G(x)\in V$ have coordinates $q(x+e_j)+q(x)$. This map vanishes
on $B$ by orthogonality, and direct evaluation on each cubic
monomial gives
$$
 G(x)(x)=q(x),\qquad G(x+y)=G(x)+G(y)+T(x,y,\cdot),
$$
where $T$ is the alternating trilinear polarization of $q$.
Here a vector in $V$ acts on $V^*$ by evaluation.
In particular $T$ restricted to any subspace is determined by the
cubic part on any affine translate of that subspace.

Here is the four-point case of
[Ferguson and Iosevich, Theorem 6.4](https://arxiv.org/pdf/2610.30712v1#page=24).
After interchanging the two sides if necessary, suppose the plane
lies in $A$. Take the origin outside that section by translating
a point of $A$ outside it to zero. Call the cutting frequency $u$,
so the section is $u=1$, with direction space $\langle b,c\rangle$.
The polar form of $x\mapsto G(x)(u)$ is
$$
 T(x,y,u)=\sum_{a\in A:\,u(a)=1} x(a)y(a)
         =x(b)y(c)+x(c)y(b).
$$
The first identity follows from the triple intersections and
self-orthogonality, the second by summing on the plane. Thus
$G(x)(u)=x(b)x(c)+x(\ell)$ for some $\ell\in V$. Substituting
$x=u$ gives $u(\ell)=q(u)=1$. On $B$ we get $x(\ell)=x(b)x(c)$.
Project by $a\mapsto a+u(a)\ell$. The character inner product for
any two members of $B$ stays the same. Indeed for their difference
$\delta$, the plane contributes zero unless $\delta$ kills $b,c$,
in which case the two characters agree on $\ell$ as well.
The square sign matrix is still orthogonal up to scale, so both
the point projection and the character restriction to $\ker u$ are
injective. Both images have linear complements in dimension seven,
which lift by inverse image on their respective sides.

We may now exclude four-point sections of either set. The nontrivial
Walsh sums belong to $\{0,\pm8,\pm16\}$.

## Two reductions

First, if $q=0$ the short projection argument applies. If its nonzero
locus is an affine flat $x_0+L$, there exists a frequency
$v\in L^\perp$ with $x_0(v)=1$ and $W_B(v)\ne0$.
Otherwise the multiplicity function of $B$ modulo $L$ would be
invariant by addition of $x_0+L$ by Fourier inversion. Then
$B+B$ would meet $x_0+L$, impossible since $q$ vanishes on $B+B$.
Project $A$ along $v$. This is injective by spectrality, and on
the image all evaluation weights are multiples of eight, since
$q=0$ on $v^\perp$. This set still spans affinely, now in dimension
seven. Its Walsh sums away from zero are $0,\pm16$. The short
projection argument again supplies a plane
complement, whose inverse image suffices.

Second, suppose some coset of a subspace $H\subset V^*$ of
codimension two contains more than sixteen members of $B$.
Translate the coset to $H$. Then $W_B$ is nonzero throughout
$H^\perp$ by strict majority. Thus $A$ projects injectively to a
set $P$ of size 32 in the six-dimensional $H^*$. The characters
in $B\cap H$ are mutually orthogonal there. The desired complementary
translation for $P$ follows from the half-density result of
[Ferguson and Iosevich, Corollary 6.11](https://arxiv.org/pdf/2610.30712v1#page=30)
applied to $P\times\mathbb F_2$. Its evaluation weights are divisible
by eight, and taking both one-bit extensions of each character
gives more than 32 mutually orthogonal characters. A complementary
translation descends by forgetting the added bit.

Here is a direct six-dimensional argument for the same step.
Write $k_s=W_P(s)/8$ at nonzero frequencies. These are integers
in $\{0,\pm1,\pm2\}$ by restriction, and $\sum k_s^2=16$.
The support $S$ of these coefficients contains no triple
$s,t,s+t$. Indeed the four translates of the character family by
$0,s,t,s+t$ would be disjoint in a space of size 64. Let $O$
be the set of odd coefficients. Its indicator is the restriction of
$q$ to $H$, so it has degree at most three. If empty, use the short
projection argument for $P$. Otherwise $|O|\ge8$ by summing modulo
two over the variables of a highest-degree monomial for each choice
of the remaining variables. Also $O$ meets every linear subspace
of codimension at most two evenly. Multiplication by the indicator
of that subspace gives a polynomial of degree at most five, of even
weight in six variables.

Assume $O$ is nonempty. Some $v\in H^*$ has $s(v)=1$ for every $s\in O$. If not, a shortest
odd dependence would have length five or seven. It is a circuit,
as a proper even dependence could also be deleted. A five-circuit
spans a four-space whose remaining ten nonzero points are exactly
the pair sums, all excluded from $O$. This contradicts even
intersection. A seven-circuit spans the whole space. Any other
nonzero point is a sum of two or three of its members by taking
the shorter of two complementary representations. Two is forbidden
and three gives a five-circuit using the complementary four.
This leaves just seven points, again impossible.

At most two even nonzero coefficients remain. It is impossible for
exactly one to have $s(v)=0$, as Fourier inversion would then give
$1_P(x)+1_P(x+v)=1\pm1/2$. If two have $s(v)=0$, then $|O|=8$.
The evaluation words on $O$ are self-orthogonal by the even
intersections just proved. Thus $\dim\langle O\rangle\le4$, and
$O$ must fill the affine half $s(v)=1$ of that span. Neither of the
two remaining points can lie in the span, since its nonzero points
with $s(v)=0$ are sums of two elements of $O$. In the quotient
by the span, the two points are nonzero. A linear functional can
take value one on both, whether equal or independent. Add its
pullback to $v$. Now $s(v)=1$ throughout $S$, so Fourier inversion
gives $1_P(x)+1_P(x+v)=1$. Lifting the resulting line complement
of $P$ gives the required three-space for $A$.

## A fourth moment forces a small cubic

Suppose now that all codimension-two sections of $B$ have at most
sixteen points. Write $m_X$ for the number of nonzero frequencies
with $|W_X|=16$, and $S_X$ for the nonzero frequencies with
$W_X\ne0$. By Parseval,
$$
 |S_X|=112-3m_X,\qquad |\{x: |W_X(x)|=8\}|=112-4m_X.
$$
For $X=A$ the second number is exactly the weight of $q$.

Each of the $m_B$ frequencies isolates a section of size eight.
Any two such sections are disjoint, since otherwise the points
outside their union form a codimension-two section of size greater
than sixteen. Consequently $m_B\le4$. Three sections also give a
fourth. Their three disjoint indicators on $B$ are affine
functions and the sum of these functions with one is the indicator
of the remaining eight points. Its linear part is new since $B$
spans affinely. Hence $m_B\in\{0,1,2,4\}$.

For $x\ne0$ put $k_x=|B\cap(B+x)|/2$ and
$D=|(B+B)\setminus\{0\}|$. Each $k_x$ is an integer. We have
$$
 \sum_{x\ne0}k_x=496,\qquad
 \sum_{x\ne0}k_x^2
 =\frac14\left(\frac{32^4+8^4(112+12m_B)}{256}-32^2\right)
 =1216+48m_B .
$$
The second identity is Parseval for the autocorrelation of $B$.
Summing $(k_x-2)(k_x-3)\ge0$ over the $D$ positive terms gives
$6D\ge1264-48m_B$. If $m_B\le2$ this yields $D\ge195$.
As $S_A$ avoids these differences, $112-3m_A\le60$,
so $m_A\ge18$ and $q$ has weight at most 40.

For completeness a nonzero cubic of this weight has an affine
flat as its support. Let the weight be $w$. Every nonzero
translation difference of the function has degree at most two
and weight at most $2w\le80$, hence exactly 64. Indeed a quadratic
with polar rank $2r$ is balanced if a radical variable has nonzero
linear term, and otherwise has weight $128\pm2^{7-r}$ by summing
over the $r$ independent pairs. Constants and linear forms give
no additional positive weight below 81. If $p$ is the size of
the period space of $q$, counting pairs of support points gives
$$
 w^2=pw+(256-p)(w-32).
$$
In particular $w\ge32$ since a nonperiod exists. The only
possible multiples of four are 32, 36 and 40. They give respectively
$p=32$, a noninteger, or a negative value. Thus the support is a
single coset and the first reduction applies.

## The four remaining sections

Let $m_B=4$. The four eight-point sections partition $B$.
The first three of their indicators have independent linear parts
since on the four nonempty sections they take the patterns
$e_1,e_2,e_3,0$. In linear coordinates, placing the origin in
the fourth section, write
$$
 V^*=\mathbb F_2^3\oplus H,\quad \dim H=5,\qquad
 B=\bigcup_{i=0}^3\{a_i\}\times B_i,\qquad
 (a_0,a_1,a_2,a_3)=(0,e_1,e_2,e_3).
$$
This translation preserves the hypotheses for the cubic map
by choosing its defining basis from the translated set.
Write $U_i=\langle B_i+B_i\rangle$. Each $B_i$ has point sum
zero, so $c_i(y)=W_{B_i}(y)$ is a multiple of four for every
$y\in H^*$.

For $y\ne0$ all signed sums of the four $c_i(y)$ have magnitude
zero or eight. Indeed we may choose the last three signs
arbitrarily by label frequencies, the common sign is immaterial,
and all four frequencies of magnitude sixteen occur at $y=0$.
Consequently the list of magnitudes at $y$ is all zero, a single
eight, or two fours. In particular if some $B_i$ has affine
dimension three, its two-dimensional annihilator in $H^*$
supports magnitude eight at every nonzero member. Adjoin any
one of the four label frequencies of magnitude sixteen at $y=0$.
This gives a three-space in the support of $W_B$ and we are done.
Hence each $U_i$ has dimension four or five. The hyperplanes
among the $U_i$ are distinct since a common normal would give
two eights at once.

For $i<j$ let $R_{ij}$ be the set of $y\ne0$ where both $i,j$
give magnitude four. The six sets are disjoint. Each has even
size, since the number of representations of $h\in H$ in $B_i+B_j$
is
$$
 2+\tfrac12\sum_{y\in R_{ij}}\varepsilon_y(-1)^{y(h)},
 \qquad \varepsilon_y=c_i(y)c_j(y)/16 .
$$
By Parseval for each $B_i$ the sum of squares off zero is
$32\cdot8-8^2=192$. Thus the total size of the six $R_{ij}$
is at most $4\cdot192/32=24$.

We claim $T(H,H,H)=0$. If any $|R_{ij}|\le2$ the displayed
representation number is always positive. Then $q$ vanishes on the
entire coset $(a_i+a_j)+H$ and the claim follows. Otherwise every
$R_{ij}$ has size four. Assume $T(H,H,H)\ne0$. On each of these
six cosets the restriction of $q$ is a nonzero polynomial of degree
three in five variables, whose support has at least four points.
Indeed summing over the three variables of a cubic monomial gives
one modulo two for each assignment to the remaining two variables.
The support lies in the holes of $B_i+B_j$. Such holes require
all four signs in the representation formula to be negative.
If consistent they form an affine subspace of codimension
$\dim\langle R_{ij}\rangle\ge3$.
Hence this dimension equals three and the support is exactly the
two-dimensional affine flat of holes. Its indicator is a product
of three independent affine forms, whose cubic polarization has
radical precisely $\langle R_{ij}\rangle^\perp$ in $H$.
The polarization is the same for all six cosets, so the six
$R_{ij}$ would be disjoint four-element subsets of a single
three-space, impossible. This proves the claim.

## Removing mixed terms

For $h\in H$ the map
$$
 L_i(h)=(G(h)+T(a_i,h,\cdot))|_H
$$
is linear, since $T(H,H,H)=0$. It vanishes on $U_i$ by taking
differences of $G$ on the $i$th section. The diagonal
$L_i(h)(h)=q(h)$ is independent of $i$ by alternation.
If a linear map of rank at most one has nonzero diagonal here,
that diagonal is a product of two nonzero linear forms, one of
which is the normal of $U_i$. At most two nonzero linear forms
can be identically one on the support of such a product. Indeed
that support is an affine flat of codimension at most two not
containing zero, and this prescribes the functional on its linear
span of codimension at most one. Thus either a full $U_i$ or four
distinct hyperplanes force the diagonal to be zero. A nonzero
rank-one map cannot have zero diagonal, since two nonzero linear
forms simultaneously take the value one somewhere. All $L_i$
therefore vanish.

Subtracting $L_0$ gives $T(V^*,H,H)=0$. Thus $G$ is linear on
$H$, and $G(h)|_H=0$. Also
$G(h)+T(a_i,h,\cdot)=0$ for $h\in U_i$, by the same section
differences, now without restricting the output. At $i=0$ this
says $G=0$ on $U_0$. For $i>0$ the functional
$h\mapsto G(h)(a_i)$ vanishes on both $U_0$ and $U_i$ by
alternation. They sum to $H$, so $G$ vanishes throughout $H$.
Likewise $T(a_i,h,a_j)$ vanishes on $U_i+U_j=H$ for $i\ne j$.
This proves $T(V^*,V^*,H)=0$.

Consequently $G$ is constant on each coset of $H$ and vanishes
at every $a_i$. For a sum $a_i+a_j$ its value is
$T(a_i,a_j,\cdot)$, annihilating $H$ and both summands.
Thus $q$ is zero on all label cosets other than possibly the
one with label $111$. On that last coset $G$ is a sum of three
such contractions, so $q$ is constant there as well. Either $q$
is zero or its support is an affine flat. The first reduction
finishes the proof.
