# Spectra shared by tiling complements

Let $B$ be one of the three [exceptional sets](SUPPORT.md) in the
binary eight-space $V$. Here we classify the eight-point sets $C$
with $B\oplus C=V$. This notation means that every point has a
unique expression as a sum. We also ask how many of the sets $C$
can be given the same **linear spectrum**, a three-space in $V^*$
whose characters are orthogonal on each $C$.

**Theorem.** Any five tiling complements of $B$ have a common linear
spectrum. Six can fail, even if all six are linear. The spectra
shared by **all** tiling complements are exactly the common tiling
complements of all spectra of $B$. They are all nonlinear.

Here are the counts of tiling complements of $B$ in fixed coordinates.
A normalized complement contains zero. A linear one is a subspace.
The last column counts all shared spectra, without normalization.

| $B$ | Complements | Normalized | Linear | Shared spectra |
|---|---:|---:|---:|---:|
| Circuit | $240\cdot4^8$ | $30\cdot4^7$ | $1920$ | $256$ |
| Tetrahedron | $3840$ | $120$ | $120$ | $1024$ |
| Split | $13056$ | $408$ | $120$ | $1024$ |

## One form for the three supports

Write $V^*=F\oplus K$ with dimensions six and two. On $F$ let $Q$
be a nondegenerate quadratic form of plus type, meaning that in
suitable coordinates $Q(u,w)=u\cdot w$ on two three-spaces. Write
$b$ for its polar pairing. For a fixed $s\in F$ put $t(x)=b(s,x)$.
In all three examples the Walsh support is
$$
 S=\{0\}\ \cup\
   \{(x,p):Q(x)=1\ \text{and}\ (p=0\ \text{or}\ t(x)=1)\}.                 \tag{1}
$$
The three cases correspond respectively to $s=0$, $Q(s)=1$, and
$s\ne0$ with $Q(s)=0$.

* For the [circuit](PARTNERS.md), take the space of even words
  modulo constants with the half-weight form, and any supplement.
  All nonzero support lies in $F$.
* For the [tetrahedron](LINEAR.md), write $\beta=r\gamma+p$ with
  $\gamma(v)=1$ and $p(v)=0$. On $F$ use
  $Q(e,y,r)=q(y)+e+er+r$ and $s=(1,0,0)$. Then $t=r$.
  At $r=0$ only $p=0$ contributes. At $r=1$ both bits $e$
  contribute on $q(y)=0$ for every $p$.
* For the [split example](SPLIT.md), drop the component $p$ to
  obtain $F$ with coordinates $(i,h,k,r)$, where $r$ is the
  parity. Put $l(h)=h_1+h_2$ and $a(h)=h_1h_2+l(h)$. Use
  $$
  Q(i,h,k,r)=a(h)+a(k)+r(1+i+l(h)+l(k)),\quad s=(1,0,0,0).
  $$
  Again $t=r$. At $r=0$ the form is one precisely when exactly
  one of $h,k$ is nonzero. At $r=1$ it is one precisely when
  $i=h_1h_2+k_1k_2$. The form is nondegenerate by replacing $i$
  with $i+l(h)+l(k)$. The subspace $r=0,\ h=k$ is totally singular
  of dimension three, proving plus type by the paired basis
  argument in [the covering lemma](LINEAR.md).

## Projection of a tiling complement

Identify the primal space with $F\oplus K^*$ via $b$ on the first
coordinate. The Fourier criterion for $B\oplus C=V$ is $|C|=8$
and $W_C=0$ on $S\setminus\{0\}$. Indeed the convolution counts
representations and must be identically one.

Project $C$ onto $F$ with multiplicity $f$. Since $(x,0)$ is supported
for $Q(x)=1$, the transform $\widehat f$ vanishes there. The sign
function $g=(-1)^Q$ satisfies $\widehat g=8g$ by completing the
square and summing $(-1)^{u\cdot w}$. Thus $g\widehat f=\widehat f$
gives
$$
          \sum_z f(z)(-1)^{Q(z+x)}=8 f(x).
$$
The left side is at most eight. Hence $f$ is an indicator and each
pair of occupied points has singular difference. Translate $C$
to contain zero. The occupied points are singular and mutually
orthogonal, so their span is totally singular of dimension at most
three. Equality of sizes makes the projection a whole three-space
$M$. In particular $M=M^\perp$ for $b$.

It follows that every normalized complement has the form
$$
                C=\{(z,h(z)):z\in M\},\qquad h(0)=0 ,
$$
with values in $K^*$. Every such graph already has the required
vanishing at $p=0$, since its transform there is $8\,1_M$.
There are 30 choices of $M$ by the [circuit count](PARTNERS.md),
applicable to every plus form in dimension six.

## The graph function

For $p\ne0$ the coefficient $W_C(x,p)$ is the Walsh sum of
$(-1)^{p(h(z))}$ on $M$ at $\alpha=b(x,-)|_M$. The map
$x\mapsto\alpha$ identifies $F/M$ with $M^*$. Thus for every nonzero
$p$ we require this sum to vanish at all frequencies in
$$
 D=\{\alpha:\text{some }x\text{ inducing }\alpha
                  \text{ has }Q(x)=t(x)=1\}.
$$
There is no condition off $D$. To compute $D$, put $j=b(s,-)|_M$.
On a coset $x+M$ the two functions $Q,t$ have respective linear
parts $\alpha,j$. The zero frequency is never in $D$.

If $s=0$, then $D$ is empty. There are $4^7$ choices of $h$ for
each $M$ and $4^3$ are linear.

Suppose $j\ne0$. Each $\alpha\notin\{0,j\}$ lies in $D$ by independence
of the two linear parts. For $\alpha=j$ use the coset $s+M$.
There $Q(s+z)=Q(s)+j(z)$ and $t(s+z)=j(z)$. Thus $j$ belongs
to $D$ exactly when $Q(s)=0$. If $Q(s)=1$, the signs for every
$p$ have transform supported on $\{0,j\}$, which means that $h$
is constant on cosets of $\ker j$. Indeed translation by any member
of $\ker j$ fixes every sign, and characters separate the values of
$h$. The converse follows by cancellation. With $h(0)=0$ this gives
four linear choices. If $Q(s)=0$, only $h=0$ works.

The remaining case has $s\ne0$ and $j=0$, so $s\in M$. Here $t$
is constant on $x+M$, equal to $\alpha(s)$. Thus
$D=\{\alpha:\alpha(s)=1\}$. The same translation argument gives
exactly the functions on $M/\langle s\rangle$, with $4^3$ normalized
choices of which $4^2$ are linear. Six of the 30 spaces $M$ contain
a fixed nonzero singular $s$. Indeed the isometries are transitive
on the 35 such points by the [coordinate reduction](LINEAR.md),
and $30\cdot7/35=6$.

These cases exhaust the possibilities, since $Q(s)=1$ implies
$s\notin M$. They give the displayed counts, multiplying the normalized
column by $256/8$ to count all translates by double counting incidences
with points.

## Common spectra

For any list of at most five complements, their projections supply at
most five totally singular three-spaces $M$ after translation.
The [covering lemma](LINEAR.md) supplies a three-space $P$ in $F$
disjoint from each $M$ off zero. The coefficients of the complements
vanish on $P\setminus\{0\}$ at $p=0$, so $P$ is a common spectrum.

Conversely take the six covering spaces of that lemma and $h=0$ in
each. Any common linear spectrum must project injectively to $F$
because every $(0,p)$ has coefficient eight on these complements.
Its image must miss the six spaces off zero. The covering lemma
excludes such a three-space.

Finally, the linear partners $A$ of $B$ cover every frequency
outside $S$ by [the two affine-section cases](PARTNERS.md) and
[the split case](SPLIT.md). For each such $A$, its annihilator
is a tiling complement of $B$ with Fourier support exactly $A$.
A common spectrum $T$ must therefore satisfy $T+T\subseteq S$.
Conversely every eight-point set satisfying this condition is a
spectrum of every complement by the Fourier criterion. The same
coverage and the difference test for tiling give precisely the
same sets $T$ as common tiling complements for the partners. The
counts now follow from the two linked classifications.
