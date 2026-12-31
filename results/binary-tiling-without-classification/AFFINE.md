# When the eight points on the smaller side form an affine space

Let $V$ be an eight-dimensional binary space. For $B\subset V$ put
$$
 W(f)=\sum_{b\in B}(-1)^{f(b)},\qquad S=\{f\in V^*: W(f)\ne0\}.
$$
Call a set $A$ of 32 points of $V^*$ a partner if
$(A+A)\cap S=\{0\}$. A set $T$ of eight points with $T+T\subseteq S$
is a common tiling complement for all partners, by disjointness and
cardinality.

**Theorem.** Suppose $|B|=32$, every nonconstant coefficient has
magnitude $0,8$ or $16$, and a cut of magnitude 16 has an affine
three-space as its eight-point smaller side. Then $S$ contains a
linear three-space except in exactly two affine equivalence classes.
In both exceptions there is an eight-point set $T$ with $T+T\subseteq S$,
and there is no linear tiling complement common to all partners.
The exceptions are

1. The full inverse image of an eight-point affine circuit in dimension
   six under a surjective linear map.
2. The set in the tetrahedron construction below. It has 16 coefficients
   of magnitude 16 and 48 of magnitude 8.

An affine circuit is a minimally affinely dependent set. In a binary
space its only nonempty even subset with sum zero is the entire set.
The first type has only magnitudes 0 and 16 away from the origin.

The theorem includes all sets of size 32 with only magnitudes 0 and 16
away from the origin. Indeed, some coefficient then has magnitude 16 by
Parseval. The Walsh sums on the smaller side are half the sums or
differences of two coefficients, so all are multiples of eight. Every
nonzero one has magnitude eight and hence is constant in sign across
the section. Fourier inversion now gives a coset of a three-space.
These conclusions concern **one complement for every partner at once**.
The existence of a possibly different linear complement for each
partner is proved in [the order-32 argument](ORDER32.md).

## The horizontal frequencies

Suppose $S$ contains no three-space. Translate and choose coordinates
$(x,z,u)$ in $\mathbf F_2\oplus U\oplus L$, with $\dim U=4$, $\dim L=3$,
so that
$$
 B=\{(0,0,u):u\in L\}\ \cup\ \{(1,z,u):u\in D_z\}.
$$
Write $n(z)=|D_z|$, $d=\widehat n$ on $U^*$, using the unnormalized
Walsh transform. The horizontal frequencies $(e,y,0)$ give
$$
 W(e,y,0)=8+(-1)^e d(y).
$$
Here $d(0)=24$ and $d(y)\in\{0,8,-8\}$ for $y\ne0$ by the bounds
on both lifts. Translate $z$ on the large side by adding a multiple
of $x$ so that $n(0)$ is maximal. Put
$$
 a=|\{y\ne0:d(y)\ne0\}|,\qquad b=15-a,\qquad
 N=\{y:d(y)=-8\},\qquad k=|N|.
$$
Inversion and Parseval give
$$
 n(0)=\frac{3+a-2k}{2},\qquad
 24n(0)\ \ge\ \sum_z n(z)^2=36+4a.
$$
Thus $a$ is odd and $3k\le a$. No hyperplane of $U^*$ avoids $N$,
since then its lift with $e=0$ gives a supported three-space. In
particular $k\ge3$, as a nonzero linear form can take value one on
any independent set.

For $z\ne0$ let $h_N(z)$ and $h_0(z)$ count respectively the members
of $N$ and the zeros of $d$ taking value one on $z$. Inversion gives
$$
 n(z)=1-k-b/2+2h_N(z)+h_0(z).
$$
If $k=3$, the three members form a dependent triple. Its annihilator
has three nonzero vectors, on each of which $h_0\ge2+b/2$. Each zero
of $d$ contributes at most twice to this sum. This forces
$2b\ge6+3b/2$, impossible since $b\le6$. If $k=4$, independence
is again impossible, and a nonzero annihilating $z$ yields
$0\le1-4+b/2$ with $b\le2$.

Hence $k=5$, $a=15$, $n(0)=4$, and $h_N(z)\ge2$ for every $z\ne0$.
The evaluation map on $N$ has rank four and its image misses all
five unit words. Its one parity check therefore uses all positions.
Writing $N=\{y_1,\ldots,y_5\}$, every four of these are independent
and their sum over all five is zero. For each $j$ there is a unique
$z_j$ with $y_i(z_j)=1-\delta_{ij}$. Thus
$$
 n=4\,1_Z,\qquad Z=\{0,z_1,\ldots,z_5\}.
$$
The six labels form an affine circuit, as do $Y=\{0\}\cup N$ in
the dual space. Indeed the matrix of these pairings has rank four
and its only nonzero kernel vector is the all-one vector.

Put $\lambda=1_N$ and $\xi=(1,0,0)$. In the horizontal space $S$
consists of $0,\xi$ and the single lift $(\lambda(y),y,0)$ for each
$y\ne0$. This set really contains no three-space. One containing
$\xi$ would need two lifts at a nonzero $y$. Any other would be the
graph of a linear function on a hyperplane $P\subset U^*$, but
$|N\cap P|$ is one or three, never the weight of a linear function
there.

We will also need a supported plane projecting injectively into any
given $P$. Otherwise the sum of $\lambda$ on each triple $s,t,s+t$
of distinct nonzero points in $P$ would be one modulo two. Then
$1+\lambda$ off zero, extended by zero, is linear on $P$. This
would make $N\cap P$ all seven nonzero points or the three nonzero
points of a plane. Both are impossible.

## The four points over each label

For $0\ne\beta\in L^*$ let
$$
 g_\beta(z)=\sum_{u\in D_z}(-1)^{\beta(u)},\qquad
 W(e,y,\beta)=(-1)^e\widehat g_\beta(y).
$$
The integral function $g_\beta/2$ has all Walsh sums divisible by
four. Its sum is even, and subtracting the sum at $y$ from the sum at
zero shows that the sum over $y(z)=1$ is even for every $y$. Thus
the odd positions of $g_\beta/2$ have even cardinality and point sum
zero. They are empty or all of $Z$. Since on $Z$
$$
 g_\beta(z)/2\equiv\beta\left(\sum_{u\in D_z}u\right)\pmod2,
$$
all six point sums are the same vector $v$.

### Zero point sum

Each $D_z$ for $z\in Z$ is then an affine plane and contributes
$\pm4$ to just one nonzero direction $\beta$, its normal. The
number of labels with each normal is even by divisibility at $y=0$.
If it is two, $\widehat g_\beta$ is supported on an affine hyperplane
in $U^*$, since it is a sum of two signed characters times four.
Take a supported horizontal plane projecting into the direction of
that hyperplane by the preceding argument. Adjoin any lift with this
$\beta$ over a supported $y$. All four new points are supported,
a contradiction.

Thus one normal occurs six times. The signs on the six labels have
an odd number of negatives. Otherwise they are the signs of an
affine evaluation on $Z$, since its affine evaluation code consists
of all even words by the circuit relation and dimension. Aligning
the signs would give magnitude 24. Odd parity persists after every
character twist, so the magnitudes here are 0 and 16. The horizontal
ones are also 0 and 16 off zero.

The common two-dimensional kernel of the normal in $L$ is a period
space. The quotient is an eight-point set $R$ in six dimensions,
affinely spanning since magnitude 32 never occurs away from zero.
Its nonconstant coefficients are 0 and $\pm4$, so the affine
evaluation code has only even words. It has dimension seven, hence
is the full even code. This is exactly the eight-point affine circuit.
Such circuits are equivalent by matching affine bases and using
the single relation.

Conversely lift any such circuit by a two-dimensional period space
$K$. An affine evaluation of weight two on the circuit isolates two
$K$-cosets upstairs, which together form an affine three-space.
The nonzero supported frequencies all lie in $K^\perp$. Identify
$K^\perp$ with even words of length eight modulo the constant word
by evaluation on the circuit. Its 28 supported nonzero elements
are the pairs of positions, each of magnitude 16. Two distinct pairs
have supported sum precisely when they meet. Three independent pairs
in a supported three-space would then form a star, since the triangle
is dependent. But the sum of a three-edge star has weight four.
Thus no such three-space exists. Zero and the seven pairs at one
position give the required eight-point set $T$.

Every nonzero frequency outside $S$ is a difference in some partner.
For a weight-four class in $K^\perp$, label the eight positions
bijectively by $\mathbf F_2^3$ so that a coordinate gives a chosen
representative. The evaluations of the three coordinates span a
space $E$ of dimension three modulo constants, all of whose nonzero
classes have weight four. Adjoin any linear complement of $K^\perp$
in $V^*$ to $E$ to obtain a five-dimensional partner. For a frequency
outside $K^\perp$ choose that complement to contain it.

### Nonzero point sum and the tetrahedron construction

Take any $0\ne v\in L$. A four-point set of sum $v$ has no pair
differing by $v$, since then the remaining two points would be equal.
It is a transversal of the four cosets of $\langle v\rangle$.
Exactly eight such transversals have sum $v$, since changing one
choice toggles the sum between zero and $v$. Translations of any
one of them, say $F$, give all eight. Indeed a nonzero period would
pair the points, making their sum zero. They are affinely independent
tetrahedra.

Write $D_z=F+u_z$ for $z\in Z$. For nonzero $\beta$ with $\beta(v)=0$
the character sum vanishes on $F$. For $\beta(v)=1$ the sum has
magnitude two by odd weight. Thus the signs in $g_\beta$ over $Z$
are $(-1)^{\beta(u_z)}$ up to a global sign. Divisibility of
$\widehat g_\beta(0)$ by eight forces an odd number of negatives
among six terms of magnitude two. It follows that
$\beta(\sum_{z\in Z}u_z)=1$ for every $\beta(v)=1$, hence
$\sum_{z\in Z}u_z=v$. A shear adding a linear function of $z$
and a multiple of $x$ to $u$ kills the five shifts at $z_i$,
since those labels are an affine basis. The six shifts still sum to
$v$ by the circuit relation. This gives the second construction
$$
 D_0=F+v,\qquad D_{z_i}=F\quad(1\le i\le5),\qquad
 D_z=\varnothing\quad(z\notin Z).
$$
The choice of nonzero $v$ and of $F$ does not affect the affine
equivalence class, by a change of basis on $L$ and translation on
the large side. Conversely these data define 32 points with the
required affine section.

For every $\beta(v)=1$, up to a single sign,
$$
 \widehat g_\beta(y)=2\left(-1+\sum_{i=1}^5(-1)^{y(z_i)}\right).
$$
It has magnitude eight precisely on $Y$ and vanishes elsewhere,
since the other ten nonzero $y$ are the distinct sums $y_i+y_j$.
Both $e$ lifts occur. The horizontal coefficients follow from
$n=4\,1_Z$ as before. This gives the stated counts. The projection
of a supported three-space to $L^*$ would have dimension at most
one, since all its nonzero elements must take value one on $v$.
The horizontal case was excluded above. In the other case the
horizontal kernel is a plane missing $\xi$, as no supported
horizontal plane contains $\xi$. The remaining four points would
project in $U^*$ to an affine plane in $Y$, impossible for a
circuit of size six.

Fix any $\beta(v)=1$. The eight points
$$
 0,\quad \xi,\quad (1,0,\beta),\quad
 (0,y_i,\beta)\quad(1\le i\le5)
$$
give $T$. Their horizontal nonzero differences other than $\xi$
use the lift with first bit one on $N$ and zero on pair sums.
All their other differences are supported by the preceding formula.

## Why the second construction also needs a nonlinear common complement

Choose a plane $M\subset U^*$ with $|M\cap N|=1$. On $M$ the
function $f(0)=0$, $f(y)=1+\lambda(y)$ for $y\ne0$ is linear,
since its values on the three nonzero points have even sum.
There is a coset $a+M$ disjoint from $Y$. Indeed each of the
15 nonzero differences of $U^*$ is represented by a unique unordered
pair from $Y$. The coset $M$ contains two points of $Y$ and uses
one of the three possible differences in $M$. No coset can contain
three, as that would already use all three. The remaining two
differences in $M$ therefore give two more two-point cosets,
leaving the fourth empty.

For arbitrary bits $c_\beta$ indexed by all $\beta\in L^*$ the set
$$
 A=\{(f(y)+c_\beta,\ y+\beta(v)a,\ \beta):
      y\in M,\ \beta\in L^*\}
$$
is a partner. Within one fiber each nonzero difference uses the
unsupported horizontal lift. Across fibers a nonzero difference
in the last coordinate either annihilates $v$, making both lifts
unsupported for every middle coordinate, or takes value one on
$v$, in which case the middle coordinate lies in $a+M$.

These partners cover every nonzero frequency outside $S$ by their
differences. To realize a horizontal one with middle coordinate $h$
choose $M$ through $h$. For $h=y_i$ use the other generator $y_j+y_k$
with three distinct indices, and for $h=y_i+y_j$ take $y_k$ with
$k\notin\{i,j\}$. Both choices have one member of $N$. The same
choices cover any desired middle coordinate when the last coordinate
is nonzero and annihilates $v$, with either bit by choosing the
$c_\beta$. For middle coordinate zero in this case any such $M$
works. Finally, if the last coordinate takes value one on $v$,
the desired middle coordinate is $h=y_i+y_j\notin Y$. Choose
$M=\langle y_k,y_i+y_l\rangle$ for four distinct indices $i,j,k,l$.
The other three elements of $h+M$ are pair sums too, using the
relation among all five $y_i$. Thus $a=h$ works, with either bit.

In both constructions a common linear tiling complement would
therefore have to be a three-space in $S$, already ruled out.
This proves all assertions.
