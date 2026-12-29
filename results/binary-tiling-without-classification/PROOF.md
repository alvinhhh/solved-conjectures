# A direct proof for sixteen-point binary tiles

The [companion argument for thirty-two points](ORDER32.md) treats Lemma 6.1.

This answers [Ferguson and Iosevich, Question 10.1](https://arxiv.org/pdf/2610.42005v1#page=22)
and the Lemma 6.5 part of their [earlier Question 8.3](https://arxiv.org/pdf/2610.36417v1#page=17).
It uses no classification of perfect codes. The low-dimensional
and nonzero-sum reductions also occur in
[§7 of their dimension-nine paper](https://arxiv.org/pdf/2610.42005v1#page=19).
We include the reductions for completeness.

**Theorem.** Every sixteen-point translational tile of affine
dimension at most eight over the field of two elements has a linear
subspace as a tiling complement.

All vector spaces below are over $\mathbb F_2$. Write $A\oplus T=V$
for unique sums. Translating factors has no effect on the question.
One can restrict to the linear span of $A$ after translating it to
contain zero. Indeed only the translates with centers in this span
meet it. Extend a linear complement there by an arbitrary supplementary
space in the ambient space.

## Three elementary tools

Write $W_X(u)=\sum_{x\in X}(-1)^{u(x)}$ on $V^*$. Tiling implies
$W_A(u)W_T(u)=0$ at every nonzero frequency. A linear space of
dimension $\log_2|A|$ in the support of $W_T$ thus gives a linear
complement of $A$ by taking the annihilator. Indeed, vanishing on
its nonzero frequencies says the projection of $A$ onto the dual
of that space is uniform, hence bijective. We can also prove the
claim by directly finding any such bijective linear projection.

* If a factor has a period $v\ne0$, quotient by $\langle v\rangle$.
  The other factor projects injectively and the two images tile.
  A linear complement of the image of $A$ lifts by full inverse
  image when $T$ has this period, or by lifting a basis when $A$
  has it. In the second case $A$ consists of complete fibers.
  Also, for an even set $X$ of size divisible by four, a nonzero
  sum $\sigma_X=\sum_{x\in X}x$ gives the other factor this period:
  $W_X(u)\equiv-2u(\sigma_X)\pmod4$ and Fourier inversion applies.
* If $T$ lies in a linear space of dimension $r$ inside dimension
  $d$, support subspaces on that space lift with $d-r$ additional
  dimensions by restriction of frequencies. A proper nonempty
  subset of that space gives at least a line of support. It gives
  at least a plane if its density is not one half. Indeed for an
  indicator $f$ of density $\alpha$, use normalized Fourier
  coefficients. At a nonzero frequency $u$ with $\widehat f(u)\ne0$,
  the identity $f^2=f$ gives
  $$
   (1-2\alpha)\widehat f(u)=
        \sum_{v\ne 0,u}\widehat f(v)\widehat f(u+v).
  $$
  A nonzero summand supplies the plane.
* If $\sigma_X=0$ and $|X|$ is a multiple of eight, set
  $q_X(u)=|\{x\in X:u(x)=1\}|/2\bmod 2$. This is a quadratic
  form with polar form $\sum_{x\in X}u(x)v(x)$, by the formula
  for the weight of a binary sum. The polar rank is even. If
  $q_X(u)=1$ then $W_X(u)\ne0$. A totally singular space means
  one on which the quadratic form vanishes identically.

We will use one consequence. If $q_X$ has polar rank at least six and
$X,Y$ are factors to which the third tool applies, then $q_Y=0$.
Indeed the squarefree polynomial of $q_Xq_Y$ is zero. In symplectic
coordinates the quadratic terms of $q_X$ are disjoint pairs
$x_1x_2+x_3x_4+\cdots$ with at least three pairs. A quadratic term
of $q_Y$ other than a listed pair has zero coefficient: choose a
listed pair avoiding both its variables and read the corresponding
degree-four coefficient. Reading the coefficients on unions of
two listed pairs shows that the coefficients on all listed pairs
in $q_Y$ coincide. Thus $q_Y=\epsilon q_X+\ell$ for linear $\ell$.
On $\{q_X=1\}$ one has $\ell=\epsilon$. That set cannot lie in an
affine hyperplane, since vanishing on the opposite hyperplane
makes a quadratic divisible as a Boolean function by an affine
linear factor with an affine linear cofactor, of polar rank at
most two. This follows at once by taking that hyperplane as a
coordinate zero set. The conclusion follows.

## Sixteen binary coordinates

Here are two facts proved together. Let $C\subseteq\mathbb F_2^{16}$
have dimension eight and all weights divisible by four. It is
self-dual by polarization, and contains the all-ones word $\mathbf1$.

1. There are four words in $C$ whose sixteen coordinate patterns
   run through all of $\mathbb F_2^4$.
2. Either $C/\langle\mathbf1\rangle$ contains a three-dimensional
   space all of whose nonzero classes have representatives of
   weight four, or the coordinates can be partitioned into eight
   pairs with the same nonzero difference functional on $C$ for
   every pair.

Call a weight-four support a block. There are 28 blocks and each
coordinate lies in seven. Indeed, the coordinate bits of a uniform
word are unbiased and pairwise independent since the dual has
minimum weight at least four. Weight has mean eight and variance
four. Complementation pairs weights zero and sixteen and also four
and twelve, giving $2\cdot64+2\cdot16 b=256\cdot4$ for the number
$b$ of blocks. Conditional on a specified bit being one, mean weight
is $17/2$, so if $a$ blocks contain that coordinate,
$4a+12(28-a)+8\cdot99+16=128\cdot17/2$, giving $a=7$.

Distinct blocks meet in zero or two coordinates by orthogonality.
Each block meets twelve others, by counting incidences at its four
points. Choose two disjoint blocks, then a third disjoint from both,
since at most $2(1+12)$ of 28 are excluded. Their complement is
a fourth block by addition with $\mathbf1$.

Quotient $C$ by the four block indicators. The resulting
four-dimensional space $L$ embeds in the sum of four symplectic
planes, each the even words on a block modulo the constant words,
with the induced dot product. The image in each plane has dimension
two. Otherwise the four coordinate functionals on that block could
not all be distinct. Every nonzero vector of $L$ has two or four
nonzero components, since its lifts have weight divisible by four.
Thus exactly six such vectors have two components, by counting
the $4\cdot3$ nonzero incidences with the four projection kernels.

The other nine vectors have full support. A subset of size nine
in a group of order sixteen meets its translate by any one of its
members. Hence we can take $x,y,x+y$ all with full support.
On each block the two lifted words have independent classes, so
their pairs of entries give the four patterns exactly once. Adjoin
two words of block indicators coding the four block indices.
This proves claim 1.

For claim 2, consider the four projection kernels in $L$. If two
coincide, their common plane consists of vectors supported on the
other two blocks. Lift a basis, clearing the first two blocks by
block indicators. Every nonzero combination has weight two in
each remaining block. Adjoin the indicator of one remaining block.
All seven nonzero combinations now have weight four and give
distinct nonzero classes modulo $\mathbf1$.

If the kernels are distinct, any pair meets in at most one nonzero
vector. Each of the six vectors supported on two blocks belongs
to exactly two kernels, so each pair of blocks occurs as a support
exactly once. On any given block the three vectors involving it
have the same nonzero component: any two share only that block and
are orthogonal, and two nonzero orthogonal vectors in a symplectic
plane coincide. Their span in $L$ therefore identifies with the even
subspace of four bits and has dimension three. On each block pair
positions with equal entries of a representative of its common
component. The span, lifted together with block indicators, is
constant on every pair. A vector outside this span projects outside
the specified line on every block by surjectivity of the projections.
Its lift differs on both pairs of every block. This proves claim 2.

For a spanning set $X$ containing zero, the restrictions of affine
functions form a space $C_X$ of dimension $1+\dim\langle X\rangle$.
When $|X|=16$ and $q_X=0$ this space is doubly even, since
complementing preserves the weights modulo four. Claim 1 applied to
any such eight-dimensional subspace of $C_X$ gives a bijective
projection of $X$ by discarding the four constant terms.
If $C_X$ itself has dimension eight, claim 2 either gives a
three-space in the Fourier support on the span (classes correspond
to linear forms), or a period of $X$: the sum of the two points
in each pair is the same nonzero vector.

## Smaller ambient dimensions

We record the details to avoid any classification assumption.
For a sixteen-point tile in dimension $d\le6$ the complement has
size at most four. When it has size four its affine span has
dimension two or three. In the first case the annihilator gives
$d-2$ dimensions of support. In the second, a line of support on
the span lifts with $d-3$ additional dimensions. Either way we
obtain $d-2=4$ dimensions. Sizes one and two are already linear after
translation. The identical size-four argument applies to any
other tile with a four-point complement.

An eight-point tile in dimension at most seven has a linear
complement. Restrict to its affine span. Dimensions at most five
follow by the size-four argument. In dimension seven its points are
affinely independent, so we may assign all eight three-bit labels.
In dimension six there is exactly one nonzero affine dependency.
It has size four, six or eight. If six, the sum of all eight points
is nonzero, and the other factor has a period, reducing to dimension
five. Otherwise send the dependent points bijectively to a plane
or to the entire three-bit space, respectively, and assign the
remaining labels arbitrarily. This respects the only dependency,
so the assignment is affine.

Now let a spanning $A$ of size sixteen tile dimension seven with
$|T|=8$. Let $r$ be the affine dimension of $T$. For $r\le5$ the
support estimates give dimension at least four (use a plane for
$r=5$, a line for $r=4$). If $r=7$ then $\sigma_T\ne0$, giving a
period of $A$ and reducing to an eight-point tile. If $r=6$ and
either sum is nonzero, use the same shortcut or the result for
sixteen points in dimension six. In the remaining case the
restrictions of linear functions to $T$ form the full six-dimensional
space of even words on the seven nonzero points after translating
$T$ to contain zero. The dot product there is nondegenerate since
seven is odd. Hence the polar rank of $q_T$ is six. The quadratic
argument gives $q_A=0$, and claim 1 applied to $C_A$ finishes.

## The remaining eight-dimensional case

Assume $A$ spans dimension eight. Normalize both factors to contain
zero. A period or a nonzero sum on either side reduces to the
previous cases. If the span of $T$ has dimension at most six,
the support estimates supply the required four-space, using a
plane in dimension six, a line in dimension five. Hence suppose
$T$ spans at least seven dimensions and both sums vanish.

The polar rank of $q_A$ is positive: otherwise $C_A$ would be a
self-orthogonal space of dimension nine in sixteen coordinates.
At rank at least six the quadratic argument gives $q_T=0$.
Then $C_T$ has dimension at most eight by self-orthogonality, hence
exactly eight. Claim 2 gives a period or a support three-space on
the span of $T$, which lifts to a four-space as required.

It remains to treat polar rank $r=2$ or $4$. Take a minimal subspace
$E\subseteq V$ through which the quadratic depends on frequencies:
in symplectic coordinates it uses $r$ coordinates and possibly one
more if the linear term on the radical is nonzero. Thus $e=\dim E$
is $r$ or $r+1$, and $q_A(u)=q(u|_E)$ for a form $q$ on $E^*$.
For each coset of $E$ take its slice of $T$ translated back to $E$.
**Each slice has Fourier support in $\{q=0\}$.** Indeed for
$q(\eta)=1$, all extensions of $\eta$ give zero Fourier coefficients
of $T$. Varying over those extensions and inverting on $V/E$ gives
zero on each slice separately.

For $r=2$, $e=2$, choose a singular line in $E^*$ if one exists.
The preimage of that line in $V^*$ has dimension seven and
$q_A$ vanishes on it. Its evaluation on $A$ together with the
constant words gives an eight-dimensional doubly even space, so
claim 1 applies. If no line exists, each slice is constant by the
support restriction, giving periods of $T$.

In the other cases $q$ cannot vanish on a hyperplane. This follows
from rank when $r=4$, and for $r=2$, $e=3$ a singular plane would
contain the polar radical, on which $q$ is nonzero. Each nonempty
slice consequently has size divisible by four. Indeed odd size
gives full Fourier support, and size two modulo four gives support
containing a hyperplane by the weight parity formula (all frequencies
annihilating its point sum). When $e=3$ at most four slices occur,
so the affine span has dimension at most $3+3=6$, impossible.

When $e=5$ a four-point slice is impossible. Such a slice is either
an affine plane, giving a support three-space, or four affinely
independent points, giving a support three-space by lifting a line
on their span. A totally singular three-space in this case would
contain the polar radical, since the symplectic quotient has
dimension four, and the radical has nonzero quadratic value.
Thus there are at most two nonempty slices, again giving affine
dimension at most six.

Finally $r=e=4$. At least four slices are needed to span seven
dimensions, so there are exactly four, all of size four, at affinely
independent positions in $V/E$. In fact they are affine planes.
For otherwise, restricting to the three-dimensional span of a
nonplanar slice translated to $\{0,e_1,e_2,e_3\}$, the support
includes a basis of the dual there (the three unit frequencies).
Together with the annihilator of the span, the support thus spans
$E^*$ and is stable under addition of that one-dimensional
annihilator. The nonzero element of the annihilator would be polar
orthogonal to the whole support by singularity, contradicting
nondegeneracy.

Write the four plane directions as $U_i\subset E$ and their normal
planes as $N_i=U_i^\perp\subset E^*$. Let $p_k$ be the four
positions in $V/E$. Since $0\in T$, one position is zero.
The other three are a basis of their span $P$. Choose one point
of each of these three slices to define a linear section $s$ on
$P$. The section takes the zero position to zero, in its slice.
Now $H=\langle T\rangle=E\oplus s(P)$ by dimension, and in these
coordinates
$$
 W_T(\eta,\lambda)=4\sum_{k:\,\eta\in N_k}(-1)^{\lambda(p_k)}.
$$

If all pairs of normals meet in a nonzero
vector, either all share a line or all lie in a three-space.
Indeed two distinct ones span a three-space; a plane outside it
meeting both must contain their intersection line, and every
remaining plane inside it must meet the outside plane on that line.
The all-equal case is immediate. A common normal line bounds the
affine span of $T$ by $3+3=6$. A common three-space gives a common
direction for the $U_i$, hence a period.

Otherwise take disjoint normals $N_i,N_j$ (intersection zero).
Define $\lambda$ on $P$ by
$\lambda(p_k)=[k=j]+[p_j=0]$ modulo two. This assignment vanishes
at the zero position and hence extends linearly. It gives one
negative sign on slice $j$, up to common sign, and $\lambda\ne0$.
On each nonzero $\eta\in N_i$ the contribution of slice $j$
vanishes, while slice $i$ contributes and the contributing signs
agree at each of $(\eta,0)$ and $(\eta,\lambda)$. At $\eta=0$
the coefficients are $16$ and $\pm8$. Thus
$N_i\times\langle\lambda\rangle$ gives a three-space of support
on the seven-dimensional span of $T$.
Lifting supplies the desired four-space, completing the proof.
