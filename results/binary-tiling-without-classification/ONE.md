# One large Walsh coefficient

Let $B$ be a 32-point set in a binary eight-space. Suppose exactly
one nonconstant Walsh coefficient has magnitude 16, and the others
have magnitude zero or eight. Then the support of its Walsh transform
contains a three-dimensional linear subspace.

As in [the four-section argument](FOUR.md), this gives a common
linear tiling complement for every 32-element set orthogonal on $B$.
No orthogonal set is assumed. We identify a point of a binary space
with a linear function on its dual.

## Three slices

Let $u$ be the large frequency. Translate to put the smaller side
$C$ on $u=0$. Thus $|C|=8$ and the opposite side has size 24.
Every affine hyperplane section has point sum zero. Indeed every
affine evaluation word has weight divisible by four, and the weight
of the sum of two such words shows that their supports meet evenly.
Apply this to a section indicator and any linear evaluation word.

The affine dimension of $C$ is at most six by its point sum.
Each nonzero frequency on the seven-space $\ker u$ constant on
$C$ has coefficient of magnitude eight on $C$. Both lifts to the
ambient dual have magnitude at most eight on $B$, so the coefficient
on the opposite side vanishes and both lifts are supported.
If $\dim_{\rm aff} C\le5$ this supplies a plane of such frequencies
apart from zero. Its full inverse image works.

Otherwise $\dim_{\rm aff} C=6$. Translate by a point of $C$. Take
as second label the unique nonzero functional on $\ker u$ killing
$C$, extended linearly to the whole space. It bisects the opposite
side by the preceding calculation. We now have three slices
$C_0,C_1,C_2$ of sizes $8,12,12$ on affinely independent labels
in a binary plane, with $C_0=C$. The common remaining coordinate
space $H$ has dimension six. The coefficients on label frequencies
are $32$ and three nonzero numbers of magnitudes $16,8,8$.

Write $c_i(y)=W_{C_i}(y)$ on $H^*$. Each slice is itself an affine
hyperplane section of $B$, since each label can be isolated from
the other two. Thus $c_i(y)$ is divisible by four. For $y\ne0$,
all signed combinations up to simultaneous negation occur on the
four lifts, and have magnitude zero or eight. Hence the possible
lists of magnitudes are the zero list, a single eight or two fours.
A single eight suffices together with the label plane. We assume
from now on that every nonzero list away from zero has two fours.

For a plane $D\le H^*$ suppose the three nonzero points always give
the same pair of fours, say from slices $i,j$. Suppose moreover that
in each of these slices the three coefficient signs multiply to $+1$.
Then those signs are values of a character on the punctured plane.
Lift the two generators of $D$ with label coordinates chosen to
make the two contributions agree. They agree on the sum as well.
Adding the nonzero label functional constant on the two labels
preserves agreement. This gives the desired three-space. For the
eight-point slice the sign condition holds automatically, since
otherwise a simultaneous section by the two generators would have
size $(8-4-4-4)/4=-1$.

## The structure of a twelve-point slice

For each slice let $Q_i(y)$ be half the weight of $y$ on the slice,
reduced modulo two. This is a quadratic polynomial, since on even
weights it equals the parity of the number of pairs of ones.
For $y\ne0$,
$$
 |c_0(y)|=4\iff Q_0(y)=1,\qquad
 |c_i(y)|=4\iff Q_i(y)=0\quad(i=1,2).
$$
Thus $Q_0=Q_1+Q_2$, including at zero. Write $R_i$ for the radical
of the polar form of $Q_i$. Parseval gives 28 nonzero coefficients
away from zero in slice 0 and 39 each in slices 1 and 2. The
quadratic weights are therefore $28,24,24$.

The signed sums of $(-1)^{Q_i}$ are $8,16,16$. Squaring a sum
and grouping terms by the difference $r$ gives
$64\sum_{r\in R_i}(-1)^{Q_i(r)}$, by character orthogonality.
Consequently $Q_i$ vanishes on its radical, and the radical
dimensions are $0,2,2$. In particular $R_1$ and $R_2$ meet trivially
and are orthogonal for the polar form of $Q_0$, which is the sum of
the other two polar forms.

Fix $i=1$ or $2$, write $R=R_i$ and let $K$ be the annihilator of
$R$ in $H$. For each $v\ne0$,
$$
 |C_i\cap(C_i+v)|=2+\frac14\sum_{Q_i(y)=0}(-1)^{y(v)}.
$$
This follows by Fourier inversion of the squared coefficients,
since $12^2=128+16$. The sum vanishes outside $K$ by $R$-invariance.
On $K\setminus\{0\}$ it has magnitude eight, by the same squaring
calculation for $Q_i(y)+y(v)$ and division by two. Thus outside $K$
each difference occurs in exactly one unordered pair. Within $K$
each occurring nonzero difference occurs in two unordered pairs.

Partition the slice by $K$-cosets. An internal difference cannot occur
in two different cosets, since their two pairs would form a
parallelogram with a repeated difference outside $K$. Hence every
coset with $b$ points has $\binom b2$ even. The four coset counts
are the inverse transform on $R$ of $12$ and three signed fours,
so are $6,2,2,2$ or $0,4,4,4$ in some order. Only the latter works.
Each four-point part is an affine plane, since a repeated difference
makes a parallelogram. The planes' direction spaces meet pairwise
only at zero.

Let $L_{i,1},L_{i,2},L_{i,3}$ be the annihilators of these three
direction spaces in $H^*$. Each has dimension four, and any two
meet in $R_i$. Their union is the zero set of $Q_i$. Indeed outside
$R_i$ each point of the union sees just one affine plane, giving
a signed four, and the union has $4+3(16-4)=40$ points. In particular
on a plane contained in one $L_{i,j}$ and disjoint from $R_i$
apart from zero, the three nonzero signs multiply to $+1$.

## Finding the plane

If some $L_{1,a}$ misses $R_2$ off zero and some $L_{2,b}$ misses
$R_1$ off zero, their intersection has dimension at least two. Any
plane in it works for slices 1 and 2 by the preceding sign test.

Otherwise, interchanging the two slices if necessary, $R_1$ meets
every $L_{2,b}$ off zero. Since these intersections are disjoint
off zero, they are three different lines covering $R_1$. Thus
$Q_0=Q_1+Q_2$ vanishes on $R_1$.

Take orthogonals now with respect to the polar form of $Q_0$.
We have $R_1^\perp=R_1\oplus R_2$ by dimension and orthogonality.
The restriction to $R_2$ is nondegenerate because the radical
of the form on $R_1^\perp$ is $R_1$. Summing $(-1)^{Q_0}$ on
cosets of $R_1$ cancels everything outside $R_1^\perp$. Hence
$$
                    8=4\sum_{y\in R_2}(-1)^{Q_0(y)}.
$$
So $Q_0$ equals one at exactly one point of $R_2$.

Put $M=R_2^\perp$ and $M_b=L_{2,b}\cap M$. In the direct sum
$H^*=M\oplus R_2$ we have $L_{2,b}=M_b\oplus R_2$. The three
planes $M_b$ in the four-space $M$ are pairwise disjoint off zero
and each meets $R_1$ in a line. Their images in $M/R_1$ are three
distinct lines, since two planes in a common three-space would
intersect off zero.

Some $M_b$ contains a point with $Q_0=1$. Otherwise $Q_1=Q_0+Q_2$
vanishes on each $M_b$ and hence on $M$ since it is constant on
$R_1$-cosets. Its polar form also vanishes on $M\times R_2$, by
the definition of $M$ and $R_2$. This would put $M$ in $R_1$.

Fix such $b$. Choose a linear map $f:M_b\to R_2$ for which
$Q_0(f(y))=1+Q_0(y)$ for $y\ne0$. There are at most two points
with required value one. For none take the zero map, for one take
an isomorphism sending it to the unique one in $R_2$, and for two
send both there and their sum to zero. The graph
$\{y+f(y):y\in M_b\}$ is a plane contained in $L_{2,b}$ meeting
$R_2$ only at zero. By orthogonality $Q_0$ equals one at every
nonzero graph point. This gives the desired pair from slices 0
and 2 and finishes the proof.
