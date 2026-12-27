# Exact finite certificate for the drawn-triple mean

[The minimum-mean proof](DRAWN.md) defines $a,b,M,R,H$ and the projected and original laws. This file proves the two cubic inequalities used there. The companion [mean.py](mean.py) carries out the finite field operations and sign tests with integer and rational arithmetic. Run `python3 -IB mean.py` using Python 3.10 or newer.

## Two polynomial inequalities

The certificate specifies one symmetric function $G(y,z)$, invariant
under point permutations. Its 17 entries are indexed lexicographically by
$(\min(|y|,|z|),\max(|y|,|z|),|y\cap z|)$. The same entries are used
in both inequalities. In each expectation the three variables are iid.

1. For any projected law $q$ on the 15 proper subsets of four points,
$$
   \mathbb E_q[H(Y,Z)-\mathbf{1}_{X\ne\varnothing}G(Y,Z)]\ge0. \tag{L}
$$
2. For any original law $p$ on triples of seven points,
$$
   \mathbb E_p[1-M+G(Y\setminus X,Z\setminus X)]\ge0. \tag{O}
$$

## Why the subtracted kernels are nonnegative in expectation

For (L), a local vector $v$ in block $i=0,1,2,3$ defines
$$
 K_v(x,y,z)=\mathbf{1}_{|x|=i}
 \operatorname{avg}_{f(x)=x_i} v(f(y))v(f(z)),
$$
where $x_i$ consists of the first $i$ points and the average uses
all permutations of the four points satisfying the constraint. Given
$X=x$, this averages squares of $\mathbb E_q v(f(Y))$ when the
indicator is one. The local vectors are indexed by bit masks 0 through
14 with point zero the low bit.

For (O), fix the anchor $x$ and let $i=|x\cap y|$,
$j=|x\cap z|$, $h=|x\cap y\cap z|$. With $r=a/b$, each
pair $(c,d)$ in the last three blocks defines a vector $v$
indexed by overlap 0 through 3. The kernel is $v_i v_j$ times the
factor in the last column.

| Block | Vector | Factor |
|---|---|---|
| 4 | $(c,d,c(4/r-r)/3,-4c/r)$ | $1$ |
| 5 | $(0,d,c,0)$ | $3h-ij$ |
| 6 | $(c,d,cr/3,0)$ | $4(\lvert y\cap z\rvert-h)-(3-i)(3-j)$ |

For a region $D$ of size $m$, center the incidence vector of
$y\cap D$ by subtracting $(|y\cap D|/m)\mathbf{1}_D$.
The last two factors are $m$ times the inner product of the centered
vectors for $y,z$, with $D=x$ and $D=x^c$, respectively. Thus
the conditional expectations are a scalar square or a positive multiple
of a squared norm after weighting the vectors by $v_i$. Only these three types of kernel are used for (O).

## Exact reconstruction and verification

The integer arrays in [mean.py](mean.py) specify the certificate. Divide all seeds
and vector entries by $10^{10}$. They were obtained by nearest-integer
rounding after scaling a numerical solution of the finite system. Dependent local
coordinates are replaced as follows, using mask notation and $j$ ranging
over $1,2,4,8$.

* For anchors 0 and 7, set
  $v(0)=-[v(7)+v(11)+v(13)+v(14)]/r$.
* When the anchor is 0, $j$, or $15-j$, set
  $v(j)=-[v(0)+r v(15-j)]/3$.

These solve precisely the vanishing-mean equations for the candidate
projected distributions containing the anchor. Those distributions are
$a\delta_0+b\sum_j\delta_{15-j}$ and
$b\delta_0+a\delta_{15-j}+3b\delta_j$ for each $j$. The checker
also evaluates the equations directly.

For each ordered triple take the integrand in (L) or (O), subtract the
weighted kernels for that inequality, and average over the six permutations
of the three arguments, counting repetitions. This does not change its iid
expectation. All terms are invariant under simultaneous point permutations.
A complete orbit key consists of the sorted three pairs
$(|x|,|y\cap z|)$ and cyclic variants, together with the triple
intersection size. Indeed a matching of the pairs identifies all indexed
sizes and pairwise intersections, hence all Venn cell sizes by subtraction.
The checker enumerates unordered triples with repetition locally. For (O)
it fixes the first set to mask 7 by symmetry and uses every unordered
remaining pair with repetition. This gives 65 and 14 keys.

A key is forced if realized inside one of the local supports above or,
for (O), inside the original candidate support with masks
$7,56,88,104,112$. Each averaged remainder is affine in 55 unknowns,
the 17 entries of $G$ followed by the 38 kernel weights in the order
of `SQUARES`. Row reduction of the 18 forced equations gives rank 16
and two identically zero augmented rows. The pivot columns, zero-based
and in elimination order, are
$$
 0,1,3,5,8,15,16,20,19,22,23,24,43,44,45,51 .
$$
Leave every other unknown at its seed. For each reduced pivot row,
subtract that row's residual at the seed from the corresponding pivot
seed. This defines all coefficients exactly in $\mathbb Q(a)$.
The absolute adjustment of every seed is below $11\cdot10^{-9}$.

The checker proves irreducibility modulo 5 by excluding linear and monic
quadratic factors, verifies opposite endpoint signs and positive derivative
on the isolating interval, then bisects 100 times over the rationals.
Arithmetic uses degree at most three modulo $P$, with inverses obtained
by solving the multiplication matrix and checking the product. Exact
zero means all four coefficients vanish. For a sign test on
$\sum_i c_i a^i$, it substitutes the positive lower endpoint for
nonnegative coefficients and the upper endpoint for negative coefficients
to obtain a rational lower bound.

The final pass substitutes the reconstructed values into the original
averaged rows. It verifies positivity of all weights and gives the following
bounds, rounded down in units of $10^{-9}$.

| Inequality | Exact zeros | Strictly positive | Lower bound on positive rows |
|---|---:|---:|---:|
| (L) | 13 | 52 | 0.001212408 |
| (O) | 5 | 9 | 0.001212409 |

Since the averaged remainders are pointwise nonnegative and each
subtracted kernel has nonnegative expectation, both inequalities follow.
The [three-point bound](CONTINUATION.md) is proved separately.
