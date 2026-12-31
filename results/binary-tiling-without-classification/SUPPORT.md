# One complement for all spectra of a 32-point set

Let $V$ be a binary vector space of dimension eight. For any 32-element
set $B\subset V$ write
$$
 W_B(x)=\sum_{b\in B}(-1)^{x(b)},\qquad
 S_B=\{x\in V^*: W_B(x)\ne0\}.
$$

**Theorem.** There is an eight-element set $T\subset V^*$ with
$T+T\subseteq S_B$. It can be chosen to be a linear three-space
except in exactly three affine equivalence classes of $B$. No
tiling or spectral assumption on $B$ is needed.

The same $T$ works in two ways.

* It tiles $V^*$ with **every spectrum of** $B$. Indeed a spectrum,
  also called a partner, is a 32-point set $A\subset V^*$ with
  $(A+A)\cap S_B=\{0\}$. The translates $a+T$ are disjoint and
  have total size 256.
* It is a spectrum of **every tiling complement of** $B$. If
  $B\oplus C=V$ then $|C|=8$ and $W_C$ vanishes on
  $S_B\setminus\{0\}$ by transforming the convolution. This gives
  orthogonality for the eight characters of $T$ on $C$.

This implication is the [Lagarias–Szabó sufficient condition and its
dual, Farkas, Matolcsi and Móra, Proposition 4](https://math.bme.hu/~morap/fuglede3-1105.pdf#page=5).
Here we prove existence and classify the obstructions to linearity
at this size and dimension. In each exceptional class there are
spectra and tiling complements. Neither family has a common linear
choice, even if restricted to its linear members. The individual
[order-32 theorem](ORDER32.md) still gives a linear tiling complement
for each spectrum separately.

## Proof of the classification

The [weight reduction](DIVISIBILITY.md) gives a supported linear
three-space unless every affine evaluation on $B$ has weight divisible
by four, equivalently every coefficient is divisible by eight.
It uses the third moment of projected multiplicities and the quadratic
form given by half the evaluation weight modulo two.

A nonconstant coefficient of magnitude 24 gives the desired space
by [the four-point section](PLANE.md). Magnitude 32 means $B$
has proper affine span. Translate into its linear span of dimension
$d\in\{5,6,7\}$. A supported $(d-5)$-space there lifts to a three-space
by inverse image, since the annihilator has dimension $8-d$. For $d=5$
take zero. For $d\ge6$ there is a supported nonzero $s$ by Parseval.
If $d=7$, writing $W$ for the transform on the span, the indicator-square
identity gives $\sum_t W(t)W(t+s)=128W(s)$. The terms at $0,s$ add
to $64W(s)$, so a further term gives a supported plane.

It remains to treat magnitudes $0,8,16$ off zero. For each frequency
$x$ of magnitude 16 take the eight points on the smaller side of the
cut and put $s_x=\operatorname{sgn}W_B(x)$. At distinct frequencies
$x,y$ of this kind, expanding the two indicators gives intersection
size $s_xs_yW_B(x+y)/4$. Hence the only sizes are $0,2,4$.

1. If any two sides meet in four points, [the four-point overlap
   argument](OVERLAP.md) gives a supported three-space or one of the
   three exceptional classes. It uses [the affine-section theorem](AFFINE.md)
   when one of the smaller sides is affine.
2. If none meet in four but two meet in two, [the two-point overlap
   argument](PAIR.md) gives a supported three-space.
3. Otherwise the smaller sides are pairwise disjoint. There are at
   most four. Exactly three is impossible. The affine indicator of
   the remaining eight points would be the constant one plus the
   other three indicators over the binary field, supplying a fourth
   cut. The following proofs cover every remaining case.

| Number of cuts | Argument |
|---:|---|
| 0 | [Twelve-point sections and a matching obstruction](FLAT.md) |
| 1 | [Three slices and their quadratic forms](ONE.md) |
| 2 | [A triangle criterion for two disjoint cuts](TWO.md) |
| 4 | [Four eight-point sections](FOUR.md), giving at least two supported three-spaces |

## The three exceptions

The table lists counts in fixed coordinates. The magnitude columns
count nonconstant Walsh coefficients. Their different values separate
the three affine classes. The last column counts the distinct $T$
without normalization.

| Set | Magnitude 16 | Magnitude 8 | Linear partners | Common choices of $T$ |
|---|---:|---:|---:|---:|
| [Circuit](AFFINE.md#zero-point-sum) | 28 | 0 | 1920 | 256 |
| [Tetrahedron](AFFINE.md#nonzero-point-sum-and-the-tetrahedron-construction) | 16 | 48 | 120 | 1024 |
| [Split](SPLIT.md) | 12 | 64 | 120 | 1024 |

The [first two constructions](AFFINE.md) and [the third](SPLIT.md)
supply the converse. In each the support contains no linear three-space
and there is an eight-point $T$ satisfying the difference condition.
Furthermore the linear partners cover all points outside $S_B$. Thus
every common tiling complement must satisfy that same condition. The
annihilators of the linear partners are tiling complements of $B$,
so the same necessity holds for every common spectrum. These are
exactly the sets counted above, all nonlinear.

Here are the minimum list sizes that obstruct a common linear choice.

| Set | Partners | Linear partners | Tiling complements | Linear tiling complements |
|---|---:|---:|---:|---:|
| Circuit | 2 | 6 | 6 | 6 |
| Tetrahedron | 5 | 6 | 6 | 6 |
| Split | 5 | 6 | 6 | 6 |

For the first two columns see [the partner counts](PARTNERS.md),
[the unrestricted minima](MINIMUM.md), [the linear minima](LINEAR.md)
and [the split argument](SPLIT.md). The [dual calculation](DUAL.md)
puts the three supports in a common quadratic form, classifies all
tiling complements, and proves the last two columns.

## Background and checks

The distinction between a prescribed spectrum and a freely chosen
one appears in [Ferguson and Iosevich, Proposition 7.1 and
Question 8.2](https://arxiv.org/pdf/2610.36417v1#page=17).
Their dimension-nine example already uses the eight-point circuit,
its pair differences and a product with a full binary space.
The first exception here uses the same circuit with two extra
dimensions. The circuit sections and the missed singular point
argument also occur in their [later paper, §7](https://arxiv.org/pdf/2610.42005v1#page=17).
See also the [dimension-nine layer argument](../exceptional-binary-tiles/PROOF.md).
The minimum of six generators covering the Klein quadric is the
binary case of [Eisfeld, Storme and Sziklai, Theorem 2.3](https://doi.org/10.1006/jcta.2000.3157).
The [binary cover calculation](../exceptional-binary-tiles/COVERS.md)
gives further detail.

The classification is a written proof with three finite reductions.
Run the following from this directory with Python 3.10 or newer.

~~~sh
for script in check_flat.py check_projection.py check_pair.py check_cut.py check_split.py check_dual.py
do
    python3 -IB "$script" && python3 -IBO "$script" || exit 1
done
~~~

* [The flat check](check_flat.py) reduces 370 normalized projections
  to eight classes and rules out a required perfect matching for each.
* [The four-point overlap check](check_projection.py) covers 928
  relation spaces by 12 orbits and tests the resulting inverse profiles.
* [The two-point overlap check](check_pair.py) reduces 62,571 kernels
  to 25 models. Of 73,350 assignments surviving the subspace tests,
  50 pass inversion and none lifts to a counterexample.
* [The circuit and tetrahedron check](check_cut.py) and [the split
  check](check_split.py) verify the examples, including all linear
  partners and their difference coverage. [The dual check](check_dual.py)
  counts normalized tiling complements and shared spectra directly
  by their pairwise differences. These example checks are supplementary.

## Independent enumeration

The following programs reconstruct the three finite reductions from
their mathematical inputs. They use integer arithmetic and the Python
standard library. Run each without a case selection to cover all rows.

~~~sh
for script in verify_flat_alt.py verify_projection_alt.py verify_pair_alt.py
do
    python3 -IB "$script" && python3 -IBO "$script" || exit 1
done
~~~

* [Flats](verify_flat_alt.py). In the [flat reduction](FLAT.md) invert
  the even coefficients first. Enumerate all 1,395 three-spaces in the
  six-dimensional frequency space. Each possible supported space forbids
  a set of remaining coefficients from being simultaneously nonzero.
  It suffices to impose the inclusion-minimal forbidden sets, since every
  larger one contains a minimal set. Integer inversion leaves 370
  projections. Apply all 720 permutations of the affine basis and all
  translations restoring the fixed signs. The eight orbits have sizes
  12, 30, 30, 180, 1, 90, 15 and 12. Row reduction modulo the allowed
  flips fixes independent singleton bits. Enumerating the refinements
  and testing all 15 pairings rules out a perfect matching in each orbit.
* [Four-point overlaps](verify_projection_alt.py). Enumerate kernels
  by reduced row echelon bases, and require trivial intersection with
  each coordinate plane. Elementary changes of basis in the three
  blocks and adjacent block swaps generate the relabelings. Traversing
  their action gives 12 components on 928 kernels. Form the quotient
  separately for each representative. The lift restrictions for
  frequencies $x,y,x+y$ give ternary constraints. Discard a value
  only when it has no compatible continuation in a constraint or
  violates an energy bound. Branch over the remaining values and check
  inversion and support directly. This recovers all 19 rows of
  [the overlap calculation](OVERLAP.md).

* [Two-point overlaps](verify_pair_alt.py). Fix the first section up
  to affine equivalence. Enumerate the second as six sorted points,
  with zero present and the last determined by their zero sum.
  Check each relabeling used to discard repeats. Keeping both orders
  in equal dimensions yields 27 models and 78,080 assignments, compared
  with 25 and 73,350 in [the kernel enumeration](PAIR.md). To impose
  the support test, range over all 11,811 three-spaces in dimension
  seven, forbidding the simultaneous choices that support each space.
  Again 50 assignments pass inversion. For the final lift check, invert
  each candidate squared transform to obtain the autocorrelation.
  At shift $h\ne0$, an intersection of size $N$ consists of $N/2$
  pairs. If $q$ pairs have opposite signs, the correlation is $N-4q$.
  The parity of $q$ is the sum of the negative-sign bits on this
  intersection modulo two. Solve these linear equations, try every
  setting of the free bits, and square the resulting transforms.
  No compatible lift survives.
