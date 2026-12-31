# Conjugacy and shortest paths in the Kauffman monoid

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Distance formulas](CLASSES.md) · [Motzkin diagrams](MOTZKIN.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

[Araújo et al., Problem 7.3, p. 50](https://arxiv.org/pdf/2301.04252v3#page=50)
asks for conjugacy descriptions in further diagram families. Here
we treat the Kauffman monoid with a free circle scalar, with
consequences for Jones, Motzkin and planar partition monoids.
The problem numbers follow [version 3](https://arxiv.org/abs/2301.04252)
of the paper in the [Journal of Algebra 705 (2026), 276–353](https://doi.org/10.1016/j.jalgebra.2026.04.053).

The [classification table](PROOF.md) gives the criteria for all
the relations in §1.2 applicable to the Kauffman monoid. It also
treats similarity in all finite-dimensional representations
directly. The infinite monoid is not an epigroup. The epigroup
definition of trace conjugacy and the finite linear theorem
therefore require care.

## Distances

A single primary step changes $fg$ to $gf$, with both factors
in the **same degree** $n$. Close a diagram into an annulus.
Count the $s$ essential circles and the $t$ contractible ones,
including any stored circles. These two numbers classify the
connected components. Write $d=(n-s)/2$.

| Component | Maximum shortest-path length |
| --- | ---: |
| Full rank, or $n=2$ and $s=0$ | $0$ |
| $s>0$, $d>0$, $t=1$ | $2d$ |
| $s>0$, $d>0$, $t\ne1$ | $2d-1$ |
| $s=0$, $d\ge2$ | $d+\lfloor(d-2)/t\rfloor$ |

The last line has $t\ge1$. In degree eight with no essential
circle, for instance, the diameters are six for $t=1$, five
for $t=2$ and four thereafter.

- [Primary conjugacy](PRIMARY.md) gives square factors, the
  one-step test, factorization counts and the rank-zero argument.
- [A single circle](DIAMETER.md) gives the global maximum.
  [All classes](CLASSES.md) proves the table by simultaneous
  reductions and winding bounds in the covering strip.
- [Erasing and specializing circles](SPECIALIZATION.md) determines
  the least $t$ for which erasure preserves the entire adjacency
  graph at rank $s$. It also computes the integral cocenter and
  the kernel of annular evaluation after base change.

Allowing isolated points changes the metric. In the
[Motzkin monoid](MOTZKIN.md), let $s$ be the eventual rank of
the powers and put $N=n-s$. For $s\ge2$ the diameter is
$N+\max(0,\lfloor N/4\rfloor-1)$. The first excess occurs at
$n=10$ and $s=2$, where a pair of diagrams needs nine reversals.

## Other invariants

- [Natural conjugacy](NATURAL.md) reduces each diagram to the
  unique smallest one obtained by deleting two compatible
  row patterns. It gives a finite inclusion-exclusion count for
  the Kauffman, Jones and Motzkin cases.
- [Joint power profiles](PROFILES.md) describes exactly which
  through ranks and stored exponents can occur together. It
  gives the number of representation classes by degree, starting
  exponent and eventual loop increment.

The counts address the corresponding cases of [Problem 7.8,
p. 51](https://arxiv.org/pdf/2301.04252v3#page=51). For an
unbounded scalar there are already infinitely many classes.
The counts distinguish a class contained in an exponent slice
from a class merely meeting that slice.

## Earlier results

The annular invariants are classical. See
[Elias, §2.2](https://arxiv.org/html/1003.3416v2) on closures and
trace values. Categorical trace constructions also permit exchanges
of rectangular factors, as in [Mousaaid and Savage, §10](https://arxiv.org/pdf/2010.13598).
The fixed-degree argument here constructs paths of square
factorizations and keeps all circle exponents nonnegative.
An injective integral fixed-degree cocenter description would
already imply the component classification by the edge-difference
argument in [the specialization note](SPECIALIZATION.md).
Trace computations with an inverted circle parameter alone would
not exclude torsion over the original ring.

For rectangular factorizations, idempotents and powers see
[Kauffman, §§2–3](https://arxiv.org/pdf/2609.34282v2).
For ideals see [Lau and FitzGerald](https://doi.org/10.1080/00927870600651414).
[Paper 158, Theorem 4.3 and §§6–8](https://rstation.ai/problems/math/papers/158)
already gives rank sequences and studies the circle increment.
The simultaneous profile specifies every intermediate increment.
The Jones description of connected components by stable rank
is a consequence of earlier regular-semigroup theory, as
explained in [the graph comparison](SPECIALIZATION.md).

## Reproducible checks

Run [verify.py](verify.py) with Python 3.10 or newer.

~~~sh
python3 -IB verify.py
~~~

The script builds every noncrossing matching through degree six
and every Motzkin diagram through degree three. It compares the
natural form and its inclusion-exclusion count against direct
conjugators. For Kauffman matchings it compares the cut records
against all ordered pairs of scalar-free factors, including their
two circle costs and multiplicities. Splitting a common extra
exponent then accounts for arbitrary scalars. It checks the
realized power profiles, the possible offsets of intertwiners,
the exact Jones thresholds, and all 91 Kauffman components in
the range $0\le n\le6$, $0\le t\le n+1$. The graph comparisons
use breadth-first search. It checks cocenter and trace dimensions
at the two scalar values over the two-element field and tests the
nine-strand example separately. The mathematical proofs are
independent of these finite computations.

For the Motzkin distance formulas run
`python3 -IB verify_motzkin.py`. This checks the complete graphs
through degree four. [The proof](MOTZKIN.md) gives both bounds
in every degree.

From the repository’s `lean` directory run
`lake env python3 check.py PlanarCore`. The theorem
[`PlanarCore.Calculus.natural_iff`](../../lean/PlanarCore.lean)
proves the criterion for natural conjugacy given two terminal reductions
and the stated laws of rectangular composition, rank, scalar and cutting.
It also proves uniqueness of a terminal reduction. The concrete diagram
laws, construction of the reductions, other conjugacies, counts and
distances are proved in writing.
