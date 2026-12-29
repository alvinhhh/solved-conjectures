# When semigroup conjugacy is universal, diagonal or equal to Green's D

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Four criteria in Lean](../../lean/ExtremeCriteria.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

When every pair of elements is naturally conjugate, each element must
be idempotent. This removes the extra hypothesis in Proposition 2.12
and leaves exactly the rectangular bands.

[Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier,
Problem 7.17](https://arxiv.org/pdf/2301.04252v3#page=52) asks for
necessary and sufficient conditions in four cases. The natural and
shift relations use multipliers in the semigroup with an identity
adjoined if necessary.

| Source | Exact condition on an arbitrary semigroup |
| --- | --- |
| [Corollary 2.11](https://arxiv.org/pdf/2301.04252v3#page=8), natural equals $\mathcal D$ | For one $x$ in each $\mathcal D$-class, the component of $(x,x)$ meets every fibre of the projection onto that class. [Proof and finite cardinality test](GREEN.md) |
| [Proposition 2.12](https://arxiv.org/pdf/2301.04252v3#page=8), natural is universal | The semigroup is a rectangular band. The existence of an idempotent follows. [Theorem 1](PROOF.md) |
| [Proposition 2.13](https://arxiv.org/pdf/2301.04252v3#page=9), natural is equality | Each element commutes with every factor of every two-sided local identity for that element. [Theorem 2](PROOF.md) |
| [Proposition 3.7](https://arxiv.org/pdf/2301.04252v3#page=16), shift is universal | All [labelled limit graphs](DIRECT.md) are isomorphic. If there is an idempotent, this reduces to a nil extension of a rectangular band. [Theorem 3](PROOF.md) |

For finite tables, one map per idempotent and the local group maps
suffice to compute **all natural classes** in quadratic time. See the
[three-step test](TABLE.md). For infinite semigroups the graphs need
not be finite. No decision algorithm for arbitrary presentations is
asserted.

## Earlier questions and examples

The [positive presentations](COVER.md) give all idempotent-free
semigroups with universal shift conjugacy as quotients, and realize
arbitrary prescribed entry times of the initial letters into a common
shift class. The same construction gives an answer by presentations
and quotients to [Problem 6.8](https://arxiv.org/pdf/1503.00915v2#page=32)
on simple semigroups without idempotents in which every pair is related
by **one** cyclic swap. There is even a countably infinite such
subsemigroup of a group.

[Otto conjugacy](OTTO.md) treats [Problem 6.9](https://arxiv.org/pdf/1503.00915v2#page=32)
on semigroups without zero. One cover per initial alphabet suffices
for the idempotent-free case. The cover embeds in a group and is
residually finite. [Liu and Wang](https://doi.org/10.1080/00927872.2024.2377804)
obtained earlier partial results. The comparison is limited to their
abstract and a published review. These descriptions allow repetitions
and use arbitrary congruences. They do not produce canonical forms.

## Formal scope

Lean proves all four criteria in Problem 7.17. The results on earlier
questions and the analysis of running time have separate scopes.

- [ExtremeCriteria](../../lean/ExtremeCriteria.lean), theorem
  `ExtremeShift.four_criteria`, states the four equivalences together.
  It uses [ExtremeNatural](../../lean/ExtremeNatural.lean),
  [ExtremeGraph](../../lean/ExtremeGraph.lean) and
  [ShiftLimit](../../lean/ShiftLimit.lean). Lean tests every element
  in the fibre test and uses nonempty generating words. One can add
  the identity to a generating set of a monoid, adding only loops.
  A graph label in `ShiftLimit` combines right multiplication and
  any number of steps along the distinguished edge. The isomorphism
  does not fix a base vertex.
- [ExtremeShift](../../lean/ExtremeShift.lean) proves the ideal
  characterization when there is an idempotent.
  [ExtremeFinite](../../lean/ExtremeFinite.lean) gives the minimal
  support formula. [ExtremeAtlas](../../lean/ExtremeAtlas.lean) gives
  the existence of the chosen maps, uniqueness of local inverses
  and the three-step characterization. Its statement allows all
  local loops. Its forward proof uses just a loop at the common centre.
  The complexity analysis and the additional finite cardinality
  criteria are written proofs.
- [PositiveExtension](../../lean/PositiveExtension.lean) proves the
  existence of a positive extension solving the lag-one equations.
  The presentation and preservation of old factors in (2) of
  [the construction](COVER.md) are written proofs even at lag one.
  [PrimaryModel](../../lean/PrimaryModel.lean), theorem
  `PrimaryModel.countable_construction`, builds a countable nonempty
  subsemigroup of a group without idempotents and proves simplicity
  and the existence of internal cyclic cuts for every pair. This proof
  uses finite systems of constraints and eventual equality. The full
  presentation normal forms, arbitrary lags and prescribed minima
  are proved in the article.
- [OttoCover](../../lean/OttoCover.lean) proves the fixed-point
  characterization, extension of assignments, idempotent exclusion
  over a free base, and preservation of the factors and idempotents
  of a given semigroup. Its version uses bracketed words and indexed
  copies of each new letter. The formal image theorem assumes an
  alphabet mapping onto the target. The article also treats generating
  sets and proves group embeddability and residual finiteness.

From the repository root with the [pinned Lean setup](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py ExtremeCriteria ExtremeShift ExtremeFinite ExtremeAtlas PositiveExtension PrimaryModel OttoCover)
python3 -IB results/extreme-conjugacy/verify.py
python3 -IBO results/extreme-conjugacy/verify.py
```

The script uses the Python standard library. The finite
checks compare direct witnesses with the tests above for the 122
labelled associative tables of orders one through three, two examples
with the same Green partitions, the symmetric group and transformation
monoid on three points, matrix units and a rectangular band. They
include 356 choices of minimal support. They do not test the infinite
constructions.
