# Two longest subgroup series for one circulant graph

[Catalogue](../../README.md) · [Counterexample](CHAINS.md) · [Optimal series](OPTIMUM.md) · [Projection test](PROOF.md) · [Lean theorem](../../lean/HallCoordinates.lean)

## Earlier answer

**✅ Fully Lean verified · 72-vertex counterexample, projection tests and digit counts · Unrefereed · 29 December 2026 UTC**

[Wang, Serra, Xu and Zhou, Lemma 5.2, v1](https://arxiv.org/pdf/2403.02205v1#page=22)
claim that a longest admissible subgroup series is unique.
**Several series can tie for maximum length, even when every period
group is taken in full.** On [72 vertices](CHAINS.md) two longest
series give lower bounds of 27 and 3 for the number of perfect codes
through zero. On [the authors' own 2430 vertices](CHAINS.md#the-example-on-2430-vertices)
three longest series with full periods give bounds of $3^{43}$, $3^{31}$ and $3^7$.
The choice of the initial code in Construction 5.1 can even produce
a shorter series. The numerical lower bound holds for every admissible series.

The correction identifies the unique series that makes the lower
bound exact. It also distinguishes two counts. For instance, on 72
vertices all 27 normalized codes can be constructed along the first
series, but only 24 return that series when full periods are taken.
On 2430 vertices even the first period of a code can leave the later
subgroups undetermined. The five counts in that example also follow
from [Hu et al., §6](https://arxiv.org/pdf/2611.22849v1#page=8).

There is a separate application to the remarks of
[Cameron, Yap and Zhou after Theorems 4.4 and 4.8](https://doi.org/10.1007/s10623-026-01821-1).
Without the unique-factor assumption, **no choice of a single
coordinate need work** for either perfect or total perfect codes.
[Two familiar graphs on 18 vertices](PROOF.md) show this. Joint
projection works by their Lemmas 4.2 and 4.6 and classical coprime
factorization.

## Enumeration and the correction

* [Two digit formulas](COUNT.md) classify and count all complements
  when one factor is cyclic of prime-power order and the complementary
  factor is any finite abelian group of coprime order. The first formula
  takes a step set of prime-power size. The second takes a graph over
  the complementary factor. For a cyclic host the first count,
  including **243 codes on 72 vertices, 27 through zero**, follows
  from [Hu et al., §5](https://arxiv.org/pdf/2611.22849v1#page=6).
* [All admissible series](OPTIMUM.md) gives a test for uniqueness
  at maximum length. The canonical series uniquely maximizes the
  counting exponent, so the resulting bound is exact. This preserves
  the lower bound in Theorem 1.4 without the uniqueness assertion.
* [Counting codes by their series](DISTRIBUTION.md) separates the
  codes obtained by lifting along a series from those that actually
  return that series under successive full periods.

## Verification scope

The root module is [HallCoordinates](../../lean/HallCoordinates.lean).
It includes the following results.

| Lean declaration | Scope |
|---|---|
| `HallSeries.longest_counterexample` | A single aperiodic closed neighborhood on 72 vertices with two distinct longest series and full period groups |
| `HallShift.Coordinates.open_test`, `closed_test` | Exact tests modulo the largest powers of $p$ dividing the cyclic orders, in the original coordinates |
| `HallShift.open_joint`, `HallShift.closed_joint` | Both criteria for a given coprime product decomposition |
| `HallShift.Example.counterexamples` | Generation, symmetry, sizes, the codes, failure of all individual coordinates and of homomorphisms to the cyclic group of order nine |
| `HallShift.Radix.existence`, `enumeration`, `empty` | Cyclic primary criterion and counts, including the failure case |
| `HallShift.Radix.graph_test`, `graph_counts` | Dual criterion and product count |
| `HallSeries.nonunique`, `full_periods`, `shorter` | The distinct longest series, full stabilizers and shorter series in the cyclic subgroup-index description |
| `HallSeries.exact_count` | The two exact counts in the graph on $\mathbb Z/72$ |

The translation from cyclic subgroups to indices, the analysis on
2430 vertices, the infinite family, the classification of series,
the maximizing property and the distribution by series are proved
in writing.
The Lean proofs include Chinese remainder transport for the joint test
and for the exact count on 72 vertices.

From the repository root, run `(cd lean && lake env python3 -B check.py HallCoordinates)`
with the pinned Lean toolchain.

Run the independent finite checks from this directory with Python 3.10
or later. The first three check the two enumeration formulas and the
72-vertex counterexample. The last two check the general series claims
on finite examples, including groups with several subgroups of the same
order.

```sh
python3 -IB verify.py
python3 -IB dual_check.py
python3 -IB series.py
python3 -IB chains_check.py
python3 -IB distribution.py
```

## Supplementary subgroup series

The [general subgroup-series results](SERIES.md) are a separate supplement to
the earlier answer. They address exact bounds, maximal families and joint
compatibility. The verification label above describes the earlier
counterexample, projection tests and digit counts.

The supplement's [formal scope](FORMAL.md) covers family cardinalities,
exactness, comparison, maximal families for generating tiles and the joint
compatibility criterion. [Proper subgroups](SUBGROUP.md),
[lift classification](LIFTS.md), [overlap distributions](MULTIPLICITY.md),
[sharp binary examples](BINARY.md) and [tuple counts](TUPLES.md) are written
extensions with finite checks. See also the [exactness criterion](GREEDY.md),
[comparison](COMPARISON.md), [maximality](MAXIMAL.md) and [joint test](JOINT.md).

From `lean` run `lake env python3 check.py SharpAnswer SharpCompatible`
for the two entry points. The [supplement](SERIES.md) lists separate
commands for the finite examples.
