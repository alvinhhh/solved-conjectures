# Binary tilings without the two classification theorems

[Catalogue](../../README.md) · [Sixteen points](PROOF.md) · [Thirty-two points](ORDER32.md) · [Lean](../../lean/BinaryTileAnswer.lean)

**🟡 Partial Lean · Unrefereed · 29 December 2026 UTC**

[Ferguson and Iosevich, Question 8.3](https://arxiv.org/pdf/2610.36417v1#page=17)
ask for direct proofs of two of their lemmas. Both have affirmative
answers. The conclusions are theirs. The proofs below avoid the lists
of perfect codes of length 15 and Hadamard matrices of order 32.

* [Every sixteen-point binary tile of affine dimension at most eight
  has a linear tiling complement](PROOF.md). This also answers
  [Question 10.1 of their dimension-nine paper](https://arxiv.org/pdf/2610.42005v1#page=22).
  The proof uses a quadratic form from the evaluation weights, a
  four-block decomposition in length sixteen and a direct analysis
  of slices of the other tiling factor.
* [Every spectral set of size 32 in at most eight binary dimensions
  has a linear tiling complement](ORDER32.md). A fourth-moment estimate
  forces a cubic of small weight unless there are four equal sections.
  In that case linear forms on the sections control all the mixed terms.
  A [direct Walsh support proof](FOUR.md) for these four sections
  works without a spectral partner and gives at least two different
  three-dimensional complements when a partner exists.

## Simultaneous complements and spectra

**Supplement · Computer-assisted proof outside Lean · 31 December 2026 UTC**

For **every** 32-point set in binary dimension eight, there is
[a single eight-point set](SUPPORT.md) that tiles with all its spectra
and is a spectrum of all its tiling complements. Exactly three affine
classes require a nonlinear choice. Their obstruction sizes differ
for lists of spectra, while [any five tiling complements](DUAL.md) of the same set
always have a common linear spectrum and six can fail. This
classification is a written proof with finite enumeration.

A linear tiling complement is a subspace $L$ such that every point
of the ambient space has a unique representation as a point of the
given set plus a point of $L$.

## What is formalized

[The formal arguments](FORMAL.md) explain the hypotheses and their
connection to the written proofs. The main declarations are

| Declaration in `BinaryTile` | Conclusion |
|---|---|
| `disjoint_quadratics` | If the first binary quadratic has three orthogonal symplectic pairs and the two one-sets are disjoint, the second vanishes everywhere |
| `moment_and_period` | The stated moment, support and period identities force weight 32 and 32 periods |
| `rank_one_zero_of_common_diagonal` | A common diagonal and either a zero normal or three distinct normals force all the rank-one products to vanish |
| `half_tile` | For a binary sign-character table and a positive even set size of power-of-two index, all nonprincipal coefficients zero or signed half-size imply a linear tiling complement |
| `triply_even_tile` | The spanning 32-point case in order 256 with evaluation weights divisible by eight has a linear tiling complement |

The reductions to these hypotheses, including the block decomposition,
the geometric analysis of sections and the remaining cubic cases,
are written mathematics. Neither full theorem is claimed as a Lean theorem.

To check the formal results, follow the [Lean setup](../../lean/README.md)
and run the following command from the repository root.

```sh
(cd lean && lake env python3 -B check.py BinaryTileAnswer)
```

## Finite checks

For the simultaneous question see [the separate finite checks](SUPPORT.md#background-and-checks).
Run from this directory with Python 3.10 or newer.

```sh
python3 -IB verify.py
python3 -IB check_cubic.py
python3 -IBO verify.py
python3 -IBO check_cubic.py
```

[The first checker](verify.py) tests 704 quadratic configurations,
270 maximal totally singular quotients and 73,815 plane multisets,
as well as the stated slice constraints. [The second](check_cubic.py)
checks 33 signed rows, 31,465 distinct normal quadruples and 961
diagonal products. It also constructs 146 ordered spectral pairs
and checks the resulting complements. These tests concern intermediate
steps and examples. Neither proof infers its universal conclusion
from the sampled inputs.
