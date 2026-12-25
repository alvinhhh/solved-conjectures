# Counting folded partitions

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Gap bijection](../../lean/FoldGap.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Schneider and Tasnim ask for closed formulas for $P(n)$ and $C(n)$ in [Folded partitions, p. 11, footnote 1](https://arxiv.org/pdf/2612.31666v1#page=11). This is an unnumbered question. Both counts refer to original partitions of $n$. Two different partitions can yield the same array and still contribute twice.

* $P(n)$ counts folds whose full height array is weakly decreasing along rows and columns.
* $C(n)$ requires each arm and leg to have a weakly decreasing profile on its own.

The [finite sums](PROOF.md#finite-formulas-with-no-coefficient-extraction) use only bounded words, integer tests and binomial coefficients. They need no recurrence or coefficient extraction. For calculation the rational series by Durfee size are smaller. The number of indices grows with $n$. The last section estimates the proportions for fixed Durfee size. The arm and leg restrictions for $C$ are already in the paper after Theorem B. The additional step for $P$ counts the least sufficient compensation across each whole boundary. No claim of historical priority is made.

## Verification

[FoldVisits](../../lean/FoldVisits.lean) proves the strip recurrence and identifies each possible rise. [FoldBoundary](../../lean/FoldBoundary.lean) proves the simultaneous compensation criterion for rows and columns. [FoldGap](../../lean/FoldGap.lean) proves the two inverse maps between plane folds in gap coordinates and a pair of bounded words with free nonnegative quotients, as well as the separate strip criterion. [FoldWeight](../../lean/FoldWeight.lean) proves the size formula, and [FoldProfiles](../../lean/FoldProfiles.lean) gives the fixed-size equivalence for padded decreasing strip lengths in `FoldGap.profile_fixed_size`. The formal coordinates start at zero. The interpretation of gap words as ordinary partitions, the generating functions, the binomial evaluations and the asymptotics are written arguments.

Run `python3 -IB verify.py` or `python3 -IBO verify.py` with Python 3.9 or newer. The program compares direct cell folding with both formulas through size 34, including the empty partition, and checks all 24 rows of [the authors’ table](https://arxiv.org/pdf/2612.31666v1#page=12). It also tests two deliberately altered formulas.

[FoldSuffix](../../lean/FoldSuffix.lean) is the import root. It proves that the modular suffix coordinates and their differences are inverse to each other and identifies the allowed residues. [FoldSeparate](../../lean/FoldSeparate.lean) supplies the second fixed-size equivalence in `FoldGap.separate_fixed_size`. Run `(cd lean && lake env python3 -B check.py FoldSuffix)` at the repository root to check all seven modules.
