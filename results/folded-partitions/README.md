# Counting folded partitions

[Catalogue](../../README.md) · [Proof and formulas](PROOF.md) · [Lean theorem](../../lean/FoldAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

Fold the arms and legs of a partition back over its Durfee square. How often do the resulting stacks of cells decrease weakly along every row and column? Schneider and Tasnim ask for closed formulas for two counts in [footnote 1, p. 11](https://arxiv.org/pdf/2612.31666v1#page=11). Each original partition counts once, even when several give the same array.

* $P(n)$ tests the heights after all the strips have been folded.
* $C(n)$ requires each strip to decrease weakly on its own.

At size seven, eleven partitions pass the first test and nine pass the second. A rise in one folded arm can disappear when a leg adds height to the cell just before it. That compensation accounts for the difference.

## The counting rule

Fix the side $d$ of the square. Divide the differences between successive arm lengths and successive leg lengths by $2d$. The remainders locate every possible rise. At each boundary a **single** extra period in the opposite direction covers all the rises still exposed there. Counting one period for each rise would charge too much.

After paying these minimum costs for $P$, the remaining quotients vary freely. For $C$, restrict the remainders and skip the compensation. The [two finite sums](PROOF.md#finite-formulas-with-no-coefficient-extraction) use bounded remainders and binomial coefficients. Their dimension grows with $n$. For computation, the rational generating functions at fixed $d$ are smaller.

Schneider and Tasnim give the separate strip restriction after [Theorem B](https://arxiv.org/pdf/2612.31666v1#page=2). The last binomial evaluation is a standard restricted partition formula, also given by [Cimpoeaș and Nicolae, Corollary 1.10](https://arxiv.org/pdf/1609.06090#page=9). The fold-specific step is finding the minimum simultaneous compensation. We make no claim of historical priority.

## Verification

[`FoldGap.table_counts`](../../lean/FoldAnswer.lean) starts with Young diagrams of size $n$ and proves both finite sums, including the empty diagram at $n=0$. The proof reconstructs the [diagrams](../../lean/FoldDurfee.lean), checks [their sizes](../../lean/FoldCells.lean), converts the [two fold tests](../../lean/FoldBijection.lean) into [weighted sums](../../lean/FoldPeriod.lean) and counts their solutions by [stars and bars](../../lean/FoldCounts.lean). The generating functions and fixed-$d$ asymptotics are written results.

From the repository root run

```sh
(cd lean && lake env python3 -B check.py FoldAnswer FoldSuffix)
python3 -IB results/folded-partitions/verify.py
```

The second command compares direct folding with the formulas through size 34, checks all 24 rows of [Table 1](https://arxiv.org/pdf/2612.31666v1#page=12) and tests two deliberately altered formulas.
