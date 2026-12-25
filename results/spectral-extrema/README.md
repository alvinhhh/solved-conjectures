# Two obstructions to balanced spectral extremizers

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Finite comparisons](../../lean/SpectralExtComparison.lean) · [Counts](../../lean/SpectralExtGrowth.lean) · [Exact examples](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

The clique–path–balanced-biclique construction in [Sun, Zhang and Das, Problem 2](https://arxiv.org/pdf/2612.39064v1#page=20) attains the optimal leading terms. Does it always give the exact extremizers for large orders?

**No, even allowing all sizes of the three pieces.** Among orders $n\le N$, the family contains an exact minimizer of the maximum of the two normalized algebraic connectivities for at most $O(N^{7/8})$ orders. For their sum the bound is $N/2+O(N^{3/4})$. Infinitely many orders miss both. The characterization of all minimizers remains open.

For the sum, allowing the biclique sides to differ by one removes a parity constraint. For the maximum, changing one edge would improve the objective unless the two gaps agree to high accuracy. Only a small number of integer parameter pairs can meet that test.

## Verification

[Set up the pinned Lean project](../../lean/README.md) and run from the repository root

```sh
(cd lean && lake env python3 -B check.py SpectralExtComparison)
python3 -IB results/spectral-extrema/verify.py
```

Lean checks the real inequalities for the one-edge comparisons, the finite counts on blocks of orders, and [`ExtremalPair.unbounded_gaps`](../../lean/SpectralExtGrowth.lean) under the stated numerical hypotheses. The graph construction, spectral estimates that supply those hypotheses and passage to global counts are written proofs. The optional standard-library program checks small graphs and gives exact examples for the maximum at order 501 and the sum at order 1000. No finite search is needed for the asymptotic result.

[Related work and scope](PROOF.md#scope-and-related-work) include Schubr’s leading constant and earlier examples with unequal sides. Priority is unconfirmed.
