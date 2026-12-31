# Reciprocal ratios for rank-selected Boolean lattices

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/DescentRatio.lean)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

For $T\subseteq[n-1]$, let $h_k(T)$ count the permutations of $[n]$ with exactly $k$ descents, all in $T$. Write $r=|T|$. Then

$$
\frac{h_k(T)}{h_{r-k}(T)}
\le \frac{h_{k+1}(T)}{h_{r-k-1}(T)}
\qquad(0\le k<r).
$$

Every inequality is strict when $0<r<n-1$. For $r=n-1$ the ratios are all one.

This answers [Question 13(b), p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p16/pdf/#page=10) in Christos A. Athanasiadis, Theo Douvropoulos and Katerina Kalampogia-Evangelinou, [*Two classes of posets with real-rooted chain polynomials*](https://doi.org/10.37236/12218), Electronic Journal of Combinatorics 31(4), P4.16 (2024). It is [Question 3.6(b) in the revised preprint](https://arxiv.org/pdf/2307.04839v3#page=9).

## Why it works

Prescribe the comparisons outside $T$ in either direction. Change a single prescribed descent to an ascent. The ratio of the new count to the old count increases strictly with the number of descents in $T$. To see the direction, cut at the changed comparison. Additional descents shift the last value on the left down and the first value on the right up. Log-concavity lets us couple successive totals so exactly one side gets an additional descent.

The [proof](PROOF.md) gives the endpoint induction and proves the discrete conditional monotonicity argument directly. For the latter principle see also [Saumard and Wellner, Remark 6.2 on Efron's theorem](https://pmc.ncbi.nlm.nih.gov/articles/PMC4847755/).

## Related results

A search on 31 December 2026 of the paper's versions, citing literature, preprints, public problem catalogues and discussions located no earlier proof of the Boolean ratio chain. [Schweig's Theorem 1.1](https://math.okstate.edu/people/jayjs/sslatticepub.pdf) covers the convex-ear question in part (a). [Gao, Liu, Yang and Zhao, Theorem 1.3](https://arxiv.org/html/2608.15100v1) treat noncrossing partitions. [Larson and Stapledon, Example 4.9](https://arxiv.org/html/2504.20264v2#S4) give a counterexample to a broader assertion for doubly Cohen–Macaulay complexes.

## Verification

[DescentStep](../../lean/DescentStep.lean) checks the derivative sign, strict monotonicity and endpoint comparison given the integral bounds and endpoint data. [DescentSplit](../../lean/DescentSplit.lean) checks the weight and cumulative inequalities from the mass inequalities. [DescentCouple](../../lean/DescentCouple.lean) checks the finite coupling and the strict expectation comparison. [DescentRatio](../../lean/DescentRatio.lean) deduces the strict odds comparison from the split hypotheses and proves the final ratio chain for positive arrays satisfying the flip and reversal identities.

The permutation interpretation, density recursion and induction establishing these hypotheses, the stochastic comparisons and the identification with $h_k(T)$ remain in the written proof.

[The exact check](verify.py) tests every marked word through $n=10$ by rank insertion and compares all coefficients with direct permutation enumeration through $n=7$. These finite tests are supplementary.

From the repository root run

```sh
python3 -IBO results/boolean-descent-ratios/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py DescentRatio
```
