# Knowing the objective improves pairwise independent sampling

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Mixture in Lean](../../lean/AdaptiveMix.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Suppose a random set must include element $i$ with probability $p_i$. Every two inclusion decisions must be independent. How much does it help to know the function that will score the set before we choose the distribution?

For nonnegative monotone submodular scores, it changes the first correction to $1-1/e$. The improvement holds even when all the inclusion probabilities can differ.

## Answer

Write $f^+(p)$ for the largest expected score with the prescribed probabilities, and $f^{++}(p)$ for the largest with pairwise independence as well. There is an absolute $\eta>0$ such that for all sufficiently large $n$, every $p\in[0,1]^n$ and every such score $f$,
$$
 f^{++}(p)\ \ge\
 \left(1-\frac1e+\frac{1/e+\eta}{\sqrt n}\right)f^+(p).
$$

For equal marginals, [Reperta Laboratory and Jehu Lara, §10, p. 17](https://hexagonmath.org/pdf/2612.07678v1#page=17) ask whether the limiting coefficient, if it exists, exceeds $1/e$. The inequality proves the stronger statement $\liminf_{n\to\infty}\sqrt n\,\gamma_2^=(n)>1/e$. The value of the coefficient and the existence of a limit remain open.

## Why the score matters

A sampling rule that has to work for every score can miss the structure of a particular one. For example, if we score a set by counting how many blocks it hits, taking one element from each block can be worth far more than taking the same number at random.

The difficulty is to find useful blocks for a score that comes with no partition. The [proof](PROOF.md) assumes the improvement vanishes. Then every partition must divide the expected value of an optimal set almost in proportion to block size. This forces some nearly disjoint sets of about $\sqrt n$ elements to carry unusually high value. A new sampling rule occasionally selects one of these sets in full. It adjusts the remaining probabilities to preserve every pair constraint. The resulting gain contradicts the assumption.

## Earlier work

[How fast limited independence approaches the correlation gap $e/(e-1)$](https://hexagonmath.org/2612.07678v1) gives the coefficient $1/e$ for a **single** law serving every score with equal marginals (Theorem 3). Its §5 exhibits a gain for one block example, §7 develops the comparison with independent copies, and Proposition 19 gives an upper bound on the objective-dependent constant. The new step is to force a gain uniformly over scores. A search on 31 December 2026 UTC for the paper, its revisions and related work on pairwise independence and submodular correlation gaps found no earlier proof of this strict uniform bound.

## Verification

[AdaptiveMix.lean](../../lean/AdaptiveMix.lean) proves the rational identities and inequalities for the mixture in §4, including the rounding variance, nonnegative weights, marginal and pair probabilities, and thinning. It assumes the stated parameter bounds. The construction of random sets, submodular comparisons, concentration arguments and limiting estimates are in the written proof.

After the [Lean setup](../../lean/README.md), run these commands from the repository root.

```sh
(cd lean && lake env python3 -B check.py AdaptiveMix)
python3 -IB results/adaptive-pairwise/verify.py
```

The Python check uses exact fractions. It tests the count laws and pair probabilities, then enumerates small distributions including unequal thinning probabilities. The theorem does not rely on the examples.
