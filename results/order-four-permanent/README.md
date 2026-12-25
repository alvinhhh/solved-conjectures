# The maximum permanent at order four

[Catalogue](../../README.md) · [Proof and equality cases](PROOF.md) · [Maximum in Lean](../../lean/FourAnswer.lean) · [Deficit in Lean](../../lean/FourStability.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · The maximum, its attainment, integrality and deficit bound · Unrefereed · 25 December 2026 UTC**

In a $d$-dimensional array with four symbols per coordinate, suppose the entries are nonnegative and each line sums to one. For every $d\ge2$ the largest possible permanent is

$$
\boxed{\frac{8^d}{1536}\left(3^d+6+9(-1)^d\right)}.
$$

For $d=2,3,4,5,6$ the values are $1,8,256,5120,126976$. Put a one exactly where the coordinate sum vanishes in the Klein four group to attain the bound. Every maximizer is a zero-one array.

The proof splits each diagonal into two pairs in complementary products of two-element sets. Squaring the pair counts produces rectangles. The line sums then reduce the estimate to a scalar inequality with a strict gap at every fractional entry.

## Questions and prior work

Anna A. Taranenko asks for the order-four maximum in every dimension $d\ge3$ at the [end of Section 1 in the paper on order three](https://arxiv.org/pdf/2612.38702v1#page=3). The theorem covers arbitrary polystochastic arrays. The even-dimensional minimum is a separate question.

**Priority correction, 25 December 2026 UTC.** [Blake Stone’s paper of 24 December](https://github.com/blakestone-x/math/blob/8573891beee06893aec9725bae682663aeadb46c/Combinatorics/Taranenko-Order4-Polystochastic-Even-Maximum-20261224/paper.tex) proves the exact maximum for all binary arrays and for arbitrary arrays in even dimensions. It also gives an even-dimensional deficit identity and an upper bound in odd dimensions. We missed that paper in the initial search. The remaining maximum problem settled here allows fractional entries in every odd dimension $d\ge3$. Section 5 also classifies the maximizers up to relabelling.

Stone’s binary theorem already proves the maximality assertion for transversals in [Taranenko, Conjecture 2](https://arxiv.org/pdf/1612.01797v3#page=6). A Latin hypercube in $n$ dimensions gives an array with $d=n+1$ coordinates. Theorem 6 there already gives both group counts. [Theorem 10](https://arxiv.org/pdf/1612.01797v3#page=15) treats maximality in a restricted class. The [classification of zero permanent](https://arxiv.org/abs/2410.09546) concerns the other end of the range.

## What was checked

* [FourPerm.maximum](../../lean/FourAnswer.lean) uses the [sum over unordered diagonals](../../lean/FourDiag.lean). It proves the upper bound, a Klein group witness with that value and zero-one entries for every maximizer.
* [FourPerm.stability](../../lean/FourStability.lean) bounds the deficit below by $2^d/48$ times $\sum_x A_x(1-A_x)$. It uses the ordered sum divided by 24, which [FourPerm.permanent_eq](../../lean/FourDiag.lean) identifies with the diagonal sum. The parity bounds sharpen this coefficient except at $d=3$, where both give $1/6$. The bound controls fractionality alone.
* [Sections 5 and 6](PROOF.md#5-which-arrays-maximize) give written proofs of the complete classification up to independent symbol permutations and the Latin hypercube interpretation. In even dimensions the cyclic group of order four also attains the bound. The two descriptions coincide in dimension two.
* The checker compares direct diagonal enumeration and a recurrence for group sums through dimension four. It continues the recurrence through dimension twelve on the two group examples, the uniform array and two mixtures.

Run from the repository root using the [pinned Lean project](../../lean/README.md).

```sh
(cd lean && lake env python3 -B check.py FourStability)
python3 -IB results/order-four-permanent/verify.py
```
