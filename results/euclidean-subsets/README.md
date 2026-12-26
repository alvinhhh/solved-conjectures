# Exact values for zero-sum subset selection

[Catalogue](../../README.md) · [General proof](PROOF.md) · [Dimension three](THREE.md) · [Dimension four](FOUR.md) · [Four indices](FOUR-SUBSETS.md) · [Computing a threshold](EFFECTIVE.md)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

Consider any finite indexed family of at least $k$ vectors in the Euclidean unit ball of dimension $n\ge3$, with sum zero. How small a sum of $k$ distinct indices can one guarantee? Write $T(k)^2$ for the supremum over these families of the minimum squared norm. Equal vectors at different indices are allowed.

[Pinasco, §7](https://arxiv.org/pdf/2611.39059v1#page=11) asks for the values outside the already known cases. We obtain the following results.

* [Every fixed dimension](PROOF.md) has an exact formula for all sufficiently large $k$. The proof also classifies the maximizing families eventually. The gap from the central value is asymptotic to an explicit positive constant times $k^{-2}$ on each noncentral residue class modulo $n+1$.
* The value is determined for every positive $k$ in [dimension three](THREE.md) and [dimension four](FOUR.md). The latter chapter also classifies every maximizing family for $k\ge4$.
* For [four indices](FOUR-SUBSETS.md), the value, all maximizing families and all possible attaining lengths are determined in each dimension $n\ge3$. For example $T(4)^2=11/8$ in dimension four, attained exactly at lengths $13j$ and $13j-5$ for integers $j\ge1$.

The [effective argument](EFFECTIVE.md) computes a sufficient threshold for the value formula. The classification can require a larger threshold. The general finite problem in higher dimensions remains open. [Zixuan He](https://doi.org/10.5281/zenodo.24914319) previously reported strict gaps and an approximation method. The proofs use Pinasco’s rounding and equality results and credit the earlier work in each chapter.

## Verification

Put $p=n+1$. For $k\ge\max(4,\lceil p/2\rceil)$, [EuclidExact.central_lower](../../lean/EuclidLower.lean) constructs finite zero-sum families attaining the maximum of the two candidate terms in [equation (1)](PROOF.md). The [Gram matrix calculation](../../lean/EuclidEqualizer.lean), the integer minimum and balancing within the construction are included. This gives the lower bound. The upper bounds, limits, general equality classifications and termination of the threshold procedure are written arguments.

The [construction](verify.py), [dimension three](verify_three.py), [four-index](verify_four_subsets.py) and [dimension four](verify_four.py) checks use exact arithmetic. These supplementary checks require only Python 3.10 or later. Run them in this directory.

```sh
for file in verify verify_three verify_four_subsets verify_four
do
    python3 -IB "$file.py"
    python3 -IBO "$file.py"
done
```
