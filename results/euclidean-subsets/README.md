# Exact values for zero-sum subset selection

[Catalogue](../../README.md) · [Value formula](PROOF.md) · [Uniform bound](UNIFORM.md) · [Dimension three](THREE.md) · [Dimension four](FOUR.md) · [Four indices](FOUR-SUBSETS.md) · [Computing a threshold](EFFECTIVE.md)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 26 December 2026 UTC**

Consider any finite indexed family of at least $k$ vectors in the Euclidean unit ball of dimension $n\ge3$, with sum zero. How small a sum of $k$ distinct indices can one guarantee? Write $T(k)^2$ for the supremum over these families of the minimum squared norm. Equal vectors at different indices are allowed.

[Pinasco, §7](https://arxiv.org/pdf/2611.39059v1#page=11) asks for the values outside the already known cases. **The value is determined for all $n\ge3$ and $k\ge1$.** Write $p=n+1$, $R(p,j)=j(p-j)/(p-1)$ and $Q=\{\lfloor p/2\rfloor,\lceil p/2\rceil\}$. For $k\ge\max(4,\lceil p/2\rceil)$, write $k-q=pa_q+j_q$ with $0\le j_q<p$, and set $c_q=k-2a_q-1$. Then

$$
T(k)^2=\max_{q\in Q}\left(1+\frac{R(p,q)-1}{1+R(p,j_q)/[c_q(c_q-2)]}\right).
$$

For $k\le\lfloor p/2\rfloor$ the known answer is $R(p,k)$. The two remaining cases are $T(3)^2=1$ in dimension three and $T(3)^2=3/2$ in dimension four. The latter is a known central value.

The [uniform proof](UNIFORM.md) uses the first two moments of the rounding error and an exchange argument. It covers dimension five and higher. Balanced multiplicities of simplex vertices attain the bound. The other chapters give further conclusions.

* In every fixed dimension the [asymptotic argument](PROOF.md) classifies maximizing families for all sufficiently large $k$. The gap from the central value is asymptotic to an explicit positive constant times $k^{-2}$ on each noncentral residue class modulo $n+1$.
* The value is determined for every positive $k$ in [dimension three](THREE.md) and [dimension four](FOUR.md). The latter chapter also classifies every maximizing family for $k\ge4$.
* For [four indices](FOUR-SUBSETS.md), the value, all maximizing families and all possible attaining lengths are determined in each dimension $n\ge3$. For example $T(4)^2=11/8$ in dimension four, attained exactly at lengths $13j$ and $13j-5$ for integers $j\ge1$.

The [effective argument](EFFECTIVE.md) gives a computable threshold for the alternative proof of the value formula. The classification of all maximizing families at all cardinalities in higher dimensions remains open. [Zixuan He](https://doi.org/10.5281/zenodo.24914319) previously reported strict gaps and an approximation method. The proofs use Pinasco’s rounding and equality results and credit the earlier work in each chapter.

## Verification

For $k\ge\max(4,\lceil p/2\rceil)$, [EuclidExact.central_lower](../../lean/EuclidLower.lean) constructs finite zero-sum families attaining the maximum of the two candidate terms in [equation (1)](PROOF.md). The [Gram matrix calculation](../../lean/EuclidEqualizer.lean), the integer minimum and balancing within the construction are included. This gives the lower bound. The upper bound is proved in writing with an essential finite calculation in [§6 of the uniform proof](UNIFORM.md#6-the-remaining-finite-range). The [first verifier](verify_uniform.py) and [independent verifier](verify_independent.py) cover the same 43,512 signed cases by different estimates. The limits, equality classifications and threshold procedure are outside Lean.

The [construction](verify.py), [dimension three](verify_three.py), [four-index](verify_four_subsets.py) and [dimension four](verify_four.py) checks use exact arithmetic. These four checks are supplementary. Run all six programs in this directory with Python 3.10 or later.

```sh
for file in verify verify_three verify_four_subsets verify_four verify_uniform verify_independent
do
    python3 -IB "$file.py"
    python3 -IBO "$file.py"
done
```
