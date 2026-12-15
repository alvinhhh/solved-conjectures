# Recognizing the $E_8$ roots from one distance sum

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/FisherPair.lean) · [Certificate](verify.py) · [Independent reconstruction](crosscheck_fisher.py)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 15 December 2026 UTC**

## Result

Take 240 points in $\mathbb R^8$, allowing repetitions. Suppose the sum of their fourteenth powers of distance from $x$ is constant as $x$ ranges over a sphere with center $c$ and positive radius. If even one point differs from $c$, the list consists of the **240 distinct roots of $E_8$**, up to a common positive scale, an orthogonal transformation and translation by $c$.

This answers [Tirasan Khandhawit, Conjecture 4.2, page 11](https://arxiv.org/pdf/2612.17520v1#page=11). It is enough to test one sphere, and the distances of the given points from its center are unrestricted.

The same proof establishes the cases $p=4,6,7$ of **Conjecture 4.3** in every dimension $d\ge 2$. The table gives the minimum count required away from the center, counting repetitions, provided that count is nonzero.

| Power of distance | Lower bound |
|---|---|
| 8 | $d(d+3)/2$ |
| 12 | $d(d+1)(d+5)/6$ |
| 14 | $d(d+1)(d+2)/3$ |

Equality forces a common positive radius for the noncentral points, and their directions form a tight spherical $p$-design. The existence of a tight design can depend on the dimension. Other values of $p$ in the general conjecture remain outside this result.

## Method and prior work

Khandhawit gives the harmonic expansion, the paired radial correction, the bound from its positivity and the specific $E_8$ angular polynomial. The paper proves the cases $p=3,5$ and identifies an obstacle to the same estimate at $p=7$. We keep the radial coefficients together. Replacing just one ratio by a smaller one leaves a polynomial in three nonnegative variables and one angular variable. An exact sign certificate gives a uniform penalty of at least one eighth times the squared difference of the $p$th powers of the two radii.

The spherical Fisher bounds are due to [Delsarte, Goethals and Seidel](https://doi.org/10.1007/BF03187604). We use [Bannai and Sloane, Theorem 7](https://doi.org/10.4153/CJM-1981-038-7) for uniqueness once the directions are a tight 7-design in dimension eight. [Khandhawit's earlier planar theorem and discussion of repetitions](https://arxiv.org/pdf/2612.15239v1) already cover the two-dimensional cases here.

On 15 December 2026 we checked the [source record](https://arxiv.org/abs/2612.17520), related work on spherical and Euclidean designs, constant distance potentials and unrestricted radii, and searches by title, identifier and author. The screens included [the reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/26e8ea0280ab43a5507e500fb890d152258134fd), [AFTD](https://github.com/rainwangphy/aftd-platform/tree/c98cdd45ea4fad6d9ad0cac28188c81e762c9b87), SCOPE, Flare, TrureTuring, DataCite and Zenodo. We found no earlier answer to the unrestricted-radius $E_8$ question or these general bounds in dimensions at least three. A recent paper can be missing from indexes. Priority is unconfirmed.

## Verification

[`RadialDesign.certified_bound`](../../lean/FisherPair.lean) proves the quantitative inequality, the cardinality bound and the two rigidity conclusions on powers and pairwise kernel values from the harmonic moments, diagonal, positivity and scalar inequality specified in the theorem. The [ratio contraction](../../lean/FisherAmp.lean) and [finite summation](../../lean/FisherMoment.lean) are included. The three modules have 12 registered declarations.

The harmonic specialization, algebra producing the certificate, its exact computation and identification of the design remain outside Lean. The two Python programs check 735,750 signs. The second reconstructs the polynomial independently from the harmonic differential equation and compares every coefficient by interpolation. The calculations use only integers and exact fractions.

From the repository root, follow the [pinned Lean setup](../../lean/README.md) and run

```sh
(cd lean && lake env python3 -B check.py FisherPair)
python3 -IB results/fisher-rigidity/verify.py
python3 -IB results/fisher-rigidity/crosscheck_fisher.py
```

The Python programs require Python 3.8 or newer and the standard library.
