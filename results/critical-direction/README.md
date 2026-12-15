# Which rate directions preserve likelihood-ratio order?

[Catalogue](../../README.md) · [Exact proof](PROOF.md) · [Lean classification](../../lean/DirectionEqual.lean) · [Stationary equations](../../lean/DirectionStationary.lean) · [Sign correction](EXAMPLE.md) · [Numerical supplement](DECIMALS.md)

**✅ Fully Lean verified · Unrefereed**

For maxima of two independent exponential lifetimes, add $h(1,c)$ to the ordered positive rates, where $h>0$ and the rates stay ordered. The density of the original maximum divided by the new density is nondecreasing for every such comparison exactly when
$$
 -1\le c\le c_*.
$$
The ratio is strictly increasing even at $c_*$. There is no smallest failing positive slope.

**Exact answer.** The [proof](PROOF.md) specifies $c_*$ as the least positive slope for which three explicit equations have a solution on a compact rectangle. Equivalently it is the reciprocal of the maximum of an explicit function there. Both descriptions eliminate the quantifiers over lifetimes and admissible changes. Lean proves the maximum is attained, that the equations have a least positive solution in the slope variable, and that $1<c_*<10.663648278537377690$. A finite counterexample realizes the upper obstruction.

**Numerical refinement.** The [computer-assisted supplement](DECIMALS.md) additionally proves
$$
 10.663648278537377689<c_*<10.663648278537377690
$$
and locates a unique stationary zero in the smaller box stated there. The lower decimal bound and uniqueness use exact interval arithmetic outside Lean.

## Question and prior work

[Emanouilidis and Wang (2019), Theorem 3.1 and p. 255](https://doi.org/10.22436/jmcs.019.04.05) establish slopes through 5 in this notation and ask for the smallest failing slope. Their parameter $b$ in Theorem 3.1 is $c+1$. [Wang and Cheng (2021), Theorem 2.1 and §3](https://www.columbia.edu/~bc2159/LRO2.pdf#page=5) establish slopes through 10, report an estimate near 10.78 and leave the endpoint open. We use their directional derivative reduction.

The rates in [their Example 2.3](EXAMPLE.md) give a positive ratio derivative at every positive time. A replacement at the same slope, from $(27,38)$ to $(28,50)$, has a negative derivative at $\log(6/5)$. Both signs are formalized.

[Haidari, Sattari and Barmalzan (2022), pp. 115–119](https://doi.org/10.52547/jss.16.1.109) restate a sufficient region of [Wang and Laniado (2015)](https://doi.org/10.1016/j.orl.2015.01.012). For $c>1$, any step $0<h<(\lambda_2-\lambda_1)/2$ gives $\mu_2>\lambda_2$, $\mu_2-\lambda_2>\mu_1-\lambda_1$ and $\mu_1<(\lambda_1+\lambda_2)/2$. These inequalities exclude all five pieces of the quoted region, so it cannot certify these directions for all admissible steps.

A targeted literature search through 12 December 2026 found no earlier sharp classification. Coverage is incomplete, including the full 2015 text and possible corrections. No priority claim is made. The [higher-dimensional cone question](https://www.columbia.edu/~bc2159/LR5.pdf#page=3) has different quantifiers.

## Fixed starting sizes

The [series-system supplement](allocation/README.md) fixes both starting sizes and the new smaller size. A single integer inequality then decides whether **every** admissible larger size gives likelihood-ratio order. If it fails, all sufficiently large choices fail for uniform components. This strengthens the negative answer to [Jiantian Wang’s allocation question, p. 187](https://www.naturalspublishing.com/files/published/6x62r38mi4ii65.pdf#page=5), which already follows from the slope-12 comparison above by a decreasing change of variable.

[AllocAnswer](../../lean/AllocAnswer.lean) treats the probability model and the derivative comparison. The supplement explains the absolute-continuity step in writing. Run `lake env python3 -B check.py AllocAnswer` in `lean` and `python3 -IB allocation/verify.py` here to reproduce it.

## Verification

[Rebuild the Lean proofs](../../lean/README.md) using the [pinned dependencies](../../lean/lake-manifest.json) and [declaration list](../../lean/proofs.json). The theorem `CriticalDirection.classification` treats strictly ordered starting rates and permits final ties. The theorem `CriticalDirection.ordered_classification` includes initially equal rates. The CDF is the probability of the maximum event under a product of independent exponentials.

From the repository root, run the four roots together to cover 23 modules and 86 named declarations, including the two explicit slope-12 comparisons.

```sh
(cd lean && lake env python3 -B check.py DirectionEqual DirectionFinite DirectionComparison DirectionTwelve)
```

Run `python3 -B verify.py` in this directory with Python 3.10 or later to check the examples and both independent interval calculations. The [first program](enclose_direction.py) imports [critical.py](critical.py). The [second program](independent.py) uses separate arithmetic and subdivision. Neither requires third-party packages.
