# Increasing correlation can shrink a Gaussian maximum’s quantile gap

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/GaussianReversal.lean)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

**False for every dimension $n\ge3$.** Give one coordinate a large negative mean and the others mean zero. With common correlation just above $-1/(n-1)$, the upper end of a certain quantile interval moves left faster than its lower end. The comparison holds for $n=2$ and also in any dimension when both correlations are nonnegative.

## Question

Xuan Leng, Jinsen Zhuang and Taizhong Hu, [Dispersive Ordering for the Multivariate Normal Distribution](https://doi.org/10.1017/S0269964815000327), *Probability in the Engineering and Informational Sciences* 30 (2016), 141–152, [Conjecture 4.3 on p. 152](https://www.academia.edu/129294888/Dispersive_Ordering_for_the_Multivariate_Normal_Distribution). For Gaussian coordinates of unit variance and a fixed vector of means, must every quantile interval of their maximum widen or stay the same when the common correlation increases within $[-1/(n-1),1]$?

[The proof](PROOF.md) computes the derivative of a quantile as a ratio of integrals over faces. Near the lower correlation endpoint the ratio reduces to two simplex integrals. A polynomial correction forces the ratio to turn upward. [The three-dimensional example](EXPLICIT.md) gives two specific positive definite covariance matrices and explicit bounds, independently of the limiting argument.

## Related results

The original paper also asks about comparison to a single normal variable. That question and the example changing the number of coordinates are distinct from this fixed-dimension comparison. Peter Cotton’s [The Width of the Conformal Fan, Proposition 6](https://conformalprediction.net/papers/fan/conformal-fan.pdf) treats standard normal marginals. Common translation covers equal means. Our example uses unequal means held fixed across the two vectors. [Damron, Houdré and Özdemir, Lemma A.5](https://alea.impa.br/articles/v21/21-09.pdf) compare shifts at fixed independence.

A search on 31 December 2026 by title, DOI, authors, conjecture number and Gaussian maximum order terms, including citation indexes and public solution catalogues, found no earlier resolution of the arbitrary-mean comparison. This search cannot exclude unindexed work.

## Verification

[GaussianTail](../../lean/GaussianTail.lean) proves the general sign identity, the limit and the existence of an increasing pair. [DispersiveMove](../../lean/DispersiveMove.lean) converts two directional derivatives into a strict contraction. [GaussianReversal](../../lean/GaussianReversal.lean) combines these steps for every $m=n-3$, assuming the two analytic limits, positive densities with the specified directional derivatives, and the CDF and inverse properties. [GaussianRatio](../../lean/GaussianRatio.lean) evaluates the three-dimensional boundary integrals and proves the strict comparison at 8 and 9. [PairMonotone](../../lean/PairMonotone.lean) proves the finite weight inequality used for nonnegative correlations.

The Gaussian density calculation, slice convergence, finite error estimates and remaining arguments about the positive cases are proved in writing. The proof does not depend on numerical integration. The [supplementary checker](verify.py) verifies the identity coefficient by coefficient for dimensions 3 through 50, encloses the ratio gap by rational bounds and checks scalar estimates in the explicit example.

From the repository root, with the [pinned Lean environment](../../lean/README.md), run

```sh
python3 -IBO results/gaussian-dispersion/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py GaussianReversal GaussianRatio PairMonotone
```
