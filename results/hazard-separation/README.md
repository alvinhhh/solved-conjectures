# Which distortions preserve power-mean failure-rate order?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/HazardTest.lean)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

For a fixed $r>0$ other than one, the answer for a single regular distortion is exactly

$$
D(u)=1-(1-u)^c,\qquad c>0.
$$

For **two** distortions write $a_i(z)$ for the derivative of $-\log(1-D_i(1-e^{-z}))$. Universal preservation holds precisely when the essential infimum of $a_X$ is at least the essential supremum of $a_Y$. In particular, for two ordinary copula diagonals of parallel maxima, the first must be the identity and the second must have factor at most one almost everywhere.

These statements concern proper laws with finite prefix integrals and a nonempty class of admissible inputs on each side. [The proof](PROOF.md) specifies the origin conditions for smoothness at positive ages and for smoothness through zero. An endpoint assignment $D(1)=1$ alone cannot ensure properness if a jump at one is allowed.

## Source and idea

Ibrahim A. Nafisah and Thamer Manshi, [*Rigidity and Exact Preservation Criteria for Power-Mean Failure-Rate Orders in Reliability Systems*](https://www.mdpi.com/2227-7390/15/1/55), Mathematics 15(1), 55 (2027), [published online 25 December 2026](https://doi.org/10.3390/math0004744793). This resolves the scalar conjecture of §6 Open Problem 1, the identical-marginal comparison of Open Problem 2 at positive indices, and the measurable-factor rigidity question in Open Problem 4 at positive nonunit indices. Here the cumulative distortions remain absolutely continuous and the factors positive almost everywhere. Heterogeneous systems are outside this scalar theorem.

A path moving at speed $v$ spends $v^{r-1}$ units of power per unit of cumulative hazard. Thus we can spend nearly all the power at a chosen level, independently on each side. Moving the first path before the second keeps both marginal inequalities true at every age. Smoothing works even when the factors jump, by changing to cumulative-hazard coordinates before taking the limit.

The source proves rigidity for a common regular copula diagonal. [Alomani, Kayid and Alanazi](https://doi.org/10.1186/s13660-025-03412-5) treat geometric and harmonic comparisons with multipliers. A search on 31 December 2026 of the article and its versions, related papers, preprints, public discussions and problem catalogues found no earlier general two-factor characterization for the positive nonunit indices.

## Verification

The [formal comparison](../../lean/HazardTest.lean) takes limits of bound-preserving tests to order two factor values and deduces constancy on a common tested set. Its hypotheses include realization of the tests. Additional formal results cover

- [speed, duration and cost](../../lean/HazardVelocity.lean) for traversing a prescribed length,
- [a strict reversal with bounded errors](../../lean/HazardGap.lean),
- [both prefix comparisons after one switch](../../lean/HazardPrefix.lean),
- [the sufficient integral inequality](../../lean/HazardSeparation.lean) with almost-everywhere bounds, and
- [the separating slope under the Fréchet bounds](../../lean/HazardSlope.lean).

The change of variables, entrance, selection of intervals, realization by smooth paths, differentiation and copula interpretation are proved in writing. The [rational examples](verify.py) illustrate the reversal for $a(z)=(1+z)^2$ at $r=2$ and $r=1/2$ using piecewise constant speeds. The proof supplies the smoothing argument.

From the repository root run

```sh
python3 -IBO results/hazard-separation/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py HazardTest
```
