# Which hazard families force a linear cumulative distortion?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ScaleTest.lean)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

For phase-type lifetimes with arbitrarily many states, preserving the joint stochastic and power-mean failure-rate premises is as restrictive at **positive nonunit indices** as it is for general smooth inputs. The cumulative-hazard distortion must be linear. At nonpositive indices its derivative must be nondecreasing, and at index one every regular distortion works. These statements assume a common distortion and a nonempty admissible class.

The [proof](PROOF.md) also gives the following tests.

- **Weibull and gamma.** Above index one every regular distortion works between ordered admissible laws. At other indices the proof gives one-variable profile tests. For Weibull laws the shapes must agree. For gamma laws shape and rate have opposite order requirements.
- **Bathtub hazards.** A countable set of inequalities on rational steps characterizes preservation for the whole smooth class with positive finite starts, including the strict single-trough convention.
- **Specified parameters.** Differences of level intervals give exactly the failing log scale ratios for each pair of shapes, even for a fixed phase count or a prescribed bathtub model. For indices at least one each individual comparison has a single threshold. The general functional tests need not be finite algorithms.

The main difficulty is transferring a failure of preservation to a finite Markov chain. A Poisson clock with state-dependent absorption approximates the desired hazards. Falling factorials control their order of vanishing at the origin. An exponential bound keeps the tail comparisons valid even after conditioning on survival.

## Source and related results

Ibrahim A. Nafisah and Thamer Manshi, [*Rigidity and Exact Preservation Criteria for Power-Mean Failure-Rate Orders in Reliability Systems*](https://www.mdpi.com/2227-7390/15/1/55), Mathematics 15(1), 55 (2027), [published online 25 December 2026](https://doi.org/10.3390/math0004744793), §6 Open Problem 3. The source already treats constant hazards and proportional hazards with all baselines allowed. The Weibull aging criterion concerns a single hazard. Here both lifetimes vary within the specified family, subject to both order premises.

The gamma quantile comparison is classical. See [*Dispersive ordering — Some applications and examples*, Example 2 and the following discussion](https://web.pdx.edu/~kochar/Papers/d_papers/STATISTICAL%20PAPERS_2006.pdf#page=5). [Alomani, Kayid and Alanazi](https://doi.org/10.1186/s13660-025-03412-5) give earlier harmonic and geometric preservation results for order statistics. The positive-index construction begins with the [general scalar comparison](https://github.com/alvinhhh/solved-conjectures/blob/822996f7120946e413dd28135bd2736a02c5ed4f/results/hazard-separation/PROOF.md). The additional step is to realize a strict reversal within the phase-type family while preserving every marginal prefix.

A search on 31 December 2026 of the source and its versions, related literature, preprints, discussions and public solution catalogues found no earlier equivalent phase-type classification. The short interval since the source appeared limits citation coverage.

## Verification

Lean verifies the [failure-set inclusion criterion](../../lean/ScaleTest.lean), [rational separation, openness and inclusion of the passing endpoint](../../lean/ScaleWindows.lean), and a [finite survival-weighted error bound](../../lean/PhaseError.lean). The scale substitution, parameter comparisons, approximation arguments, origin and tail estimates, and applications to the four families are proved in writing.

The [arithmetic examples](verify.py) check sample coefficients of the Poisson shift and compute one fractional-power comparison in two coordinates. The step factor in that illustration is discontinuous and lies outside the regular class. No finite sampling is used to infer a universal claim.

From the repository root run

```sh
python3 -IBO results/phase-type-preservation/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py ScaleTest
```
