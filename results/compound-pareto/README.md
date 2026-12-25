# Compound negative binomial sums can reverse stochastic dominance

[Catalogue](../../README.md) · [Explicit counterexample](PROOF.md) · [General tail expansion](TAILS.md) · [Lean source](../../lean/ZengCounterexample.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Geometric counterexample · Unrefereed · 25 December 2026 UTC**

[Zeng, Zou, Su and Hu, §5 immediately after Theorem 5.1](https://arxiv.org/pdf/2511.00764v2#page=25) ask whether their characterization for compound binomial distributions extends to negative binomial counts. **Both proposed equivalences fail in the sufficiency direction.** The necessary conditions still hold when the comparison is required for every probability parameter at fixed shape.

Suppose $Y$ is the sum of $N$ iid jumps with law $F$, independent of $N$. For independent copies $Y_i$, (SD) requires $\sum_i\eta_iY_i\le_{\rm st}\sum_i\theta_iY_i$ when $\theta$ is majorized by $\eta$. The weaker (SD*) requires this comparison when $\eta$ concentrates the total weight on one coordinate. The proposed sufficient conditions on $F$ are respectively concavity and subadditivity of $x\mapsto\Pr(Z>1/x)$ for $x>0$ and $Z\sim F$.

For a standard Pareto jump this function is $\min(x,1)$. Take $\Pr(N=k)=(1-q)q^k$ for $k=0,1,\ldots$ and $q=1/10000$. Then

$$
\Pr(Y_1>16)>\Pr(Y_1+Y_2>32).
$$

This contradicts even (SD*) at equal weights. The [proof](PROOF.md) gives a rational lower bound of $4\cdot10^{-12}$ on the gap. The [Lean proof](../../lean/ZengCounterexample.lean) constructs the Pareto probability measure, forms its geometric mixture of convolution powers, and proves the jump conditions and strict inequality in `CompoundPareto.jump_conditions` and `CompoundPareto.counterexample`. The two independent copies on the right are represented by convolution.

The [written extension](TAILS.md) proves failure with the same jumps for **every** positive shape, every interior probability parameter and every fixed strict majorization. It gives the second-order expansion for any nonnegative integer count of finite third moment. Variance above the mean forces the reverse comparison at every sufficiently large threshold. The extension, the converse and the continuous examples with essential infimum zero are written results.

## Relation to earlier work

* The question and notation are taken from [arXiv:2511.00764v2](https://arxiv.org/abs/2511.00764v2), Definitions 2.2–2.3 and Theorems 2.4–2.5 and 5.1. The [journal article](https://doi.org/10.1007/s10479-026-07354-z) was located, but we have not verified the question's wording in that edition.
* [Chen, Hu, Shneer and Zou, Remark 5](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/stochastic-dominance-for-linear-combinations-of-infinitemean-risks/93318CB01EFDDE5A18671FEB6DC303A8) discuss compound mixed Poisson laws. Mixing a common intensity preserves the comparison conditional on that intensity and then unconditionally. Independent draws from the mixed distribution have independent intensities. The iid assertion fails even with continuous jumps of essential infimum zero, as explained in [both proofs](TAILS.md#what-happens-when-the-poisson-intensity-is-random).
* [Omey and Willekens (1986), Theorem 2.3(i)](https://doi.org/10.1016/0304-4149(86)90105-5) give earlier second-order asymptotics for randomly stopped sums. With an analytic count generating function, the leading logarithmic correction in the scalar Pareto case already gives a route to the equal-halves comparison by using counts $N$ at $t$ and $N_1+N_2$ at $2t$. See also [Geluk, Peng and de Vries, Theorem 2.1](https://casperdevries.nl/wp-content/uploads/2021/08/99088.pdf#page=6) for convolution expansions. The direct argument here handles arbitrary fixed nonnegative weights, keeps the constant term at order $t^{-2}$ and only assumes a finite third count moment.
* [Liu and Mao, Theorem 1 and Proposition 1](https://arxiv.org/pdf/2609.25452#page=6) give a related criterion over all time horizons. With shape as time, the compound negative binomial process has Lévy tail $\sum_{k\ge1}q^k T_k(t)/k$, where $T_k$ is the $k$-jump tail. This follows by expanding the logarithm of the count generating function. For the Pareto jumps, $T_1(16)=2T_1(32)$ but $T_2(16)>2T_2(32)$ by the [two-jump formula](PROOF.md#two-jumps). For small $q$ the inverted Lévy tail therefore fails subadditivity at $1/32+1/32$, so their criterion also implies failure at some shape. The direct counterexample fixes the shape and gives exact thresholds.

No claim of historical priority is made. See the [Lean instructions](../../lean/README.md) for a full check. From this directory, `python3 -IB verify.py` checks the rational bounds and independently encloses the two integrals by rectangles.

Run both checks from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py ZengCounterexample)
python3 -IB results/compound-pareto/verify.py
~~~
