# What the rank comparison proves

[`HungSample.counterexamples`](../../lean/HungStatements.lean) gives strict comparisons for three choices of quantile and their indicated reflections. Together they disprove [Conjectures 1–3](SOURCES.md). The statement starts with probability laws on the real line and computes Pearson correlations on the product sample. The ranks are counted from one.

## The sample

For a sample $x$, [`rankVal x i`](../../lean/HungSample.lean) is the least threshold at which at least $i$ coordinates have been observed. [The threshold lemma](../../lean/HungRank.lean) proves that this order statistic is measurable. Both ranks in `rho` use the same product measure and the same sample point.

[`Admissible`](../../lean/HungAdmissible.lean) checks the probability law, absence of atoms, independence and common distribution of the coordinate projections, integrability of the moments and strictly positive variance at every valid rank. [`Law`](../../lean/HungAdmissible.lean) adds a measurable density, zero outside the given open interval and positive inside. The [change of variables](../../lean/HungJacobian.lean) identifies this density with the law of the quantile of a uniform variable. No lower bound on the derivative at the endpoints is needed.

## The calculation

Ties have [probability zero](../../lean/HungDistinct.lean). A sample with no ties tells us which observation occupies each rank and which observations precede it. For adjacent ranks at $u<t$ on the uniform scale, all remaining coordinates lie below $u$ or above $t$. The [cell partition](../../lean/HungCells.lean) and [integration over the remaining coordinates](../../lean/HungPair.lean) give a weight of $u^{i-1}(1-t)^{n-i-1}$. [Normalizing](../../lean/HungCounting.lean) by the integral of the constant function one cancels the number of ways to choose the labels.

[`marginal_law` and `adjacent_law`](../../lean/HungLaw.lean) transport these integrals through an increasing quantile. [HungBeta](../../lean/HungBeta.lean) evaluates monomials, [HungBridge](../../lean/HungBridge.lean) sums the moments and [HungProfile](../../lean/HungProfile.lean) compares the correlations, including their signs. [`rho_eq_corr`](../../lean/HungStatements.lean) identifies the resulting numbers with the coefficients on the original probability space.

## The witnesses

* `two_positions` uses $Q(u)=u^2$ at $n=3$. The correlation at rank one is smaller than the correlation at rank two. This reverses the separate endpoint clause of Conjecture 1.
* `three_positions` uses $Q(u)=u^{11}$ at $n=4$. The correlations increase strictly, so the proposed middle maximum fails. The density decreases strictly on $(0,1)$. [Negation](../../lean/HungNegative.lean) produces an increasing density on $(-1,0)$ in both examples and [reverses the rank order](../../lean/HungReflect.lean).
* `central_minimum` uses $Q(u)=22+v+21v^3$, $v=2u-1$, at $n=4$. Its [density](../../lean/HungShapes.lean) is symmetric about 22 and strictly increases up to that point before decreasing. The middle correlation is smaller than both neighbours, and twice its value is smaller than their sum. These inequalities contradict Conjectures 2 and 3 respectively.

The [written proof](PROOF.md) translates the cubic by $-22$ and reflects the powers about $1/2$ instead of zero. Adding a constant leaves each centred variable unchanged. The written argument also covers both comparisons at $n=5$, bounded endpoint examples, the all-lag mode rule for powers and arbitrarily many peaks. These extensions lie outside the Lean theorem.
