# Formal scope of the sampling counterexample

[SamplingDeficit.lean](../../lean/SamplingDeficit.lean) proves `SamplingDeficit.remark_4_2_false`. For every integer \(n\ge 9\) there is a population of \(N=n+1\) values attaining both 0 and 1 in \([0,1]\), and a confidence parameter \(\delta\in(0,1)\), for which the failure probability exceeds \(\delta\) with the multiplier proposed in [Bardenet and Maillard, Remark 4.2](https://arxiv.org/pdf/1309.4029v2#page=20).

The population is a single one among zeros. The proof uses \(\delta=15/(16N)\), the full piecewise correction and the finite uniform distribution on all size-\(n\) subsets of labels. Both standard deviations use the respective subset cardinality as divisor. The theorem `proposal_too_small` gives strict failure on omitting the one, so equality at a boundary is immaterial.

The positive concentration inequality, sharpness, finite multiplier comparisons and other literature comparisons are established separately in writing. The formal result concerns the proposed improvement alone. It leaves the published Lemma 4.1 and Theorem 4.3 intact.
