# Two counterexamples at sample size two

The two Lean roots are [PairedLaw](../../lean/PairedLaw.lean) and [PairedPearson](../../lean/PairedPearson.lean). They formalize the [short counterexamples](short/README.md) to Conjectures 2 and 3 of [Huang, Dou, Kuriki and Lin, §4](https://doi.org/10.1016/j.jmva.2012.07.009).

## Density preservation

[PairedLaw.lean](../../lean/PairedLaw.lean) proves `PairedDensity.sorted_failure`. For a Borel measurable TP₂ probability density $f$, let two independent draws have the product of its induced law with itself. There exists such an $f$ for which the image of the product under
$$
 ((x_1,y_1),(x_2,y_2))\longmapsto(\max(x_1,x_2),\min(y_1,y_2))
$$
admits no Borel measurable TP₂ probability density. The conclusion quantifies over candidate versions. The product law, pushforward and absence of a density with the stated property are explicit.

[PairedDensity.lean](../../lean/PairedDensity.lean) integrates the pointwise inequality twice to give a necessary rectangle test. [PairedGrid.lean](../../lean/PairedGrid.lean) gives the input density on nine unit squares, proves normalization and TP₂, and rules out the squared mixed tail by a negative rectangle determinant.

## Pearson comparison

[PairedPearson.lean](../../lean/PairedPearson.lean) proves `PairedRank.strict_reversal` for two four-atom populations with common marginal laws. Arithmetic averages over the finite product $\{0,1,2,3\}^2\times\{0,1\}$ implement two independent draws and an independent common rank. The input correlations $-19/35<-15/35$ become $6/35>5/35$. For the second margin `equal_marginals` proves equality on every test function, and the first margin uses the same values on both sides.

The [written proof](PROOF.md) covers Conjecture 1, the full rank classification, density versions for the completed Lebesgue measure and the smooth Pearson reversal for every $n\ge2$. These statements are outside the formalization.
