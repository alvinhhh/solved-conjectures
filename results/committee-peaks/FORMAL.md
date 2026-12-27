# Formal scope

The four modules use Lean and mathlib 4.35.0 and namespace `CommitteePeak`. Compile `BurnsLoad` first, then `BurnsDraws` and `BurnsPeak`, then `BurnsAnswer`.

* [BurnsDraws.lean](../../lean/BurnsDraws.lean) defines `draws`. Its sample points are functions on `Fin n` with values in the $k$-subsets of a specified set of points of `Fin 12`. Every sequence receives the same weight, so repetitions are allowed between draws. A sequence belongs to `good` precisely when each point in the query belongs to some draw. The ratio `hit` of good to total counts is evaluated for every fixed singleton and pair by `hit_one` and `hit_two`.
* In [BurnsLoad.lean](../../lean/BurnsLoad.lean), `one` and `two` are the two closed formulas. The real inequalities `tangent` and `geometric` give monotone lower bounds on the tails of the sequences of $n$th powers. `one_min`, `two_min` and `reversal` prove the strict comparisons using exact rational arithmetic for the bounded parts.
* [BurnsPeak.lean](../../lean/BurnsPeak.lean) defines `bits` using natural logarithms and division by $12\log2$, and `UniquePeak` using all positive integer loads. It transfers the power inequalities to logarithmic efficiency.
* [BurnsAnswer.lean](../../lean/BurnsAnswer.lean) takes the arithmetic average of the hit probabilities over every $k$-subset query. The theorem `integer_reversal` proves both unique peaks, the strict order of their bit efficiencies, and the direct comparison against every positive integer two-point load.

For the continuous interpolation, [CommitteeInterpolation.lean](../../lean/CommitteeInterpolation.lean) proves `CommitteeReal.unrestricted_failure` from the full sum at 64 boxes and committee size 62. The global bounds, the remaining interpolation results and the asymptotic distribution use written proofs. See [the real-load calculations](real/README.md) for the exact checks of the lower-half maximum.
