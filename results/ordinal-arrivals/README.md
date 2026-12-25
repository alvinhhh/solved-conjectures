# Adjustment cost under batched arrivals

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/AnchorFull.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

**[AFTD OP-4470](https://rainwangphy.github.io/aftd-platform/problems/#OP-4470).** With a common ranking, a deterministic online policy changes Oₙ(h√t) old owners at batch t. A fixed schedule forces Ωₙ(hT√T) total changes even with foresight.

The policy splits long blocks and repairs only the rounds crossing block boundaries. In the lower bound, repeated front insertions expose every alignment of a fixed interval. Either a run has no constant group of observations or a single middle insertion forces many old anchors to change owner.

## Scope and earlier work

The model requires distinct owners in every aligned round, even the last incomplete one. The older [fixed-population question](https://rainwangphy.github.io/aftd-platform/problems/#OP-4259) compares probability laws on two rankings of the same goods. [Yang, Theorem 3.2](https://arxiv.org/pdf/2209.03286#page=3) treats ordinary EF1 with identical valuations. Here the adversarial sequence is fixed in advance and every feasible trajectory pays the lower bound.

The question is taken from the published mathematical statement on the AFTD list. A limited search through 25 December 2026 found no matching earlier answer. Priority remains unconfirmed.

## Verification

`AnchorShift.anchor_shift_observed_full` proves the second branch for one interval, including periodicity and the sharp $q$-anchor count for $q$ divisible by $n$. The online policy, the first branch, the fixed schedule, summation over stages and final constants are written proofs.

From the repository root, using the [pinned Lean project](../../lean/README.md), run

~~~sh
(cd lean && lake env python3 -B check.py AnchorFull)
python3 -IB results/ordinal-arrivals/verify.py
~~~

The finite checks are supplementary.
