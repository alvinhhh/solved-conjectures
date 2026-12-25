# Linear stability for stable pairs

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/PairGapStability.lean) · [Graph checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

In [§9, printed page 24](https://arxiv.org/pdf/2612.30765v1#page=25), Huibo Xu asks how closely a near-extremal stable marriage instance resembles disjoint binary rotations covering the men.

For strict, complete preferences let $m$ be the number of distinct stable pairs and $S$ the number of stable matchings. Put $D=m/4-\log_2 S$. There are $g$ mutually incomparable binary rotations whose men take part in no other rotation, with
$$
 m-4g\le 20000D .
$$
The left side counts uncovered men plus the total number of male participants in discarded rotations, counted with multiplicity. In particular if $S\ge 2^{(1-\varepsilon)m/4}$, at most a $10000\varepsilon$ fraction of the men is uncovered. The linear order in $\varepsilon$ is sharp.

The argument quantifies the slack in Xu’s matching recurrence and charges comparable pairs even when the rotations have disjoint participants. The distance used here is measured in the original rotation poset. Priority is unconfirmed.

## Verification

[Set up the pinned Lean project](../../lean/README.md). From the repository root run

```sh
(cd lean && lake env python3 -B check.py PairGapStability)
python3 -IB results/rotation-stability/verify.py
```

[`PairGap.Shrink.stability`](../../lean/PairGapStability.lean) proves the antichain conclusion, exclusivity, counts and the equivalent integer-power inequality for finite rotation data. The input includes the participant chains, a history of partner changes, a decomposition of the reduced graph, and the quantitative matching estimate `GraphEstimate`. Lean proves the no-return implication, the bounds on touched components and the cost of deleting comparabilities.

The passage from actual marriage preferences to this representation, the quantitative graph estimate, the logarithmic interpretation and sharpness are written arguments. The optional Python program uses integer bounds on 107,800 labeled multigraphs, including parallel edges. Its branch comparisons round upwards. No computation is needed for the proof.
