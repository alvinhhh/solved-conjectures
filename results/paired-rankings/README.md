# One recourse rule for two rankings

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/PairedRanks.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

**[AFTD OP-4471](https://rainwangphy.github.io/aftd-platform/problems/#OP-4471).** A common random seed gives the simultaneous bounds B_L = min(m, K + m/L + hL). Each rule has a matching lower curve for one L independent of both budgets.

For every $1\le L\le m$, one rule costs at most $8B_L$ at every pair of budgets. Conversely, every rule costs at least $B_L/203$ for some fixed $L$ at all budgets, even with a separately optimized coupling for each edit. At agreement, the loss from a single rule having to handle every edit budget is of order $m^{1/6}$.

## Scope and earlier work

Here $K$ bounds disagreement between two rankings at each profile and $h$ bounds edits in each ranking. The simultaneous choice of $L$ matters. The result does not say that every inefficient rule is within a constant factor of some $B_L$. See the [discussion and references](PROOF.md#references) for the distinction from the common-ranking law.

The question is taken from the published mathematical statement on the AFTD list. A limited search through 25 December 2026 found no matching earlier answer. Priority remains unconfirmed.

## Verification

`PairedRanks.three_steps` proves the deterministic mismatch bound for the two endpoint pair systems and a three-step Hamming path. The realization by rankings, budget estimates, passage to lotteries, upper construction and simultaneous tradeoff are written proofs.

From the repository root, using the [pinned Lean project](../../lean/README.md), run

~~~sh
(cd lean && lake env python3 -B check.py PairedRanks)
python3 -IB results/paired-rankings/verify.py
~~~

The finite checks are supplementary.
