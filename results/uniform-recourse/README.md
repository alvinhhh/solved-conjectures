# A uniform error bound for ordinal EF1 lotteries

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/DominoRate.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

**[AFTD OP-4472](https://rainwangphy.github.io/aftd-platform/problems/#OP-4472).** For all 1 ≤ h ≤ m, the eighth power of the relative error from √((h−1/2)m) is at most 46⁸ h/m, including odd m.

The rule assigns random marks to goods so that the marks follow the goods when ranks move. For the lower bound, averaging over bins controls the loss in the rotation tests. Together the estimates yield a relative error of at most $46(h/m)^{1/8}$.

## Scope and earlier work

The [fixed-budget theorem](https://rainwangphy.github.io/aftd-platform/problems/#OP-4259) already gives the leading constant for each fixed $h$ as even $m$ grows. The uniform bound gives the same asymptotic along every sequence with $h=o(m)$ and covers an odd last good. The proof credits the earlier rotation and zone arguments.

The question is taken from the published mathematical statement on the AFTD list. A limited search through 25 December 2026 found no matching earlier answer. Priority remains unconfirmed.

## Verification

`DominoRate.domino_count_nat` formalizes the discrete optimization leading to (3.8), from the stated mass and height bounds. The lottery construction, coupling, derivation of the constraints from edits, averaging and final rate are written proofs.

From the repository root, using the [pinned Lean project](../../lean/README.md), run

~~~sh
(cd lean && lake env python3 -B check.py DominoRate)
python3 -IB results/uniform-recourse/verify.py
~~~

The finite checks are supplementary.
