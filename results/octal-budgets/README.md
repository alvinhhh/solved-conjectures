# A partizan octal game with the second uptimal as its only normalized unit

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/OctalBudget.lean) · [Finite checks](verify.py) · [Independent checks](check_outcomes.py)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 25 December 2026 UTC**

In [Liang’s Problem 8.5](https://arxiv.org/pdf/2612.33204v1#page=21) the last question asks if the only witness can be a positive game outside the listed types. In `0.51:0.17` every pair budget has the same normalized generator ↑² = {0 ∣ ↓∗}. This answers the second alternative when “witness” means the positive unit. There are **two heap pairs**, {18, 6} and {24, 6}, with primitive weights (1, −1) and (2, −1).

Every mixed support is contained in {6, 12, 18, 24}, contains 6, and meets {18, 24}. Conversely each such set works. Thus the game is properly partial budgetary, resolving this case of Problem 8.1. The unit is classical. The result is its occurrence as the only normalized unit and the exhaustive support classification for these rules.

[Proof and sources](PROOF.md) · [Lean statement](../../lean/OctalBudget.lean) · [Input hypotheses](../../lean/OctalFacts.lean)

## Reproduction

Follow the [pinned Lean setup](../../lean/README.md). From the repository root run

```sh
python3 -IB results/octal-budgets/verify.py
python3 -IB results/octal-budgets/check_outcomes.py
(cd lean && lake env python3 -B check.py OctalBudget)
```

The two Python programs independently check the finite game values and comparisons through heap 50 using the standard library. The second program also plays selected positions directly. Lean proves the all-size induction and exact support criterion from the move inequalities, finite comparisons and a uniform bound. The game semantics and that bound are justified in writing, as are the claims about all generators and the weaker convention. See [§8](PROOF.md#8-verification-scope) for the precise division.
