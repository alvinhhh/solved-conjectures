# The game chromatic number of every complete multipartite graph

[Catalogue](../../README.md) · [Formula and proof](PROOF.md) · [Lean theorems](../../lean/MixedFormula.lean) · [Implementation and checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Open problem 2 in the second version of Obszarski, Turowski and Zięba](https://arxiv.org/pdf/2304.12073v2#page=11) asks for an exact formula in the part sizes. The [six rules](PROOF.md#1-how-to-evaluate-the-formula) take one linear scan after sorting. The function `game_chromatic_number` in [verify.py](verify.py) accepts any nonempty list of positive integer sizes.

The new case has both singletons and pairs, with all other sizes arbitrary. Alice can save colours by making Bob open several large parts before she switches to opening a part on every turn. Each odd size in that initial segment requires a singleton, in addition to the singleton needed for her first move. Comparing these feasible initial segments with a strategy that reserves the pairs gives the exact minimum.

The proof uses [Bob's opening rule](../largest-opening/PROOF.md). The other branches use the [triples formula](../triple-parts/PROOF.md), [Jayasinghe's Theorems 4.1–4.3](https://arxiv.org/pdf/2610.12508v1#page=6) and [Turowski, Obszarski and Zięba's Table 1](https://arxiv.org/pdf/2304.12073v3#page=4). The latter authors already gave a polynomial algorithm in version 3.

## Verification

[MixedPrefix](../../lean/MixedPrefix.lean) constructs the phase plans. [MixedFormula](../../lean/MixedFormula.lean) proves the strict odd-count test, the exact minimum number of pool moves for those plans and the subsequent move count. [MixedLower](../../lean/MixedLower.lean) proves the two lower-bound comparisons from the aggregate play identities and inequalities. The graph reduction, strategies, extraction of counts from play, selection of the largest occurrences and combination of the separate cases are written arguments.

The checker independently minimises and maximises over all legal numerical moves for both players. It compares all 9,295 integer partitions of orders 1 through 25 with the formula, including 4,508 with both singletons and pairs. It also checks five instances of the odd exception in the last rule.

From the repository root run `python3 -IB results/part-formula/verify.py` and `(cd lean && lake env python3 -B check.py MixedFormula)`.
