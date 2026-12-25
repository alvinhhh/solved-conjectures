# An optimal opening rule for Bob on every complete multipartite graph

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/BobExchange.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

**Yes.** Strategy $(B1')$ in [Obszarski, Turowski and Zięba, Open problem 1](https://arxiv.org/pdf/2304.12073v2#page=10) is optimal for Bob in the Alice-first colouring game.

While a part is still unopened, Bob uses a fresh colour if possible. He plays in Alice's part if it still has room. Next he prefers an open part with the smallest positive number of uncoloured vertices. When all open parts are full, he opens a largest part if its size is at least three. Otherwise he opens a smallest part.

The last exception matters. With sizes $1,2,2$ and Bob to move at an empty pool, opening the singleton forces one extra colour. Opening a pair allows Alice to avoid that extra colour.

[Version 3](https://arxiv.org/pdf/2304.12073v3#page=19) gives a polynomial algorithm and reduces Bob's opening choice to two parities. The [exchange proof](PROOF.md) compares those parities by moving part of Alice's play across the next opening. An even-size estimate deals with the case in which this transfer cannot be made directly.

## Verification

- [BobTransfer](../../lean/BobTransfer.lean) proves the choice of a transfer or the all-even alternative, with the cost identity in the latter case.
- [BobSchedule](../../lean/BobSchedule.lean) establishes legal ordering of the pool changes. `BobExchange.transfer_schedule` proves that the two resulting schedules preserve the number of replies under the balance hypotheses.
- [BobSmall](../../lean/BobSmall.lean) checks the terminal conditions and the minimax equations for the one- and two-vertex endgame for every pool size.

The graph reduction, interpretation of a schedule with unopened parts in reserve, comparison of optimal continuations and induction proving the full strategy are written arguments. The checker tests both players at 32,070 positions with total remaining size at most 24, starting from unrestricted minimax. It also checks individual exchanges and the even-part estimate.

From the repository root run `python3 -IB results/largest-opening/verify.py` and `(cd lean && lake env python3 -B check.py BobExchange)`.
