# An optimal opening rule for Bob on every complete multipartite graph

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/BobAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

**Yes.** Strategy $(B1')$ in [Obszarski, Turowski and Zięba, Open problem 1](https://arxiv.org/pdf/2304.12073v2#page=10) is optimal for Bob in the Alice-first colouring game.

While a part is still unopened, Bob uses a fresh colour if possible. He plays in Alice's part if it still has room. Next he prefers an open part with the smallest positive number of uncoloured vertices. When all open parts are full, he opens a largest part if its size is at least three. Otherwise he opens a smallest part.

Try the rule on $K_{2,2,1,1}$ with four colours. Alice opens a singleton. If Bob opens the other singleton, Alice must start a pair. Bob finishes that pair with the fourth colour, leaving the last pair blocked. If Bob opens a pair instead, Alice can finish it with the same colour. Then the two untouched parts can each have a colour and Alice wins.

[Version 3, Theorem 23](https://arxiv.org/pdf/2304.12073v3#page=19) gives a polynomial algorithm and reduces Bob's choice to two parities. The [exchange proof](PROOF.md) compares them by moving part of Alice's play across the next opening. An even-size estimate handles the case in which this transfer fails.

## Verification

[`BobGame.b1_optimal`](../../lean/BobAnswer.lean) proves that Bob can win under unrestricted play if and only if he wins under every allowed resolution of the ties in $(B1')$. A surjection from the vertices to the parts specifies the graph. The [game tree](../../lean/BobBoard.lean) checks every legal choice of vertex and colour for Alice. It also requires a prescribed reply to exist on every live Bob turn.

The same Lean file gives the exact palette threshold at the start (`initial_value`) and at every proper partial colouring (`threshold`). The proof connects the [comparison of openings](../../lean/BobCompare.lean) to ordinary play by [counting the unused colours and the blanks in open parts](../../lean/BobProject.lean). It covers the game after the last part opens.

Two small checks illustrate different steps. [verify.py](verify.py) compares the rule with unrestricted minimax on 32,070 numerical positions. [palette.py](palette.py) plays the colouring game directly on 72 graph and palette pairs, including the example above.

Run from the repository root.

```sh
python3 -IB results/largest-opening/verify.py
python3 -IB results/largest-opening/palette.py
(cd lean && lake env python3 -B check.py BobAnswer)
```
