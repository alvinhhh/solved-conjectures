# When slow coloring costs exactly the chromatic sum

**✅ Fully Lean verified · Unrefereed · 24 December 2026 UTC**

**Question.** Does optimal slow coloring cost exactly the minimum sum of a proper coloring on Ferrers rook graphs? What about rectangles and products of a graph with a large clique? See Thomas Mahoney and Joe Rose IV, [*Slow Coloring of Ferrers Rook Graphs*, Conjectures 3.10–3.12](https://arxiv.org/pdf/2612.32287v1#page=16).

**Yes to all three.** In fact a finite simple graph has equality on every induced subgraph exactly when it is claw-free. This gives equality for any finite rook board, with arbitrary missing squares. For every $m$-vertex graph $H$ and $n\ge m$, the sum-color cost and chromatic sum of $H\square K_n$ both equal $m\binom{n+1}{2}$.

The [proof](PROOF.md) shows how to reserve color zero for marked vertices. In two consecutive color classes of a claw-free graph, every component is a path or an even cycle. Swapping colors in selected components moves vertices out of the lower class at a cost of at most one per component.

## Scope and prior work

[Mahoney, Puleo and West](https://dwest.web.illinois.edu/pubs/slowcol.pdf#page=8) prove the general lower bound and equality for graphs of independence number at most two. Mahoney and Rose IV prove equality for Ferrers diagrams with at most three rows and explain the reduction from rectangles to the other Cartesian products. The static rectangle sum is known. The [AFTD catalogue](https://github.com/rainwangphy/aftd/tree/f8c30ef91db958ab804adc55e6641f7fd29c5215/lean/AFTD/Kb/GameTheoryEconomics) includes prior work on the static sums and the rook board.

The argument gives a game strategy in all dimensions. A graph with a claw can still have equality on its full vertex set. The hereditary condition matters. Searches of the literature, source revisions, discussion and repositories through 24 December 2026 found no earlier general game proof. Priority remains unconfirmed.

## Verification

[SlowDefs](../../lean/SlowDefs.lean) defines a budget by requiring a response to every nonempty marked subset. [SlowClaw](../../lean/SlowClaw.lean) proves attainment and the four-vertex obstruction. [SlowFlip](../../lean/SlowFlip.lean) and [SlowExchange](../../lean/SlowExchange.lean) prove the recoloring bound. [SlowValue](../../lean/SlowValue.lean) converts it into an exact optimal budget.

[SlowAnswer](../../lean/SlowAnswer.lean) proves the one-round recurrence, `Slow.hereditary`, equality for every subset of a finite board, and `Slow.conjecture_3_10`, `Slow.conjecture_3_11` and `Slow.conjecture_3_12`. The products use row and column labels `Fin m` and `Fin n`. The game uses nonempty replies. Relabeling vertices and omitting passes are the elementary conventions explained in the proof.

From the repository root, run

```sh
cd lean
lake exe cache get
lake env python3 -B check.py SlowAnswer
```

The optional [finite checker](verify.py) computes both values on every induced subset. It tests all 1,100 labeled graphs through five vertices, all 512 subsets of a three-by-three board and 27 products. Run `python3 -IB results/slow-coloring/verify.py` from the repository root.
