# Asymptotically optimal unidirectional order graphs

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Construction and proof](PROOF.md) · [Problem 3](https://arxiv.org/pdf/2610.39311v2#page=14) · [Lean theorem](../../lean/SharedAnswer.lean) · [Verifier](verify.py)

Ruben Becker, Adrián Gómez-Brandón, Gonzalo Navarro and Nicola Prezza, *Tight Asymptotic Bounds on the Size of Order Graphs* (2026), ask in Open problem 3 whether the lower bound of Theorem 7 is exact, or at least asymptotically exact.

**The asymptotic answer is yes.** The minimum edge count for complete unidirectional order graphs is
$$
 (1+O(d^{-1/2}))\,d\binom{d-1}{\lfloor(d-1)/2\rfloor}.
$$
The construction uses no repeated labels within a witness. The exact minimum in every dimension, the two-ended optimum and the arborescence condition of Open problem 1 are separate questions.

The authors already use symmetric chains, prefix histories and final outgoing moves, and propose sharing histories. We apply their construction to a smaller set of labels and reserve $\lfloor\log_2 d\rfloor$ labels. Every subset of the reserved labels reuses one core history, even though the resulting chains in the larger cube need not be symmetric. This removes the factor of two in the leading term. A bounded search found no earlier matching upper bound. Priority is unconfirmed.

## Verification

[OrderCover.order_graphs](../../lean/SharedAnswer.lean) proves that for each $d\ge5$ the minimum is attained and lies between $L_d$ and $(1+30/\sqrt d)L_d$. It also proves the ratio limit and a sharper additive upper bound. Here $L_d$ is the lower bound in the display above.

Each [edge](../../lean/SharedModel.lean) is a source permutation and a label. The destination is determined by the move. Every permutation can be included as a vertex at no extra edge cost. The [lower bound](../../lean/SharedLower.lean) recovers a middle-sized demand from its last edge. For the upper bound Lean [splits the chains](../../lean/SharedSplit.lean), [counts them](../../lean/SharedCount.lean) and [constructs the legal paths](../../lean/SharedWitness.lean) after deleting loops. The argument works whether a path may revisit a vertex or must have all vertices distinct.

The checker builds the graphs for dimensions 5 through 13 and tests each prescribed simple path. It independently reconstructs distinct-label histories from the edge sets and rejects the result of deleting all edges with one chosen label.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/order-graphs/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py SharedAnswer
```
