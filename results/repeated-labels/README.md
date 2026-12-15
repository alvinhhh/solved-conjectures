# Repeated labels in order graphs

**✅ Fully Lean verified · Open problem 5 · Unrefereed · 15 December 2026 UTC**

[Proof](PROOF.md) · [Question, p. 14](https://arxiv.org/pdf/2610.39311v2#page=14) · [Lean theorem](../../lean/OrderSaving.lean) · [Finite checks](check_chains.py)

Ruben Becker, Adrián Gómez-Brandón, Gonzalo Navarro and Nicola Prezza ask in *Tight Asymptotic Bounds on the Size of Order Graphs* whether Theorem 6 survives repeated labels and whether repetitions can save edges.

**The bound fails, and repetitions can save edges.** At dimension 14 a single graph with at most 13,116 edges serves every set and every designated letter. Distinct-label witnesses require at least 13,728 edges. Each of our paths starts with the designated letter, may repeat it once, and visits every vertex on the path only once.

The construction assigns each subset of half the alphabet to a chain. After moving a prefix in reverse, all its paths reach the same permutation. They can share every subsequent move. The paper gives both the last-edge observation and the symmetric-chain method. A bounded search found no earlier resolution. Priority remains unconfirmed.

We also prove in writing that the minimum is asymptotic to $\binom d{\lfloor d/2\rfloor}$ when the marked letter may come first or last. Requiring it first and allowing only one extra occurrence of that same letter doubles the leading constant. The [last-only question](../order-graphs/PROOF.md) has different rules. We do not determine the smallest dimension with a saving.

## Verification

[OrderLast](../../lean/OrderLast.lean) proves the lower bounds. For ordinary covers the comparison allows extra starting lists, so the lower bound applies in particular to every legal graph. [OrderChains](../../lean/OrderChains.lean), [OrderPath](../../lean/OrderPath.lean) and [OrderBudget](../../lean/OrderBudget.lean) construct the chains, prove vertex simplicity including the start, and count the edges. [OrderSaving](../../lean/OrderSaving.lean) proves `OrderCover.saving_fourteen`, including the strict comparison with every ordinary cover. The total count already contradicts the paper's lower bound on a subset of the edges. The asymptotic estimates in §§4–5 are outside Lean.

[check_chains.py](check_chains.py) enumerates all 114,688 requests at dimension 14. Its particular ordering uses 11,736 edges. It also tests how the paths in §5 share edges on small grouped examples. The [earlier proof](EARLIER.md), [walk theorem](../../lean/RepeatAnswer.lean) and [earlier checker](verify.py) give a separate construction.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/repeated-labels/check_chains.py
python3 -IB results/repeated-labels/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py OrderSaving
```
