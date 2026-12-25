# Strict switching in bottom-up tree automata

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

**Two components sharing just one state can recognize a nonregular tree language for every exact block length $k\ge1$.** This refutes Krithivasan and Ramanujan’s [Conjecture 1, FCS 2011, PDF p. 6](https://worldcomp-proceedings.com/proc/p2011/FCS2998.pdf#page=6). The same machine works for all $k$ and uses no state changes.

On a fork the two branches require different components. Alternation bounds how much work one branch can receive for a fixed length of the other. An ordinary finite-state tree automaton would allow arbitrarily long substitutions on the left at a fixed right branch. See the [proof and related strict-switch consequences](PROOF.md).

## Scope

[Ramanujan, Problem 6.4](https://arxiv.org/pdf/2612.32231v1#page=24) also asks about requiring a different component at each switch in a node-consuming model. With positive blocks, exact one and at most $k$ strictly contain the recognizable languages. At least one still gives exactly those languages. We treat these consequences together with the earlier question. The original Conjecture 2 and the general comparison of block lengths are outside this result.

The source used for the original problem is the six-page conference text also linked by the [2026 paper](https://arxiv.org/pdf/2612.32231v1#page=3) under its 2013 reference. A bounded search found no earlier resolution of the strict two-component conjecture. Priority is unconfirmed.

## Formal results

* [BoardModel](../../lean/BoardModel.lean) defines whole-tree rewriting, legal block sequences, the ordinary machine model and the counterexample.
* [BoardCount](../../lean/BoardCount.lean) gives the count bound on **all** accepting computations on the test forks. [BoardWitness](../../lean/BoardWitness.lean) constructs accepting computations including the last step at the binary root.
* [BoardAnswer](../../lean/BoardAnswer.lean) proves `Blackboard.not_recognizable` for both modes and `Blackboard.conjecture_one` for every positive $k$. It takes one representative per left profile and chooses a sufficiently long branch beyond the finite bound on these representatives.
* `Blackboard.strict_inclusion` uses [BoardRec](../../lean/BoardRec.lean) to include all recognizable languages on the displayed alphabet when one-step blocks are allowed. The at-least-one observation and the separate modification of Theorem 5.3 in §4 are written only.

## Reproduction

From the repository root run

```sh
python3 -IB results/strict-tree-blocks/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py BoardAnswer
```

The [optional checker](verify.py) compares step-by-step schedules with run counts on 10,976 forks and checks 112 substitutions. The proof is independent of these computations.
