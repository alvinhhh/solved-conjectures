# The proposed bound for total cycle isolation fails

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/RingCycleAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

[AFTD OP-4375](https://rainwangphy.github.io/aftd-platform/problems/#OP-4375) asks for a cycle analogue of a total clique isolation bound. The cycle question comes from the list. [Zhang, Wang and Xu](https://arxiv.org/abs/2612.37290) treat cliques.

**No.** For $m=6$, join each of 15 points on a circle to its two nearest neighbors on each side. Its total $6$-cycle isolation number is $4$, exceeding the proposed $30/8$. Every admissible set of at most three vertices misses six consecutive points even after its closed neighborhood is deleted. Those six points contain a cycle as a subgraph. Chords are allowed.

[The general construction](PROOF.md#cycle-squares) works at every $m\ge6$, away from the exceptional orders. For $m\ge8$ the excess is unbounded.

## Verification

[Set up the pinned Lean project](../../lean/README.md), then run from the repository root

```sh
(cd lean && lake env python3 -B check.py RingCycleAnswer)
python3 -IB results/cycle-isolation/verify.py
```

`RingCycle.counterexample` gives connectivity, the two exclusions, the exact minimum and the strict inequality. `proposed_bound_false` refutes the universal bound. [The cycle predicate](../../lean/RingCycleAudit.lean) agrees with a copy of Mathlib's cycle graph on the surviving vertices. The additional families and the discussion of equality are written results. The optional program searches for surviving cycles directly for $5\le m\le12$.
