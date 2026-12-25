# Four tokens on the complete bipartite graph with parts of size two and nine

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/NineTokenAnswer.lean) · [Witness](data/witness45.json) · [Checks](verify.py)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 25 December 2026 UTC**

**The domination number is 45.** [AFTD OP-2774](https://rainwangphy.github.io/aftd-platform/problems/#OP-2774) asks whether two can be subtracted from a general upper bound for every $m\ge7$. At $m=9$ that would give at most 44. The counterexample concerns the catalogue question. [Suvagiya](https://arxiv.org/pdf/2612.00048v1) proves the original bound, and [Benítez-Bobadilla and coauthors](https://arxiv.org/pdf/2611.15124v1#page=19) give 46 as an upper bound at nine.

Partition the 330 configurations by the number of tokens on the two-point side. Removing duplicate triples reduces the lower bound to two searches. One builds triple families by adding a point at a time, and the other classifies small graphs of selected pairs. The [proof](PROOF.md) explains why the pruning and deletion tests cover every possible dominating set of size at most 44.

## Verification

`NineToken.size_45_attained` proves the upper bound from a concrete witness. `NineToken.minimum_of_searches` proves minimality conditional on `InnerExclusion` and `OuterClassification`. Lean checks the graph model, the domination conditions, duplicate removal, deletion estimates, the residual cover reduction and the contradictions for the remaining outer cases. The [inner search](code/inner.c) and [outer search](code/outer.c) run outside Lean.

From the repository root run `python3 -IB results/four-token-domination/verify.py --full` and `(cd lean && lake env python3 -B check.py NineTokenAnswer)`. Use Python 3.8 or later and a GCC-compatible C compiler supporting unsigned 128-bit integers. Set `CC` to select the compiler. Omitting `--full` runs only the shorter checks.
