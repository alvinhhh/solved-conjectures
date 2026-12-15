# Cyclic words in fixed-priority chip-firing

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ChipCriterion.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

The verified result is the word classification. The counts and transient estimates are written supplements.

The discussion at the end of [Zheng Huang and Anyuan Tian, *Primitive periods in greedy chip-firing games*, §4, p. 10](https://arxiv.org/pdf/2610.08949#page=10) asks which words occur under a fixed priority and how long reaching a cycle or stable configuration takes. This concerns the integer chip game on a strongly connected directed multigraph with at least two vertices. Loops and parallel arcs are allowed. It uses the first legal vertex in the same order after each update.

**Word test.** Start with a cyclic word having the primitive content of Huang and Tian's Theorem 4.1. For each vertex track its net gain up to each cut and subtract its minimum over all cuts. Whenever that excess reaches the outdegree less loops, the next letter must have priority over the vertex if they differ. These comparisons are necessary and sufficient. They determine all realizing priority orders and starting configurations, including their count at each chip total.

**Time.** Fix the graph and priority. Delete the last vertex from both axes of the outdegree Laplacian, leaving $M$. The largest transient at total $N$ is $N\max_v (M^{-1}\mathbf1)_v+O(1)$. The proof gives a bound for each individual start and a separate count by translation orbits.

The primitive period is due to [Huang and Tian](https://arxiv.org/abs/2610.08949). Sink stabilization, the sandpile group and the order of the sink addition have a long history. In particular see [Farrell and Levine, CoEulerian graphs, §2](https://arxiv.org/pdf/1502.04690#page=5). The count after saturation uses this earlier group invariant. The new claims concern fixed-priority words, threshold counts and transient estimates. The [hunger game of Li and Propp](https://arxiv.org/abs/2102.00346) uses a different update rule.

Run `python3 -IB verify.py`. Direct simulation and independent word and lattice counts agree on 291 graphs with 19,356 starting states, 2,052 necklaces and 1,265 cycles. The finite program checks examples of the bounds. The asymptotic conclusion uses the proof.

## Scope and verification

[ChipWord](../../lean/ChipWord.lean) uses the actual arc counts, firing threshold, priority comparison and legal updates. `PriorityChip.all_starts` characterizes every start which realizes a specified least-period word. [ChipCriterion](../../lean/ChipCriterion.lean) eliminates the starting piles, constructs their coordinatewise minimum and proves `PriorityChip.cyclic_word` for existence up to rotation. The prefix test applies to any proposed content and includes the zero-total-change and first-return conditions. It therefore needs no formal assumption about the period vector. The graph of forced comparisons, the generating functions and the analysis of convergence in §§1–4 are written arguments.

Searches through 15 December 2026 by paper, authors, firing words, priority and sink addition, including preprint deposits and public solution collections, found no earlier matching classification. The search was bounded.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/priority-chip-firing/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py ChipCriterion
```

The two modules register 19 declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
