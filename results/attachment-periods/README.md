# Attaching a path can double the least period

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/Periods.lean) · [Independent check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Question.** Fix a nonempty finite set $L$ of positive deletion sizes, a finite connected graph $G$, and a vertex $u$ of $G$. For each $k\ge0$ attach a path of $k$ new vertices at $u$. Must the resulting sequence of Grundy values have the same least eventual period as play on paths?

**No.** With $L=\{1,4,5\}$, take $G=P_9$ and $u$ its middle vertex. Paths have least period 8. The attachment sequence has least period 16. At each index $16t+1$ the value is 0, while eight places later it is 3.

**Key idea.** The attached graphs are three-armed trees. A move either shortens one arm or removes the center and leaves a single path. The two fixed arms never grow. Once the third arm has at least five vertices, legality of every move type is unchanged by adding 16 vertices. This makes a finite table of proposed repeating words a certificate for every index.

## When every move size through $N$ is available

For $L=\{1,\ldots,N\}$ the answer is always yes. For every connected rooted base of order $n$, the least eventual period is $N+1$. It works from index zero if $n\le 2$, and at the latest from $N+(n-2)N(N+1)$ otherwise. This bound suffices to compute the exact preperiod of a given instance. Its optimality as a uniform bound remains open here.

[Interval theorem and proof](INTERVAL.md) · [Lean statement](../../lean/IntervalPeriods.lean) · [Graph checks](verify-interval.py)

## Sources and novelty

Antoine Dailly, Julien Moncel and Aline Parreau, [*Connected Subtraction Games on Subdivided Stars*](https://math.colgate.edu/~integers/tg3/tg3.pdf#page=32), INTEGERS 19 (2019), G3, §5, p. 32. See also the [preprint, §5, p. 20](https://arxiv.org/pdf/1807.10468#page=20). Their Theorem 1 proves ultimate periodicity. The question here concerns the length of the period.

Dailly’s 2018 thesis gives [Question 5.5](https://daillya.github.io/Manuscrit.pdf#page=114) and explicitly says **minimum** period in [§5.7, item 1](https://daillya.github.io/Manuscrit.pdf#page=150). See also [English summary, Question 5.2](https://daillya.github.io/Summary.pdf#page=49). The example admits a common period of 16, as one would expect from ultimate periodicity.

**Novelty review, 11 December 2026.** Searches before the proof and again before publication covered the preprint and journal versions, the thesis, author publication lists and talks, indexed citations, arXiv, HAL, GitHub, MathOverflow, Math Stack Exchange and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Search terms included “connected subtraction games”, “subdivided stars”, “path attachment”, “Grundy”, “période minimale”, the authors’ names and the move sizes. The original paper proves period identities in special cases. [Burke, Dailly and Oijid](https://arxiv.org/abs/2404.10390) consider related deletion and complexity questions. A [formalization project](https://github.com/facebookresearch/atlas-lean/pull/32882) targets the original ultimate periodicity theorem. We found no prior answer to the least-period question. Unindexed and recent work may be missing.

## Verification

[`Periods.negative_answer`](../../lean/Periods.lean) negates even the claim that the least path period always works eventually after attachment. `Move` tests both sides of the deletion for connectivity, with the empty survivor allowed. `grundy_mex` establishes the recurrence over all legal survivors. `star_move` proves the move classification in both directions. `base_path` and `attached_spec` identify the graphs. `path_least`, `attached_least` and `mismatch` establish the two minima and infinitely many disagreements. The finite checks run by reduction inside Lean.

The [rebuild instructions](../../lean/README.md) specify Lean 4.35.0, pinned dependencies and kernel replay. The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. After fetching the cache, run from the repository root

```sh
(cd lean && lake env python3 -B check.py Periods)
python3 -B results/attachment-periods/verify.py
```

The second command uses only Python’s standard library. It checks the printed and formal tables against edge cuts on explicit trees. The Lean proof is independent of this script.

AI systems derived the counterexample, formalized it and performed independent checks.
