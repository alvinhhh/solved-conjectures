# Keeping the intersections of two freely chosen partitions

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

**Keeping every intersection of a freely chosen pair intact cannot guarantee $38/39$.** For three agents with additive utilities over goods, no factor above $30/31$ is always attainable if the intersections of two maximin-share partitions have to stay intact. This holds even if the allocator chooses the two agents and their partitions after seeing every valuation.

[Li, Zhang and He, §8.3, p. 10](https://arxiv.org/pdf/2612.32199v1#page=10) leave the attainability of their $38/39$ upper bound undecided. The [proof](PROOF.md) gives twelve goods for which all three choices of pair fail. Each agent can split the goods into three bundles of equal value, and small changes to the values force those partitions.

The result concerns **a freely chosen pair**. [Feige and Norkin, §2.3](https://arxiv.org/pdf/2205.05363#page=6) analyze the nine cells of a specified pair. Our construction adapts the uniqueness argument of [Li, Zhang and He, Appendix G.3](https://arxiv.org/pdf/2612.32199v1#page=21). The result leaves the optimal constant undetermined. It imposes no new bound on unrestricted allocations or on the separate task of giving someone a whole maximin-share bundle.

## Formal result

[`PairShares.pairwise_upper`](../../lean/ShareAnswer.lean) quantifies over real factors above $30/31$, both distinct agents, both maximizing partitions and every respecting allocation. [`PairShares.witness`](../../lean/ShareAnswer.lean) gives the explicit $38/39$ counterexample. The proof uses positive integer valuations.

* [ShareModel](../../lean/ShareModel.lean) gives the twelve goods, additive utilities, exact maximin condition and meaning of preserving intersections. The indices in Lean start at zero.
* [ShareCells](../../lean/ShareCells.lean) proves the three obstructions by a finite search with verified pruning.
* [ShareMarks](../../lean/ShareMarks.lean) and [ShareScale](../../lean/ShareScale.lean) show that changing the choice of maximizing partitions cannot avoid any of the constraints.

A bounded search found no earlier resolution of the free-pair question. Recent work on unrestricted three-agent guarantees is separate. Priority is unconfirmed.

## Reproduction

From the repository root run

```sh
cd lean
lake exe cache get
lake env python3 -B check.py ShareAnswer
```

For an independent finite check, run `python3 -IB results/pairwise-intersections/verify.py` from the repository root. [The checker](verify.py) enumerates both individual goods and cells, checks the marked instance and reproduces the ten-good example from the paper.
