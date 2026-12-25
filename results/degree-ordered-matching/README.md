# Online fractional matching in degree order

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

[Joon Kim, §7, first question](https://arxiv.org/pdf/2612.19472v1#page=18) asks whether decreasing degree order improves the best online ratio for two-sided fractional matching.

**No.** Any ratio available with nonincreasing final degrees and arbitrary ties is available in arbitrary order. This holds even when the ordered algorithm knows the full labeled degree list, the bipartition and the arrival order in advance, and the degree list has just two values.

The [proof](PROOF.md) places many copies of the input between two small sets of extra vertices. The last vertices compensate for missing edges without revealing any future neighbor during the simulation. The optimum therefore stays at the [known unrestricted value](https://arxiv.org/pdf/2602.18049v1#page=2) of approximately $0.5261048$. The question in the same paragraph about dynamic sparse supports is separate.

## Formal result

[`Arrivals.degree_order` and `Arrivals.two_levels_suffice`](../../lean/ArrivalAnswer.lean) prove the transfer for every competitive ratio. The formal proof includes the construction and the removal of the loss and horizon dependence.

* [Model](../../lean/ArrivalModel.lean) represents a rule by its weights on every completed input, with the same decisions on identical histories. Ordered instances are bipartite matrices on equal-sized sides. The restricted test already suffices for the upper bound.
* [Layers](../../lean/ArrivalLayers.lean), [degrees](../../lean/ArrivalDegrees.lean) and [visibility](../../lean/ArrivalCausal.lean) check all degrees, both sides, and the order in which edges are revealed.
* [Copy](../../lean/ArrivalCopy.lean), [compression](../../lean/ArrivalCompress.lean) and [averaging](../../lean/ArrivalAverage.lean) lift integral comparators, project the fractional output and bound the loss from the extra vertices.
* [Reduction](../../lean/ArrivalReduction.lean) makes the loss arbitrarily small. [The common limit](../../lean/ArrivalLimit.lean) gives a single online rule with zero loss. The limit is noncomputable.

On the output side Lean allows any symmetric relation, including all simple bipartite graphs. The inequality holds against every binary matrix supported there with row and column sums at most one. In particular it holds against the symmetric matrix of any matching. This convention doubles both the returned mass and the comparator mass on simple undirected graphs.

The known numerical benchmark, the expected-value observation and the finite alternative using Tang's adversary are separate from the formal transfer. No earlier resolution was found in a limited search. [Aamand, Chen and Indyk](https://arxiv.org/pdf/2110.11439v3#page=19) used related degree padding for one-sided matching.

## Reproduction

From the repository root run

```sh
cd lean
lake exe cache get
lake env python3 -B check.py ArrivalAnswer
```

For supplemental finite tests run `python3 -IB results/degree-ordered-matching/verify.py` from the repository root. [The checker](verify.py) constructs the bipartite graphs explicitly and uses exact arithmetic to test degrees, prefix agreement, capacities, the transfer of matchings and the loss estimate.
