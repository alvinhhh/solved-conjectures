# Stable housing with diversity scores

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Exact checks](verify.py) · [Weight comparison](../../lean/HousingWeights.lean) · [Pruning](../../lean/HousingSlots.lean) · [Label matching](../../lean/HousingUnits.lean)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

A housing assignment is a matching between agents and approved units. The score of a house depends on the labels of its residents and the labels already present. An agent and an approved unit can block an assignment by matching with each other. In one stability convention the agent must strictly benefit, in the other the unit must strictly benefit. The other party must weakly benefit.

## Questions and answers

Paula Böhm, Robert Bredereck, Tom-Lukas Breitkopf, Till Fluschnik and Leon Kellerhals, [*Stable Housing Allocation with Diversity Indices*](https://arxiv.org/abs/2612.16908v1), [§6, pp. 10–11](https://arxiv.org/pdf/2612.16908v1#page=10), leave open the Simpson analogues of their parameter bounds for Richness. After Reduction Rule 3 they also identify the missing unit-stability case for few units. See [Figure 2](https://arxiv.org/pdf/2612.16908v1#page=3) and [§7](https://arxiv.org/pdf/2612.16908v1#page=11). Write $n$ for agents, $m$ for units and $L$ for input length.

| Question | Answer | Key idea |
| --- | --- | --- |
| [Polynomial kernel for Simpson with parameter $n+m$](PROOF.md#1-a-polynomial-kernel-for-simpson-with-parameter-n--m), as in Theorem 10? | Yes for both stability problems. | Represent each score by a block of one rational vector. Compress all score comparisons together, then reduce the resulting NP language back to the original problem. |
| [Fixed-parameter tractability for Simpson with parameter $n$](PROOF.md#2-few-agents), as in Theorem 12? | Yes, in $(n+1)^{O(n)}L^{O(1)}$ time for either convention. | Guess groups of residents, separate candidate houses and prune by the best score currently attainable in each group. |
| [Fixed-parameter tractability with parameter $m$](PROOF.md#3-few-units), extending Theorem 13? | Yes for both Simpson problems and for Richness unit stability, in $(m+1)^{O(m)}L^{O(1)}$ time. | At an occupied unit, at most $m$ distinct initial multiplicity levels need consideration. Identify labels using two levels of matching. |

The three arguments are independent. The single-parameter kernel consequences follow from the time bounds. We make no claim to preserve the particular kernel sizes in Theorems 12–13, or to solve the separate one-approved-unit question after Theorem 7(iv).

## Sources and prior work

The source proves both hardness results used to turn the first compression into a kernel. Its Lemma 11 removes irrelevant labels for Richness. Here an initially rare and a common label can give different Simpson comparisons, so we preserve the comparisons directly. We use the [Frank–Tardos theorem as stated by Etscheid, Kratsch, Mnich and Röglin, Theorem 1](https://arxiv.org/pdf/1507.03439#page=4). The two single-parameter algorithms use ordinary bipartite matching.

On 15 December 2026 the [arXiv record](https://arxiv.org/abs/2612.16908) listed v1, submitted 10 December. Searches covered the title and identifier, the authors, the stability terminology, citations, preprints, public discussion and repositories. The [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/26e8ea0280ab43a5507e500fb890d152258134fd), [Flare](https://github.com/FlareZ123/sniper/tree/953b5481022c7dfae42c68a216a0e22bad615907), [TrureTuring](https://github.com/the-omega-institute/trureturing/tree/2d94fb70c0e1ab5367888eae0915eb9f305f6265), [AFTD](https://github.com/rainwangphy/aftd-platform/tree/c98cdd45ea4fad6d9ad0cac28188c81e762c9b87) and [SCOPE](https://github.com/SCOPE-Science/SCOPE2026/tree/213b68b61c092f4355816dd0f2f5120641e70332) were among the collections checked. We found no earlier matching resolution. The paper is recent, citation indexing may lag, and some forum pages were inaccessible. These searches cannot establish priority.

## Verification

**The formal coverage is partial for each question.** The complete arguments are in [PROOF.md](PROOF.md).

* [HousingWeights.lean](../../lean/HousingWeights.lean) proves the square expansion and `Housing.compression_correct`. Bounded feature vectors and sign preservation imply the same forbidden pairs for either convention. Constructing the feature table, the external weight-reduction theorem, the NP reduction and the bit-size analysis are written.
* [HousingSlots.lean](../../lean/HousingSlots.lean) proves monotonicity of the blocking comparison and the finite elimination argument. In particular `Housing.pruning_correct` assumes an increasing local test. The application to houses, vacancy lists, bit separation, matching tests and time bounds are written.
* [HousingUnits.lean](../../lean/HousingUnits.lean) proves `Housing.rank_bound` from the unmatched-neighbor replacement inequality on squared numerators. Theorem `Housing.label_factorization` proves equivalence of local and joint feasibility for a fixed disjoint class assignment with label-local option tests. The derivation of those tests, the outer matching, branch coverage and complexity are written.

All three modules and 12 registered declarations passed clean Lean 4.35.0 compilation, a fresh import and kernel replay. Their reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py HousingWeights HousingUnits)
python3 -B results/housing-stability/verify.py
```

The optional Python 3.10+ checker compares both algorithms with direct matching enumeration on 640 small panel instances and 180 seeded instances, testing both indices and both rules. All 3,280 decisions agree, including 308 negative cases. The checker uses exact arithmetic and does not run Frank–Tardos reduction. The general proof is independent of the tests.
