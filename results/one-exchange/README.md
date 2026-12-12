# One center exchange per update in proportionally fair clustering

[Catalogue](../../README.md) · [Proofs](PROOF.md) · [Insertion policy](../../lean/GrowingAnswer.lean) · [Replacement obstruction](../../lean/NestedAnswer.lean)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

Micha, Panda and Varsamis ask in [§7, p. 25](https://arxiv.org/pdf/2612.10239v1#page=25) of [*Dynamic Consistent Proportionally Fair Clustering*](https://arxiv.org/abs/2612.10239v1) whether one exchange per update suffices for comparable guarantees. For a constant approximation at the exact quota $\lceil n/k\rceil$, the answer depends on the update.

| Update | Answer with one exchange |
| --- | --- |
| [Single insertion](SPARSE.md) | **Yes.** A deterministic online policy achieves factor 126 whenever a finite factor is possible for all streams. |
| [Atomic replacement](NESTED.md) | **No.** No constant suffices, even with distinct voters, all locations feasible and a fixed quota of two. |

One exchange allows at most one new site in the size-$k$ committee. A replacement uses that budget for the **entire** departure and arrival. The lower bound leaves open the case with one exchange allowed separately for each of those two operations. The [fully dynamic result](../exact-dynamic-clustering/) allows more exchanges. The [three reactive rules](../dynamic-fair-clustering/) form a restricted class of policies.

## Single insertions

The paper's [Theorem 5.1](https://arxiv.org/html/2612.10239v1#S5) achieves factor 18 with two exchanges. We allow a larger constant to reduce recourse to one. We do not settle whether factor 18 itself is possible with one exchange.

Fix a nonempty set of feasible sites. A finite factor for every stream is possible precisely when the set contains at least $k$ sites and every voter location at distance zero from it has a feasible site at distance zero. There is no attainment condition at positive distances. For example, a voter at zero with feasible sites $(0,1)$ cannot receive any finite factor since alternatives approach zero while every finite panel stays a positive distance away.

### Why one exchange works

Track disjoint groups at each power-of-two threshold. Groups near the actual quota need separate protection only when their enlarged ball contains too few voters to benefit from the next threshold. For such a group, preserve an overlapping group with a nearby open site. On an arrival add just the site chosen for the new voter. If no site could be removed, the groups relying on individual sites would collectively need more voters than there are. [The sparse-group proof](SPARSE.md) also gives a polynomial implementation for finite explicit metrics.

[The earlier matching construction](INSERTIONS.md) gives factor 51,603 under the stronger assumption of attained enclosing minima.

The [fixed-threshold construction in §5](https://arxiv.org/html/2612.10239v1#S5) is a direct precedent for the auxiliary records. [Forster and Skarlatos](https://arxiv.org/abs/2412.03238) achieve one exchange for dynamic $k$-center, which bounds a global covering radius. The proportional guarantee here compares each eligible group with each feasible alternative, including alternatives in arbitrarily small neighborhoods. The [public TeX of v1](https://arxiv.org/src/2612.10239v1) contains omitted lower-bound arguments for specific deletion rules. They do not preclude a different algorithm.

## Atomic replacements

The paper’s [Theorem 3.1](https://arxiv.org/pdf/2612.10239v1#page=7) already rules out particular removal algorithms. Its [Theorem 4.3](https://arxiv.org/pdf/2612.10239v1#page=11) gives a constant guarantee with two exchanges. The lower bound here applies to arbitrary policies, including those that move proactively. The positive [recourse-one result of Forster and Skarlatos](https://arxiv.org/abs/2412.03238v3) concerns the maximum service distance. Proportional fairness also tests each pair against its own local alternative.

### Why one exchange fails

In remote regions, place two voters who initially need only one center between them. A new arrival beside an uncovered voter forces the policy to use its one new center there. Each such arrival replaces a voter removed from a finite target space. The adversary can therefore thin out the target population while making it impossible to add a center there.

The [metric construction](NESTED.md) puts smaller copies inside every half of the target space. Each center has at most one nearest vertex in the current copy at short range. Passing to an unmarked child increases the minimum distance to all surviving centers. Eventually two adjacent voters are arbitrarily far from service.

The adversary observes the output centers. [Section 7](REPLACEMENTS.md#7-fixed-sequences-for-randomized-policies) also gives, for any given randomized policy, a fixed sequence causing failure somewhere along the trajectory with probability arbitrarily close to one.

## Prior work search

The 12 December 2026 search covered the [version history](https://arxiv.org/abs/2612.10239), [public source](https://arxiv.org/src/2612.10239v1), authors' pages, [EC program](https://ec26.sigecom.org/program/main-technical-program/), citation indexes, preprints, forums and GitHub. We checked the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md) and indexed material from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). No earlier matching result surfaced. Index coverage is particularly limited for a preprint submitted five days earlier.

## Verification

### Insertions

The main insertion result is fully formal. In [GrowingAnswer](../../lean/GrowingAnswer.lean), `MovingCenters.Incremental.policy` fixes one policy for every initial finite population and every stream of individual insertions, including repeated populations. The policy uses the previous population, its panel and the new population. It always chooses exactly $k$ feasible sites, adds at most one and satisfies the factor-126 test at the current quota. `insertion_criterion` proves both directions for the existence of a finite factor, and `finite_policy` specializes the guarantee to finite feasible sets.

[GrowingMove](../../lean/GrowingMove.lean) supplies the witnesses before deletion. [GrowingCount](../../lean/GrowingCount.lean) proves deletability from the actual supports, including the charge bound for every voter. [GrowingPanel](../../lean/GrowingPanel.lean) proves the transition and initialization. The polynomial implementation is a written supplement.

The [finite checker](sparse.py) tests 1,006 insertions over 56 streams, including 125 quota doublings, approximate-radius choices, coincident voters and simultaneous replacements of several auxiliary records.

For the earlier matching construction, [`InsertionBound.lean`](../../lean/InsertionBound.lean) verifies the following steps.

* `dyadic_agent_load_le_one` proves the charge bound for an agent represented at distinct dyadic levels. `insertion_path_budget` proves the path count from a bipartite vertex cover of the requisite size and the per-vertex and per-agent charge bounds. In the notation of Lemma 6 the two parts of the cover are $V\setminus L$ and $R$.
* The metric lemmas check propagation along a path, removing a middle vertex, shifting an endpoint at a quota change, growth of the terminal scale, and the distances and scale gaps for fresh vertices under the indicated hypotheses.
* `replacementPath_bound` controls arbitrarily long chains of shrinking records. `demandGeometry_cover` proves the factor 51600 for the three kinds of demand evidence. `insertionPF_of_geometry` derives the coalition guarantee given that evidence, an agent shared with the representative, and the radius comparison.

In the matching construction, the maintenance of the records, the existence and augmentation of the matching, the assignment of charges to the actual supports, and the induction that supplies these hypotheses while using one exchange are written proofs. The complexity analysis is also written.

### Replacements

[`replacement_failure`](../../lean/NestedAnswer.lean) proves the negative answer for every real factor and all sufficiently large panel sizes. The finite integer metric is fixed before the policy is chosen. The policy may use the full ordered history. Fairness applies from the initial output onward. [NestedSpace](../../lean/NestedSpace.lean) constructs the target at every depth. [NestedPlay](../../lean/NestedPlay.lean) realizes the successive restrictions and connects them to [the terminal pair lemma](../../lean/ReplacementBound.lean).

The [quantitative bound](REPLACEMENTS.md) of $\Omega(\log^* k)$, finite horizon, variant testing only after the first update and randomized extension are written supplements. The [metric checker](gluing.py) compares the distance updates with shortest paths and tests the need for separation.

The combined 30 modules and 228 declarations are checked with the [pinned Lean setup](../../lean/README.md). From the repository root run

```sh
(cd lean && lake env python3 -B check.py GrowingAnswer NestedAnswer)
python3 -IB results/one-exchange/gluing.py
python3 -IB results/one-exchange/sparse.py
python3 -B results/one-exchange/verify.py
python3 -B results/one-exchange/verify.py --trace split
python3 -B results/one-exchange/replacement.py
```

The earlier matching checker simulates 41 finite streams with 667 insertions, 97 epoch changes and 14 negative controls. The `split` trace shows a two-vertex path becoming a three-vertex path at a doubling without exchanging a site. The checker exercises deterministic choices and is independent of the general proof.

The replacement checker enumerates the remote counting game for even target sizes 2 through 12. It represents each side by its activation flag and center count, identifies interchangeable regions, and allows all responses consistent with remote coverage, even ones that violate fairness in the target. It examines 7,768 response branches. The hypergraph argument is independent of this test.
