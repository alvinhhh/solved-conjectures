# One center exchange per update in proportionally fair clustering

[Catalogue](../../README.md) · [Proofs](PROOF.md) · [Insertion estimates](../../lean/InsertionBound.lean) · [Replacement estimates](../../lean/ReplacementBound.lean)

**🟡 Partial Lean · Unrefereed · 12 December 2026 UTC**

Micha, Panda and Varsamis ask in [§7, p. 25](https://arxiv.org/pdf/2612.10239v1#page=25) of [*Dynamic Consistent Proportionally Fair Clustering*](https://arxiv.org/abs/2612.10239v1) whether one exchange per update suffices for comparable guarantees. For a constant approximation at the exact quota $\lceil n/k\rceil$, the answer depends on the update.

| Update | Answer with one exchange |
| --- | --- |
| [Single insertion](INSERTIONS.md) | **Yes.** With a fixed feasible set and attained enclosing minima, a deterministic online algorithm achieves factor 51,603 against adaptive arrivals. |
| [Atomic replacement](REPLACEMENTS.md) | **No.** Every online policy has worst-case factor $\Omega(\log^* k)$ even for distinct voters, all locations feasible and a fixed quota of two. |

One exchange allows at most one new site in the size-$k$ committee. A replacement uses that budget for the **entire** departure and arrival. The lower bound leaves open the case with one exchange allowed separately for each of those two operations. The [fully dynamic result](../exact-dynamic-clustering/) allows more exchanges. The [three reactive rules](../dynamic-fair-clustering/) form a restricted class of policies.

## Single insertions

The paper's [Theorem 5.1](https://arxiv.org/html/2612.10239v1#S5) achieves factor 18 with two exchanges. We allow a larger constant to reduce recourse to one. We do not settle whether factor 18 itself is possible with one exchange.

The feasible set is fixed, has at least $k$ distinct sites, and admits the minimum enclosing balls used in §2. The algorithm chooses its initial committee. For explicit finite metrics it takes polynomial time and space. The minimum assumption matters. A singleton agent at zero with feasible sites $(0,1)$ cannot receive any finite factor, since alternatives approach zero while every finite committee stays a positive distance away.

### Why one exchange works

Track auxiliary balls at powers of two and combine them with the demands at the true quota. A directed path through three layers can share one physical site. When the quota rises, each old path needs at most its old site. All surviving new vertices created by an arrival fit on a single additional path. A bipartite matching reduces the total to at most $k$ paths while retaining a subset of their starting vertices. Counting the agents in independent vertices pays for those paths, even when an agent belongs to several different thresholds.

The [fixed-threshold construction in §5](https://arxiv.org/html/2612.10239v1#S5) is a direct precedent for the auxiliary records. [Forster and Skarlatos](https://arxiv.org/abs/2412.03238) achieve one exchange for dynamic $k$-center, which bounds a global covering radius. The proportional guarantee here compares each eligible group with each feasible alternative, including alternatives in arbitrarily small neighborhoods. The [public TeX of v1](https://arxiv.org/src/2612.10239v1) contains omitted lower-bound arguments for specific deletion rules. They do not preclude a different algorithm.

## Atomic replacements

The paper’s [Theorem 3.1](https://arxiv.org/pdf/2612.10239v1#page=7) already rules out particular removal algorithms. Its [Theorem 4.3](https://arxiv.org/pdf/2612.10239v1#page=11) gives a constant guarantee with two exchanges. The lower bound here applies to arbitrary policies, including those that move proactively. The positive [recourse-one result of Forster and Skarlatos](https://arxiv.org/abs/2412.03238v3) concerns the maximum service distance. Proportional fairness also tests each pair against its own local alternative.

### Why one exchange fails

In remote regions, place two voters who initially need only one center between them. A new arrival beside an uncovered voter forces the policy to use its one new center there. Each such arrival replaces a voter removed from a target graph. The adversary can therefore thin out the target population while making it impossible to add a center there.

The graph contains smaller copies inside every half of its vertices. High incidence girth ensures that a center can obstruct at most one nearest vertex in the current copy at short range. Passing to an unmarked child increases the minimum distance to all surviving centers. Eventually two adjacent voters are arbitrarily far from service.

The adversary observes the output centers. [Section 7](REPLACEMENTS.md#7-fixed-sequences-for-randomized-policies) also gives, for any given randomized policy, a fixed sequence causing failure somewhere along the trajectory with probability arbitrarily close to one.

## Prior work search

The 12 December 2026 search covered the [version history](https://arxiv.org/abs/2612.10239), [public source](https://arxiv.org/src/2612.10239v1), authors' pages, [EC program](https://ec26.sigecom.org/program/main-technical-program/), citation indexes, preprints, forums and GitHub. We checked the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md) and indexed material from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). No earlier matching result surfaced. Index coverage is particularly limited for a preprint submitted five days earlier.

## Verification

### Insertions

[`InsertionBound.lean`](../../lean/InsertionBound.lean) verifies the following steps.

* `dyadic_agent_load_le_one` proves the charge bound for an agent represented at distinct dyadic levels. `insertion_path_budget` proves the path count from a bipartite vertex cover of the requisite size and the per-vertex and per-agent charge bounds. In the notation of Lemma 6 the two parts of the cover are $V\setminus L$ and $R$.
* The metric lemmas check propagation along a path, removing a middle vertex, shifting an endpoint at a quota change, growth of the terminal scale, and the distances and scale gaps for fresh vertices under the indicated hypotheses.
* `replacementPath_bound` controls arbitrarily long chains of shrinking records. `demandGeometry_cover` proves the factor 51600 for the three kinds of demand evidence. `insertionPF_of_geometry` derives the coalition guarantee given that evidence, an agent shared with the representative, and the radius comparison.

The construction and maintenance of the records, the existence and augmentation of the matching, the assignment of charges to the actual supports, and the induction that supplies these hypotheses while using one exchange are written proofs. The complexity analysis is also written.

### Replacements

[`RemoteState.prefix_bounds`](../../lean/ReplacementBound.lean) proves availability, monotonicity of target centers and the even-step counting invariant, given remote coverage and the prescribed responses. In the same file `force_terminal_pair` proves the nested distance induction from the finite copy certificate and the successful-response relation. The reduction from metric fairness to the remote constraints, construction of the hypergraphs and graph metric, linkage of these two lemmas, asymptotic estimate and randomized extension are written proofs.

Both modules and 31 declarations are checked with the [pinned Lean setup](../../lean/README.md). From the repository root run

```sh
(cd lean && lake env python3 -B check.py InsertionBound ReplacementBound)
python3 -B results/one-exchange/verify.py
python3 -B results/one-exchange/verify.py --trace split
python3 -B results/one-exchange/replacement.py
```

The optional checker simulates 41 finite streams with 667 insertions, 97 epoch changes and 14 negative controls. The `split` trace shows a two-vertex path becoming a three-vertex path at a doubling without exchanging a site. The checker exercises deterministic choices and is independent of the general proof.

The replacement checker enumerates the remote counting game for even target sizes 2 through 12. It represents each side by its activation flag and center count, identifies interchangeable regions, and allows all responses consistent with remote coverage, even ones that violate fairness in the target. It examines 7,768 response branches. The hypergraph argument is independent of this test.

AI systems derived the two arguments, formalized the indicated estimates and performed independent checks.
