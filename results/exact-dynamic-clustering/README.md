# Fully dynamic proportional clustering at the exact quota

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/OnlineFairness.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**At most 15 center exchanges per insertion or deletion suffice for $(1,190)$ proportional fairness.** The eligibility threshold is exactly $\lceil n/k\rceil$ at the current population size $n$. This holds even when the threshold decreases.

## Question and answer

Evi Micha, Satish Panda and Vasilis Varsamis ask in [§7, p. 25](https://arxiv.org/pdf/2612.10239v1#page=25) of [*Dynamic Consistent Proportionally Fair Clustering*](https://arxiv.org/abs/2612.10239v1) whether both approximation and worst-case recourse can be constant at the exact threshold in the fully dynamic model. Their Theorem 5.1 gives factor 18 with two exchanges for groups of at least $\lceil n/k\rceil+3$ in this model.

The answer is **yes** for fixed feasible sites under the assumptions of §2. Only nonempty coalitions are tested. The proof also gives an exact criterion without assuming the existence of minimum enclosing balls. For any fixed $k\ge1$ there must be at least $k$ feasible sites, and every possible voter with feasible sites arbitrarily close must have one at distance zero. These conditions suffice for the same 190 and 15 bounds. If the distance condition fails, a single voter rules out every finite approximation factor.

This includes an arbitrary metric with all points feasible. The construction is polynomial on explicit finite metrics. For infinite sets see [the choice assumptions](PROOF.md#5-scope-and-formal-statement). The minimum possible recourse in the fully dynamic model remains a separate question.

## Idea and precedents

Start a plan every $\lceil k/9\rceil$ updates for $k\ge12$. A plan fixes a low internal quota and omits just enough agents to fit. The omitted agents lead disjoint batches chosen at initialization. If an eligible ball loses too many agents, one of those batches supplies the necessary retained agents nearby. The plan stays valid long enough to switch to its successor.

The fixed-quota step adapts the qualified groups of [§4](https://arxiv.org/html/2612.10239v1#S4). The authors also make gradual replacements in §5. [Chenglin Fan, Lemma 6.1](https://arxiv.org/pdf/2611.17296v1#page=39) already gives pointwise interpolation between fixed endpoints, bounding distance to an intermediate set by twice the distance to one endpoint plus the distance to the other. Here both endpoint committees change during the switch. Reserving active sites for new sources preserves a pointwise bound for the current demands.

The 12 December 2026 search covered the [version history](https://arxiv.org/abs/2612.10239), [public source](https://arxiv.org/src/2612.10239v1), authors' pages, [EC program](https://ec26.sigecom.org/program/main-technical-program/), citation indexes, preprints, forums and GitHub. We checked the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md) and indexed material from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). No earlier matching result surfaced. Index coverage is particularly limited for a preprint submitted five days earlier.

## Verification

[`MovingCenters.dynamic_criterion`](../../lean/OnlineFairness.lean) proves both directions for arbitrary positive committee size. One deterministic policy is fixed before the starting population or update stream is known. It maintains feasibility, exact size and proportional fairness after each individual arrival or departure, with at most 15 new sites and no change on idle steps. `finite_dynamic_clustering` specializes this to a finite set with at least $k$ sites.

[ClusterStrategy.lean](../../lean/ClusterStrategy.lean) proves the singleton obstruction, approximate enclosing balls and the one-exchange fixed-quota rule. [ClusterSchedules.lean](../../lean/ClusterSchedules.lean) handles spoiled batches, omitted leaders, short plans and repeated switches, using [QuotaPlan.lean](../../lean/QuotaPlan.lean) and [CommitteeSwitch.lean](../../lean/CommitteeSwitch.lean). The [final step](../../lean/OnlineFairness.lean) uses classical choice to select a policy from these invariants. The [written proof](PROOF.md#5-scope-and-formal-statement) gives the finite algorithm and its running-time argument. Lean verifies the existence and guarantees of the policy, without certifying the Python implementation or its complexity.

All five modules and 32 registered declarations passed a clean Lean 4.35.0 build, fresh import and kernel replay. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py OnlineFairness)
python3 -B results/exact-dynamic-clustering/verify.py
```

The optional integer checker exercises 181 individual updates across 14 traces, including 56 completed switches and nine tests that deliberately break invariants. It checks the $3/2$ qualification threshold with integer arithmetic. Its finite examples use quotas one through three.

AI systems derived the argument, formalized the criterion and independently checked the result.
