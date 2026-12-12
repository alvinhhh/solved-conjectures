# Fully dynamic proportional clustering at the exact quota

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Quota plan](../../lean/QuotaPlan.lean) · [Switching proof](../../lean/CommitteeSwitch.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 12 December 2026 UTC**

**At most 15 center exchanges per insertion or deletion suffice for $(1,190)$ proportional fairness.** The eligibility threshold is exactly $\lceil n/k\rceil$ at the current population size $n$. This holds even when the threshold decreases.

## Question and answer

Evi Micha, Satish Panda and Vasilis Varsamis ask in [§7, p. 25](https://arxiv.org/pdf/2612.10239v1#page=25) of [*Dynamic Consistent Proportionally Fair Clustering*](https://arxiv.org/abs/2612.10239v1) whether both approximation and worst-case recourse can be constant at the exact threshold in the fully dynamic model. Their Theorem 5.1 gives factor 18 with two exchanges for groups of at least $\lceil n/k\rceil+3$ in this model.

The answer is **yes** for the fixed feasible set in §2, with at least $k$ sites and the enclosing minima used there. Only nonempty coalitions are tested. The algorithm is deterministic, online and polynomial for explicit finite metrics. [Section 5 of the proof](PROOF.md#5-a-variant-for-general-feasible-sets) gives a factor of 334 without exact enclosing minima, provided no possible agent outside the feasible set has distance zero from it. It also explains the singleton obstruction if this condition fails. For an implementation over an infinite site set we assume access to the indicated site choices, distances and at least $k$ distinct feasible sites for filling a committee. The minimum possible recourse for the fully dynamic model is a separate question.

## Idea and precedents

Start a plan every $\lceil k/9\rceil$ updates for $k\ge12$. A plan fixes a low internal quota and omits just enough agents to fit. The omitted agents lead disjoint batches chosen at initialization. If an eligible ball loses too many agents, one of those batches supplies the necessary retained agents nearby. The plan stays valid long enough to switch to its successor.

The fixed-quota step adapts the qualified groups of [§4](https://arxiv.org/html/2612.10239v1#S4). The authors also make gradual replacements in §5. [Chenglin Fan, Lemma 6.1](https://arxiv.org/pdf/2611.17296v1#page=39) already gives pointwise interpolation between fixed endpoints, bounding distance to an intermediate set by twice the distance to one endpoint plus the distance to the other. Here both endpoint committees change during the switch. Reserving active sites for new sources preserves a pointwise bound for the current demands.

The 12 December 2026 search covered the [version history](https://arxiv.org/abs/2612.10239), [public source](https://arxiv.org/src/2612.10239v1), authors' pages, [EC program](https://ec26.sigecom.org/program/main-technical-program/), citation indexes, preprints, forums and GitHub. We checked the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md) and indexed material from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). No earlier matching result surfaced. Index coverage is particularly limited for a preprint submitted five days earlier.

## Verification

[`QuotaPlan.lean`](../../lean/QuotaPlan.lean) proves the interval and batch arithmetic, the 21-cover from the qualified-group invariants, existence of the companion batches, the omission bound given the companion property, and the distance transfers. [`MovingCenters.interpolation`](../../lean/CommitteeSwitch.lean) proves the finite switching theorem given two feasible size-$k$ committee streams with recourse at most two and a 63-cover at the supplied positive quotas. It proves both endpoints, exact size, feasibility, fairness factor 190 and recourse at most 15. The file also proves a single reservation repair and switch step.

The maintenance of the qualified family, the update of the intact batch list, the construction and online concatenation of the plans, and the extension to general feasible sets are written proofs. The Lean interpolation theorem is existential for a finite horizon. The proof explains how each step uses only information available at that time.

Both modules and 14 registered declarations passed a clean Lean 4.35.0 build, fresh import and kernel replay. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py QuotaPlan CommitteeSwitch)
python3 -B results/exact-dynamic-clustering/verify.py
```

The optional integer checker exercises 181 individual updates across 14 traces, including 56 completed switches and nine tests that deliberately break invariants. Its finite examples use quotas one through three.

AI systems derived the argument, formalized the main estimates and the switching theorem, and independently checked the result.
