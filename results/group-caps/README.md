# Which caps on groups of public goods preserve equilibrium?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/GroupCaps.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**A group cap that excludes an otherwise affordable combination of individually feasible funding levels can destroy equilibrium.** This gives an exact test for the direct extension of Kroer and Peters’ model, where the personalized prices, producer rule and individual budget constraints stay the same.

Fix a total budget $T>0$ and any number of participants $n\ge2$. Each group $S_r$ of projects has a positive spending cap $C_r$. Groups can overlap. Put $c_j$ equal to the minimum of $T$ and the caps of all groups containing project $j$, with $c_j=T$ for an uncovered project. Then a Lindahl equilibrium exists for **every** positive budget split and every supported nonnegative linear valuation profile if and only if

$$
\boxed{\quad C_r\ \ge\ \min\left(T,\sum_{j\in S_r}c_j\right)
       \quad\text{for every group }r.\quad}
$$

If the test fails, some positive budget split and strictly positive valuations make **every** feasible allocation vulnerable to an objection by one participant acting alone. The same test therefore characterizes universal existence of a weak-core allocation. A failed test leaves open what happens for a particular split and profile. With a single participant, unit prices and a utility maximizer under the budget and all caps always suffice.

For example, let two participants have one unit each. Impose $x_1+x_2\le1$ and $x_2+x_3\le1$. The full budget can be spent at $(1,0,1)$. With valuations $(8,2,2)$ and $(2,8,2)$ each participant can independently secure utility 8, yet their utility sum is at most 14. The [proof](PROOF.md) shows how to turn any failure of the test into a two-part obstruction, even with an arbitrarily large fixed population.

## Question and interpretation

Christian Kroer and Dominik Peters, [*Computing Lindahl Equilibrium for Public Goods with and without Funding Caps*](https://doi.org/10.1145/3848506), [last technical question, p. 34](https://arxiv.org/pdf/2503.16414v3#page=34), ask about extending caps to spending on sets of projects. We impose exactly those caps on both the common allocation and each participant’s comparison bundles in [Definition 1](https://arxiv.org/pdf/2503.16414v3#page=7). The producer still faces unit costs and unrestricted nonnegative production. The total budget constrains the common allocation. Each participant’s comparison is constrained by their own personalized budget and the caps.

The existence proof allows a participant with all valuations zero and allows total capacity below the budget. The failure examples can have all valuations positive and enough capacity to spend the entire budget, as in the example above.

The question allows several modeling choices. This characterization concerns the direct extension just specified. Changing the producer’s feasible set, sharing cap rights proportionally among coalitions or requiring exact spending per group leads to different questions. The [general theorem](PROOF.md#the-domain-test) covers any closed convex downward-closed region with positive room on every axis, including unbounded regions.

## Prior work

Kroer and Peters establish existence for individual project caps. [Mavrov, Munagala and Shen, Example 1.3](https://arxiv.org/pdf/2305.02868#page=6) already exhibit a closely related obstruction using a partition constraint in committee selection. Their averaging argument survives fractional selection. The result here is the necessary and sufficient criterion for **each fixed population size**, including the matching existence direction and an explicit test for arbitrary finite overlapping families.

[Jain, Sornat, Talmon and Zehavi](https://arxiv.org/abs/2012.05213) study project groups in discrete participatory budgeting. [Garg, Goel and Plaut](https://arxiv.org/abs/1807.10836) use other price systems for public decisions. [Tao and Zheng](https://arxiv.org/pdf/2511.04572v2#page=42) discuss funding caps as a further direction.

The 11 December 2026 (Pacific time) search covered the source paper and revisions, OpenAlex citing records for the source and the partition example, preprints, public discussions, the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md), and summary records from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/0b7cf2540f427b8af6cc23587c47718297dbb100) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). Terms included Lindahl, funding caps, public decisions, project groups, weak core, packing constraints and partition constraints. No earlier equivalent characterization surfaced. Index and repository coverage is incomplete.

## Verification

[`GroupCaps.group_caps`](../../lean/GroupCaps.lean) proves the displayed equivalences. `GroupCaps.market_iff` and `GroupCaps.core_iff` give the general domain characterization. `GroupCaps.singleton_failure` constructs the stricter obstruction. The existence direction imports [`Funding.Instance.converges`](../../lean/CappedDynamics.lean), with uncapped comparisons handled explicitly.

The 15 registrations in the new module and 48 in its two dependencies passed compilation and kernel replay under Lean 4.35.0. Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom reports. From the repository root with [the pinned dependencies](../../lean/README.md) and Python 3.10 or later, run

```sh
(cd lean && lake env python3 -B check.py GroupCaps)
python3 -B results/group-caps/verify.py
```

The optional rational checker compares the formula with vertex enumeration on 2,317 small systems. It also certifies the examples and checks that deliberately invalid certificates are rejected. The general theorem is independent of finite testing.

AI systems derived the argument, formalized it and independently checked the result.
