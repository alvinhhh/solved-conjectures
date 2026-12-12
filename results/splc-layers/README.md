# A core allocation that loses price support when segments merge

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/SplcLayers.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**No.** Pricing the segments of a public good separately can produce an allocation that no single personal unit price per original good will support. The failure occurs even at the **unique** optimum of the capped spending program.

Give two participants one unit of budget each. For funding amounts $a,b$ on two projects, let

$$
u_1(a,b)=2a+6\min(a,1)+8b,\qquad u_2(a,b)=8a+2b.
$$

Only the first participant’s marginal value of project $A$ changes after its first unit. When its two units are separate goods, the program funds them at $1$ and $1/2$, leaving $1/2$ for $B$. Both participants get utility 13. After merging, any candidate prices that clear and keep this allocation affordable let the first participant buy $(1,2/3)$ instead, obtaining $40/3>13$.

## Question and scope

Christian Kroer and Dominik Peters, [*Computing Lindahl Equilibrium for Public Goods with and without Funding Caps*](https://doi.org/10.1145/3848506), [§5.6, footnote 9 and Definition 7, p. 32](https://arxiv.org/pdf/2503.16414v3#page=32), raise the question whether merging segments of a zero-respecting Lindahl equilibrium still gives a Lindahl equilibrium for the original separable piecewise-linear concave utilities. The example answers this question for allocations, allowing **all** possible new personal prices.

Their [Proposition 3](https://arxiv.org/pdf/2503.16414v3#page=33) guarantees that the allocation lies in the core. The example satisfies that conclusion. Another segment equilibrium merges to $(1,1)$, which does have supporting prices. The obstruction concerns a guarantee for the reduction, including the output of [Program (16)](https://arxiv.org/pdf/2503.16414v3#page=24). The general computational question for these utilities is separate.

## Prior work

The footnote appears in [version 2](https://arxiv.org/pdf/2503.16414v2#page=32) and [version 3](https://arxiv.org/pdf/2503.16414v3#page=32). The authors identify differing segment prices as a possible difficulty. The example rules out every way of redistributing the payments across participants, even when the deviation must respect the public budget.

[Fain, Goel and Munagala, §2.1](https://arxiv.org/pdf/1610.03474#page=8) give a related marginal condition for supporting prices. [Tao and Zheng](https://arxiv.org/pdf/2511.04572v2#page=42) discuss funding caps as a direction for extending their methods. [Pyne and Verma](https://arxiv.org/pdf/2612.10875#page=9) discuss computing core allocations. Core membership alone does not imply the price support at issue here.

Searches on 11 December 2026 (Pacific time) covered the paper’s revisions, citing works, preprints, public discussion sites, GitHub, the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md) and result summaries from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/0b7cf2540f427b8af6cc23587c47718297dbb100) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). Terms included Lindahl, SPLC, the paper identifier, funding caps, segment prices, public goods and counterexample. No earlier direct answer surfaced. Search coverage is incomplete.

## Verification

[`SplcLayers.optimizer_failure`](../../lean/SplcLayers.lean) links the unique optimizer, its payments and funding, the reduced equilibrium, core membership, failure of every original price system and a supported alternative. The theorem quantifies over real payments, prices and comparison bundles. `SplcLayers.counterexample` checks the subdivision, budgets, valuations and reduction directly. `SplcOptimum.unique_optimizer` proves uniqueness including the zero-payment cases. The final observation about a second **segment** equilibrium in the proof is an illustration outside Lean.

All 33 registered declarations passed a clean Lean 4.35.0 build, fresh import and kernel replay. Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom reports. From the repository root with [the pinned dependencies](../../lean/README.md) and Python 3.10 or later, run

```sh
(cd lean && lake env python3 -B check.py SplcLayers)
python3 -B results/splc-layers/verify.py
```

The optional checker enumerates vertices using exact fractions. It verifies demand, the core inequalities, the supporting-price obstruction, the log-sum equality data and three deliberately invalid certificates. Every vertex in dimension $d$ is the intersection of $d$ independent active constraint planes. The checker tries all such subsets, splitting at the kink when needed, so it covers the extrema of each linear piece. The logarithm inequality itself is proved in Lean.

AI systems derived the argument, formalized it and independently checked the result.
