# A convex program for capped public goods with mixed CES preferences

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/CappedCES.lean) · [Exact examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**For mixed CES preferences, one convex minimization gives a Lindahl equilibrium under funding caps.** Participants can have different constant elasticities of substitution. Linear, Cobb–Douglas and fixed-proportions preferences can all occur in the same market, alongside positive and negative CES powers. The minimum is attained, its value is zero, and **every minimizer** gives funding and personalized unit prices.

The difficulty with caps is visible with just one participant. Give that participant budget one and utility $x_1x_2$. Cap the two projects at $1/4$ and $1$. The uncapped rule of spending half on each project is infeasible. At unit prices the participant instead chooses $(1/4,3/4)$. With several participants the program must determine the prices and the funding together.

## Research direction and scope

Christian Kroer and Dominik Peters ask in the [third technical question of their conclusion, p. 34](https://arxiv.org/pdf/2503.16414v3#page=34) whether their convex program for public goods extends to nonlinear utilities. We take the capped setting of [Definition 1, p. 7](https://arxiv.org/pdf/2503.16414v3#page=7) and [Program (16), pp. 24–25](https://arxiv.org/pdf/2503.16414v3#page=24) in [*Computing Lindahl Equilibrium for Public Goods with and without Funding Caps*](https://doi.org/10.1145/3848506).

[The theorem](PROOF.md#1-market-and-theorem) gives such an extension for the mixed CES family. Budgets and finite caps are positive. Projects may also have no cap. Coefficients may vanish, with at least one supported pair in each row and column. Budgets may go unspent. Only the common allocation is subject to the overall budget. The demand test uses the original caps and the participant’s own budget, even if an alternative would exhaust more than the public budget.

## How the program works

For a participant with exponent $r\le 1$, split the log condition on each project between a quoted price and total funding, with respective weights $s=1/(2-r)$ and $1-s$. Fixed proportions use $s=0$. One extra relative entropy per project accounts for the part of the funding left over after weighting by $s$.

A [sum of nonnegative terms](PROOF.md#3-an-identity-for-the-objective) explains why value zero suffices. A separate [minimax argument](PROOF.md#4-attaining-zero) proves that zero is attainable. On a funded project divide each participant’s payment by total funding. On an unfunded project use the quotes. A simultaneous test of every potential contributor keeps even those prices within the unit cost.

To see the connection with Program (16), set every exponent to one. All offsets vanish. The spending terms then give exactly the negative of that program’s objective with normalized valuations $\exp(c_{ij})$. Eliminating the quotes leaves $\sum_i\exp(c_{ij}-\lambda_i-\mu_j)\le 1$ on the supporters of each project. These constraints are independent of spending. The remaining objective $\sum_i B_i\lambda_i+\sum_j R_j\mu_j$ bounds the original maximum from above by the gap identity, and attainment at zero makes this bound tight.

The result concerns an exact optimization problem. It gives no bit-complexity bound for solving it to prescribed accuracy, no guarantee of finding every equilibrium and no extension to arbitrary nonlinear utility functions.

## Closest prior work

* [Fain, Goel and Munagala, §2](https://arxiv.org/pdf/1610.03474v2#page=9) already give a nonlinear public-goods program. [Tao and Zheng, §§3–4](https://arxiv.org/pdf/2511.04572v2#page=14) treat uncapped CES, heterogeneous powers and the homogeneous welfare characterization. They discuss funding caps in [§8](https://arxiv.org/pdf/2511.04572v2#page=42). Their uncapped spending equalities and fixed Cobb–Douglas shares need not apply with caps.
* [Cheung, Cole and Tao, §3.2](https://arxiv.org/pdf/1806.04746v1#page=5) use a mixed CES saddle problem for private goods. The spending-restricted Fisher program of [Cole et al., Appendix B](https://arxiv.org/pdf/1609.06654v1#page=18) also gives a close special case for fixed proportions with full spending.
* Jointly constrained comparisons have precedents in [Nikaidô and Isoda](https://msp.org/pjm/1955/5-5/pjm-v5-n5-p15-p.pdf) and [Flåm and Ruszczyński, Proposition 4](https://www.econstor.eu/bitstream/10419/259930/1/wp2006-009.pdf#page=6). [Juditsky and Nemirovski](https://arxiv.org/abs/2102.01002) give general machinery for convex–concave problems. The contribution here is the explicit single convex minimization for **capped mixed** public goods and the proof of attainment and price recovery, including empty projects and slack budgets.

Searches on 11 December 2026 (Pacific time) covered revisions, citing papers, preprints, author pages, public forums, GitHub, the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md) and result summaries from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/41031197b684aa0585922737fbfbc01f327497a4) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). Terms included the paper identifiers, Lindahl, funding caps, mixed CES, Shmyrev, public goods, Leontief and spending restrictions. No earlier direct solution for this combination surfaced. Index coverage is incomplete.

## Verification

[`CappedCES.Market.answer`](../../lean/CappedCES.lean) supplies an explicit normalization from the market data. `CappedCES.Market.convex_program` proves the conclusion for every shift meeting the strict normalization inequality. Both include convexity, existence of a minimizer, value zero and individual demand at the recovered prices for the original preferences. [CesSpending](../../lean/CesSpending.lean) proves the convexity and objective identity. [CesRecovery](../../lean/CesRecovery.lean) proves attainment and the price conditions. The illustration, linear specialization, size observation and exponential-cone representation are outside Lean.

All 62 registered declarations passed a clean Lean 4.35.0 build, fresh import and kernel replay. Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom reports. From the repository root with [the pinned dependencies](../../lean/README.md) and Python 3.10 or later, run

```sh
(cd lean && lake env python3 -B check.py CappedCES)
python3 -B results/capped-ces/verify.py
```

The optional checker verifies six certificates and separately tests market clearing and demand, using rational powers by clearing denominators. Its example coefficients already meet the strict normalization with zero shift. It includes unfunded projects, binding caps, slack budgets, irrational marginal scales and 33 rejection controls for invalid certificates and market checks.

AI systems derived the argument, formalized it and independently checked the result.
