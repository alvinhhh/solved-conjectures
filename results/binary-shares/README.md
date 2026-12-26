# Binary-utility equal shares with one voter

[Catalogue](../../README.md) · [Payoffs and deviations](PROOF.md) · [Lean proof](../../lean/BinaryShares.lean) · [Exact enumeration](verify.py)

**✅ Fully Lean verified · Unrefereed · 26 December 2026 UTC**

**Neither submission convention guarantees a pure equilibrium.** One voter approving all four projects suffices in each case. All costs are distinct, so tie-breaking has no effect.

In the final paragraph of [Appendix C, p. 14 of *Project Submission Games in Participatory Budgeting*](https://arxiv.org/pdf/2508.09741v2#page=14), Faliszewski, Janeczko, Kaczmarczyk, Lisowski and Pierczyński ask whether party-list games under binary-utility MES always have an equilibrium. They ask both about arbitrary nonempty submissions and about choosing exactly one project. The two questions have different action sets. The second example changes the assignment of two projects in the authors' [Proposition 5.2 example](https://arxiv.org/pdf/2508.09741v2#page=11).

| Submission rule | Alice's costs | Bob's costs | Budget | Legal profiles | Pure equilibria |
|---|---|---|---:|---:|---:|
| Any nonempty subset | 3, 5 | 4, 6 | 11 | 9 | 0 |
| Exactly one | 1, 4 | 3, 5 | 6 | 4 | 0 |

“Binary” describes the voter's utility. A proposer still receives the **sum of the costs** of their funded projects. With one voter, a project of cost $c$ at balance $b$ has a feasible payment parameter $\rho$ exactly when $c\le b$. Its smallest such parameter is $c$. The rule therefore buys the cheapest remaining project that fits, and stops when none fits.

## Verification

[BinaryShares.lean](../../lean/BinaryShares.lean) defines the payment equation, compares each choice with every affordable remaining project, and requires that no project be affordable at termination. `BinaryShares.fund_iff` proves that the increasing-price scan is the unique complete run for distinct costs. This argument allows arbitrary intermediate prices in an ordered domain with the stated minimum and natural-number embedding laws.

`BinaryShares.unrestricted_solved` and `BinaryShares.singleton_solved` verify all costs, submissions, funded outcomes and payoffs for their respective games. They prove that every legal profile admits a strictly profitable legal unilateral deviation. The article's comparisons with earlier examples are contextual.

Run the [checker](verify.py) with Python 3.10 or later. It reconstructs both matrices, finds the deviations and checks the effect of changing the ownership of the middle two costs in the second example.

```sh
python3 -IB verify.py
python3 -IBO verify.py
```
