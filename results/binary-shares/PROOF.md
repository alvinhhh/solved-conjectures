# Two four-project games without a pure equilibrium

[Question and verification](README.md) · [Source, Appendix C](https://arxiv.org/pdf/2508.09741v2#page=14)

Two proposers own disjoint pairs of projects. A single voter approves every project, so the supporter sets are identical and satisfy the party-list condition. Each proposer earns the total cost of the projects funded from their submission. An equilibrium requires that neither proposer can earn strictly more by changing their own submission while the other stays fixed.

The voter begins with the entire budget. In binary-utility MES the payment equation for a project of cost $c>0$ at balance $b$ is

$$
\min(b,\rho)=c.
$$

A solution requires $b\ge c$ and $\rho\ge c$. Conversely, if $b\ge c$, taking $\rho=c$ works. MES minimizes this price among submitted projects still available, deducts the cost and repeats. With distinct costs the funded list is exactly the longest affordable prefix in increasing cost order. Once the next project fails, every larger one fails too. There is no completion step.

## Any nonempty subset

Alice owns projects costing 3 and 5. Bob owns projects costing 4 and 6. The budget is 11. The entries give the two payoffs in the order Alice, Bob. Each project is identified by its cost.

| Alice submits | Bob submits 4 | Bob submits 6 | Bob submits 4 and 6 |
|---|---:|---:|---:|
| 3 | (3, 4) | (3, 6) | (3, 4) |
| 5 | (5, 4) | (5, 6) | (5, 4) |
| 3 and 5 | (3, 4) | (8, 0) | (3, 4) |

If Bob submits 4, whether or not he also submits 6, Alice's unique best reply is 5 alone. Against 5 alone Bob can improve from 4 to 6 by submitting only 6. If Bob submits only 6, Alice's unique best reply is both projects. She then collects 8, leaving 3. Bob can switch to 4 and earn 4 instead of zero. These cases cover every profile.

## Exactly one project

Now Alice owns the projects costing 1 and 4, Bob owns those costing 3 and 5, and the budget is 6. Each proposer must submit one project.

| Alice submits | Bob submits 3 | Bob submits 5 |
|---|---:|---:|
| 1 | (1, 3) | (1, 5) |
| 4 | (0, 3) | (4, 0) |

The following cycle visits every profile. The labels identify the player whose payoff strictly increases.

$$
 (1,3)\xrightarrow{\text{Bob}}(1,5)
 \xrightarrow{\text{Alice}}(4,5)
 \xrightarrow{\text{Bob}}(4,3)
 \xrightarrow{\text{Alice}}(1,3).
$$

The coordinates in this display identify the two submitted projects. Since each profile has an outgoing strict improvement, none is an equilibrium.

## Relation to earlier examples

The [proof of Proposition 5.2](https://arxiv.org/pdf/2508.09741v2#page=11) assigns costs 1 and 3 to the first proposer and 4 and 5 to the second, also with budget 6. In the cost-utility version of MES the priority can put 4 ahead of 3. Under binary utilities the project costing 3 wins that comparison. With the original ownership, submitting 3 is then a best reply to either 4 or 5, and neither choice by the second proposer wins against 3. Exchanging ownership of the projects costing 3 and 4 gives the second matrix above.

The [competitive knapsack game](https://arxiv.org/abs/2612.07629) also studies strategic lists and greedy selection. Its general model separates weights and profits. Here there is only one number per project, which determines both the voter's least payment parameter and the owner's payoff upon selection. In [strategic cost selection](https://arxiv.org/abs/2407.18092) the price itself is strategic. In the present games all project costs are fixed.
