# Shapley–Shubik power under simultaneous splitting

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Boundary estimate](BOUNDARY.md) · [Lean theorem](../../lean/PivotUniform.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

In a weighted voting game, mark voters of positive integer weights $a_1,\dots,a_r$. There are $m$ other voters of weight one. Let each marked voter split its weight into any integer partition. The same quota applies to both games, and every fragment still belongs to its original voter.

For **all valid integer quotas** $1\le T\le m+\sum_i a_i$, the marked voters keep at least half their combined Shapley–Shubik power. This answers [Conjecture 6.1](https://arxiv.org/pdf/2108.09216#page=15) affirmatively. The factor two is best possible. The inequality concerns the total over all marked voters and all their fragments. It makes no individual guarantee.

In the [special case posed in §7](https://arxiv.org/pdf/2108.09216#page=18), the marked pivot probability is at least $(W+1)/(2W)$, where $W$ is the total weight of all voters. The estimate holds throughout $m<T\le\sum_i a_i$, including the upper endpoint.

## Sources and prior work

Yotam Gafni, Ron Lavi and Moshe Tennenholtz, [*Worst-case Bounds on Power vs. Proportion in Weighted Voting Games with Application to False-name Manipulation*](https://doi.org/10.1613/jair.1.13136), JAIR 72 (2021), 99–135. See [Definitions 2.1 and 3.1](https://arxiv.org/pdf/2108.09216#page=5), [Definition 6.1](https://arxiv.org/pdf/2108.09216#page=14) and [the journal statement](https://jair.org/index.php/jair/article/download/13136/26720#page=15). Their Theorem 6.1 bounds power after a split in terms of proportional weight. The conjecture compares power before and after a split. Their Example 3.1 supplies the sharpness family.

Earlier guarantees for a voter splitting into [two identities](https://arxiv.org/pdf/1401.3869#page=9) or [several identities](https://cdn.aaai.org/ocs/7776/7776-36704-1-PB.pdf#page=3) depend on population and split size. On 11 December 2026 (Pacific time), searches of the proceedings, journal and preprint versions, citation indexes, authors' pages, public proof repositories and [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5) found no earlier resolution. Search coverage was incomplete and priority remains unconfirmed.

## Verification

[GLT.splitting_uniform](../../lean/PivotUniform.lean) quantifies over the original list, the unit count, the quota and any list of fragment lists with the prescribed sums. [The permutation average](../../lean/PivotOrders.lean) uses all orders of all labelled voters. [The counting identity](../../lean/PivotCoalitions.lean) relates it to the exact predecessor sums. The proof allows zero-weight fragments as well as marked units. The final file also proves the boundary estimate, the sharpness formula $2-1/k$ and failure of every smaller rational bound.

Lean 4.35.0 checked 25 local modules and 80 named declarations. The proofs use only the standard axioms of propositional extensionality, classical choice and quotient soundness. The formal argument uses finite sums and exact rational arithmetic. The written proof also gives a cycle interpretation and a direct coupling.

From the repository root, after installing the [pinned dependencies](../../lean/README.md), run

    (cd lean && lake env python3 -B check.py PivotUniform)
    python3 -B results/weighted-voting-splits/verify.py

The independent Python check enumerates labelled orders for 906 small games and tests all 7,618 legal game–quota combinations. It also checks 1,353 truncation comparisons, 8,642 conditional representative identities and 16 zero-weight examples.

AI systems developed and formalized the proof and independently checked the argument against the original question.
