# Partial inner automorphisms of finite group actions

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ActionInner.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

For a group $G$ acting on a finite set $X$, the partial inner automorphisms of $\operatorname{End}_G(X)$ have canonical tables. Each table records which pairs of point values can occur together on the input and output layers. To multiply, join two tables along their common layer, delete unsupported entries, then discard that layer. Two maps are equal exactly when their tables agree.

The construction works for nonabelian groups. It also resolves an ambiguity already visible for the two-point regular action of $C_2$. Two different pairs of bijections in the description in §6 induce the same map. The tables replace that parametrization. They use at most $4|X|^4$ bits per element. Listing the entire monoid can require many such tables.

## Question and related work

João Araújo, Wolfram Bentz, Michael Kinyon, Janusz Konieczny, António Malheiro and Valentin Mercier ask for a nonabelian extension in [Problem 7.7, p. 24](https://arxiv.org/pdf/2605.00041v1#page=24) of [*The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*](https://doi.org/10.1016/j.jalgebra.2026.04.059). The answer gives the structural conclusion of [§6](https://arxiv.org/pdf/2605.00041v1#page=15) by a different description. It makes no claim that all the intermediate stabilizer formulas remain valid.

The local deletion procedure is classical [path consistency](https://cse.unl.edu/~choueiry/Documents/vanBeek-Dechter-jacm95.pdf). The proof explains why deletion computes the exact binary projections for these particular constraints. The [SCOPE census for full transformation monoids](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/25/exact-base-rank-census-for-partial-inner-automorphisms-of-finite--09ec786de42d/RESULT.md) concerns the special case of a trivial action. A bounded search through 15 December 2026 found no earlier general answer. Priority remains unconfirmed.

## Verification

[ActionTable.problem_7_7](../../lean/ActionInner.lean) proves that a graph belongs to the generated monoid exactly when it has a unique generated table, that decoding respects products, and that each generator decodes to the defining partial map. [Graphs](../../lean/InnerDefs.lean) multiply in application order, so the table product of $T$ followed by $U$ represents $U\circ T$.

The proof covers [stabilization](../../lean/ActionTable.lean), [extension of consistent assignments](../../lean/ActionExtend.lean), [elimination of the middle layer](../../lean/ActionProject.lean) and the [generator equations](../../lean/ActionWires.lean). The two-point observation, orbit enumeration and running-time bound are explained in the written proof. The Lean theorem concerns the representation and its operations.

Run the [pinned checker](../../lean/README.md) from the repository root.

```sh
(cd lean && lake env python3 -B check.py ActionInner)
python3 -B results/action-tables/verify.py
```

Lean 4.35.0 checked and replayed all six modules. The 32 named declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The independent finite check compares all binary projections for 234 generator choices and 544 products across five actions, including the empty action, the regular action of $C_2$ and three actions of $S_3$.
