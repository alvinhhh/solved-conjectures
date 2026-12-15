# Partial inner automorphisms of transformation submonoids

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/TransformQuotient.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

Let $G$ be any permutation group on a finite set $X$, let $t$ be an extra transformation, and put $S=\langle G,t\rangle$. A quotient of codes describes $\operatorname{Inn}(S)$. Each code specifies image and kernel constraints and two transformations. Multiplication updates these data directly. Equality can be decided by recording which pairs of point values occur together in a feasible transformation from $S$.

The result holds for every transformation submonoid. For a transitive group synchronizing $t$, the joint comparison simplifies to two separate tests. The [four-point example](PROOF.md) shows why that simplification can fail for other transitive groups, even with a nonpermutation $t$.

## Question and antecedents

João Araújo, Wolfram Bentz, Michael Kinyon, Janusz Konieczny, António Malheiro and Valentin Mercier ask about specified group classes in [Problem 7.2, p. 24](https://arxiv.org/pdf/2605.00041v1#page=24) of [*The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*](https://doi.org/10.1016/j.jalgebra.2026.04.059). The general statement includes an extra permutation outside $G$. The specialization uses [Araújo, Cameron and Steinberg, §3](https://arxiv.org/pdf/1511.03184#page=25).

[Theorems 5.1 and 5.6](https://arxiv.org/pdf/2605.00041v1#page=9) already describe transformation domains and products in the full monoid. The [SCOPE base-rank census](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/10/25/exact-base-rank-census-for-partial-inner-automorphisms-of-finite--09ec786de42d/RESULT.md) also treats that case. A submonoid can omit the transformations that would distinguish two descriptions. The quotient here accounts for exactly those additional identifications. A bounded search through 15 December 2026 located no equivalent general answer. Priority remains unconfirmed.

## Verification

[TransformCode.problem_7_2](../../lean/TransformQuotient.lean) proves that decoding the quotient gives a bijection preserving multiplication. The same module proves the arbitrary-submonoid presentation and the synchronizing specialization. [TransformCode](../../lean/TransformCode.lean) proves the generator and product rules. [TransformKernel](../../lean/TransformKernel.lean) proves the two equality tests. The size and operation counts in the written proof concern raw codes. Finding the realized observations or listing the full quotient may be expensive.

Run the [pinned checker](../../lean/README.md) from the repository root.

```sh
(cd lean && lake env python3 -B check.py TransformQuotient)
python3 -B results/transformation-submonoids/verify.py
```

Lean 4.35.0 checked and replayed four modules and 28 named declarations. Their dependencies on axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. The independent finite check compares the formulas with direct graphs for 1,606 generator choices and 22,429 products over seven examples. Its final column counts equal graphs that the separate tests would distinguish. This column is always zero in the examples containing every constant map.
