# Partial inner automorphisms of diagram monoids

**🟡 Partial Lean · Unrefereed · 29 December 2026 UTC**

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Membership test](ALGORITHM.md) · [Partition rigidity](../../lean/DiagramRigid.lean)

We answer the partition, Brauer, partial Brauer, planar, Jones, Motzkin and Kauffman cases of [Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier, *Journal of Algebra* 708 (2026), Problem 7.6, p. 266](https://doi.org/10.1016/j.jalgebra.2026.04.059), also [arXiv:2605.00041v1, p. 24](https://arxiv.org/pdf/2605.00041v1#page=24). The name “Martin” is undefined in the problem. We describe two possible interpretations separately. An earlier formulation appears in [Question 6.2 of arXiv:2301.04252v1](https://arxiv.org/pdf/2301.04252v1#page=48).

Each map acts separately on upper and lower half-diagrams. Its domain at each reference projection is a rectangle. On a nonempty rectangle the two actions determine the map up to a simultaneous relabelling by one element of the centre of the local group. Comparing all ranks at once forces this element to commute with the entire local monoid. For full partitions and partial Brauer, rank-one diagrams detect every change of labels. The two actions are therefore uniquely determined on each nonempty rectangle. For ordinary Brauer there can be a common exchange at rank two.

* [Proof and multiplication rule](PROOF.md) for all partitions, reflection-closed submonoids, and nonnegative loop costs. This includes planar partitions, Brauer, partial Brauer, Jones or untwisted Temperley–Lieb, Motzkin and Kauffman. Section 4 treats two specified Martin-associated classes without inferring the intended meaning of the undefined name “Martin”.
* [Membership algorithm](ALGORITHM.md) for arbitrary finite monoids, including the smallest monoid in which intersections of single-generator domains fail. Loop-counted diagrams with finitely many shapes reduce to a finite table by [the zero quotient](PROOF.md#5-recorded-loops-and-the-zero-quotient).

The [results on natural conjugacy in §5 of arXiv:2301.04252v3](https://arxiv.org/html/2301.04252v3) concern individual elements. Here the parameters describe the simultaneous action, domain, multiplication and equality of the generated maps. We use the classical [partition coordinates of FitzGerald and Lau](https://doi.org/10.1017/S0004972710001851), the [zero quotient of Lau and FitzGerald](https://doi.org/10.1080/00927870600651414), and the [general restriction rule](../endomorphism-domains/PROOF.md). For the Kauffman monoid the conclusion is $\operatorname{Inn}(K_n)\cong\operatorname{Inn}(N_n)$, where the existing monoid $N_n$ kills any product creating a circle.

## Formal statements

The Lean development uses [InnerDefs](../../lean/InnerDefs.lean) for the generated monoid and [InnerCuts](../../lean/InnerCuts.lean) for the restriction rule. The product of graphs applies the left factor first.

| File | Main statements |
|---|---|
| [DiagramWing](../../lean/DiagramWing.lean) | Right ideals, recovery of a half from its projection, preservation of the source projection, and composition of the two actions |
| [DiagramCoordinates](../../lean/DiagramCoordinates.lean) | `Panel.kernel` gives the exact central ambiguity. `Cover.lift_atom` models each generator, including the cost conditions |
| [DiagramModel](../../lean/DiagramModel.lean) | `toPartition`, `stacked`, `reflect_partition` and `partitionModel` give a model for the usual two-row partitions. `restrict` handles reflection-closed submonoids. `Cover.classify` is the general monoid isomorphism and `Cover.finite_inner` proves finiteness for finite shapes |
| [DiagramForms](../../lean/DiagramForms.lean) | `DiagramTest.Form.graph_next`, `normal`, `pack` and `first_order` give explicit multiplication, a description by lists, a bound on the list size and a membership criterion |
| [DiagramNames](../../lean/DiagramNames.lean) | `Cover.all_names`, `name_mul`, `name_eq` and `Panel.kernel_on` give unrestricted parameters and equality using selected projections. `Count.twist_model` handles twists. `DiagramTest.Example.sharp` proves the obstruction at order seven |
| [DiagramRigid](../../lean/DiagramRigid.lean) | `Panel.silent_of_equal` tests the full corner. `probe_rigid`, `partition_kernel` and `Cover.partition_names` prove uniqueness on every nonempty rectangle of the partition model |
| [DiagramZero](../../lean/DiagramZero.lean) | `DiagramInner.Count.compression`, `transfer` and `finite_test` prove the quotient isomorphism, graph correspondence and finite test without requiring reflection |

The numerical size bound, identifications of the named subclasses and their label groups, the combinatorial verification of the loop cocycle, the generator count, complexity estimates and lower bound on the order of the obstruction are written arguments. The Lean theorems take the indicated submonoid closure or cocycle data as hypotheses where applicable.

## Finite checks

Run from the repository root with Python 3.10 or newer and the [pinned Lean setup](../../lean/README.md).

```sh
python3 -IB results/diagram-monoids/verify.py
python3 -IB results/diagram-monoids/membership.py
(cd lean && lake env python3 -B check.py DiagramRigid DiagramZero)
```

[verify.py](verify.py) compares direct stacking with half-diagram transport. It checks all seven families in the script through degree two and also all Brauer, Jones and Kauffman cases at degree three. The remaining degree-three cases are samples. For Kauffman it compares the full generated sets with the quotient calculation through degree three, tracking depth changes symbolically.

[membership.py](membership.py) compares the membership test with direct closure on 170 labelled monoid tables of orders one through four, fixing the label of the identity. It checks 98,224 partial maps through order four and all 5,666 binary relations through order three, and checks the seven-element example separately.
