# Residual finiteness and partial inner automorphisms

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/InnerResult.lean) · [Finite examples](verify.py)

**✅ Fully Lean verified · Unrefereed**

**Answer.** A finitely generated residually finite semigroup $S$ can have a partial inner automorphism monoid $\operatorname{Inn}(S)$ that fails residual finiteness. Four integer matrices suffice.

Reduction modulo suitable integers separates matrices. Inside $\operatorname{Inn}(S)$ a partial identity $e$ and a unit $c$ satisfy $ece\ne e$, yet $ec^ne=ece$ for every positive integer $n$. In each finite image some positive power of $c$ acts as the identity. Thus $e$ and $ece$ always have the same image.

## Question and prior work

João Araújo, Wolfram Bentz, Michael Kinyon, Janusz Konieczny, António Malheiro and Valentin Mercier, [*The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*](https://doi.org/10.1016/j.jalgebra.2026.04.059), ask [Problem 7.3 on p. 24 of the preprint](https://arxiv.org/pdf/2605.00041v1#page=24). The discussion before the question concerns the larger monoid of all partial automorphisms. This example uses only the generators in [Definition 3.8](https://arxiv.org/pdf/2605.00041v1#page=5).

The [SCOPE result on two-dimensional linear endomorphisms](https://github.com/SCOPE-Science/SCOPE2026/blob/0c1b45ed78fb9a94a9214b829e1c66dddf35943a/2026/10/25/partial-inner-automorphisms-of-two-dimensional-linear-endomorphi--240d56a8fe9d/RESULT.md) describes partial maps on nilpotent lines and their products for full matrix monoids over fields. The same line calculation appears here. The obstruction comes from retaining an infinite orbit of lines in a finitely generated semigroup of integer matrices and comparing it with periodicity in every finite image.

Searches on 12 December 2026 covered the source, related papers, public code and solution collections. They located no earlier answer to Problem 7.3. This search cannot establish priority.

## Verification

The formal proof uses [graphs of partial maps](../../lean/InnerDefs.lean). It [proves](../../lean/InnerSemantics.lean) that each graph and its reverse are functional and multiplicative and that reversal preserves the generated monoid. The [abstract obstruction](../../lean/InnerGraph.lean) allows homomorphisms into arbitrary finite semigroups. The [matrix construction](../../lean/InnerMatrix.lean) proves finite generation by nonempty words, residual finiteness and the separation calculation for every positive exponent.

Run the [pinned checker](../../lean/README.md) from the repository root.

```sh
(cd lean && lake env python3 -B check.py InnerResult)
python3 -B results/partial-inner-automorphisms/verify.py
```

Lean 4.35.0 checked and replayed all five modules. The 26 named declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The Python command checks finite examples independently. The proof uses no finite cutoff.
