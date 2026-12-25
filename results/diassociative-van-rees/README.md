# A diassociative van Rees loop need not be Moufang

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ReesAnswer.lean) · [Table checks](verify.py)

**✅ Fully Lean verified · Unrefereed**

[Kinyon and Wanless, Problem 3](https://arxiv.org/pdf/1103.0054v2#page=9) asks whether every diassociative van Rees loop is Moufang. Diassociativity means that each pair generates a group. The van Rees property requires exponent three in **every loop isotope**, as in [Theorem 1(4)](https://arxiv.org/pdf/1103.0054v2#page=1).

**No.** The [product on $\mathbb F_3^5$](PROOF.md#multiplication) is even commutative. Every pair lies in an image of the additive group $\mathbb F_3^2$. For the first three coordinate vectors $X,Y,Z$, the products $(X*Y)*(Z*X)$ and $(X*(Y*Z))*X$ agree in the first four coordinates and differ by one in the fifth.

## Scope and earlier work

The numbering follows the [2014 preprint revision](https://arxiv.org/abs/1103.0054v2) of [*Loops with exponent three in all isotopes*](https://doi.org/10.1142/S0218196715500356). [Fiala, p. 169](https://ajc.maths.uq.edu.au/pdf/40/ajc_v40_p167.pdf#page=3) already notes a commutative diassociative non-Moufang loop of exponent three of order 27. The additional requirement in Problem 3 concerns the exponents of all loop isotopes. The proof establishes diassociativity for the displayed loop itself.

Yufeng Liu's examples address [Problem 1](https://doi.org/10.5281/zenodo.25201575), [Problem 2](https://doi.org/10.5281/zenodo.25431739) and [Problem 6](https://doi.org/10.5281/zenodo.25437599). The question about [Steiner column systems](https://arxiv.org/pdf/1103.0054v2#page=12) is separate. No claim of least order, classification or historical priority is made.

## Verification

[ReesPlane.problem_three](../../lean/ReesAnswer.lean) proves the order, loop laws, commutativity, both parenthesizations of the cube in every loop isotope, associativity in every two-generated subloop and failure of the Moufang identity. The calculation uses [ReesProduct](../../lean/ReesProduct.lean) for cancellation and the translation identity, and [ReesLines](../../lean/ReesLines.lean) for the additive parametrization of each generated subloop.

The [pinned checker](../../lean/README.md) rebuilt and replayed three modules with 27 named declarations. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py ReesAnswer)
python3 -B results/diassociative-van-rees/verify.py
~~~

The Python check uses only the standard library. Among the 29,646 unordered generating pairs, including repetitions, it finds one trivial subloop, 121 subloops of order three and 1,210 of order nine. It checks every triple in every such subloop and both translation tests on all 29,403 unordered pairs of distinct labels.
