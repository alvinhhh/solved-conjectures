# A comb-word model for A347855

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/CombAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

[Oshima, Otsuki and Murakami, §5](https://arxiv.org/pdf/2612.38078v1#page=20) ask for an explanation on their trees or an alternative model exhibiting $3^n\mid a_n$ when $3\nmid n$. Here $a_n$ is [A347855](https://oeis.org/A347855).

**An alternative model works for every $n$.** Its words have position-dependent alphabets determined by two lists of insertion slots. If $3\nmid n$, the first $n$ letters are ternary and can be shifted cyclically and independently. Each orbit contains exactly $3^n$ words.

The [written bijection](PROOF.md#4-extracting-the-permutation) identifies the words with selected colored linear extensions of a comb. In that description the shifts simply recolor the $n$ parents. For $n=2$ there are 21 eligible uncolored extensions and each admits nine colorings.

The claim concerns the alternative in §5. The alphabets depend on $n$. An action on the authors' leaf-pointed trees and the broader question about size-independent local rules remain separate.

## Earlier results

The authors give the counting formula in (30), the key spacing estimate in Lemma 23 and an arithmetic proof in Appendix A. They also explain the relation to [Blanco Gómez's proof of integrality for Bala's factorial ratios](https://doi.org/10.5281/zenodo.23426707). The arithmetic subcases have [earlier formal treatments](https://github.com/the-omega-institute/trureturing/blob/e73f4d773edf965b247f8d0cd083add858a9dca3/Problems/oeis-a347855-bala-aux-b-integrality.md). The contribution here is the combinatorial model and its rotations. A bounded search through 25 December 2026 located no earlier equivalent construction. Coverage of recent work is incomplete.

## Verification

[Lean setup](../../lean/README.md). From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py CombAnswer)
python3 -IB results/ternary-combs/verify.py
~~~

* [CombModel.alternative_model](../../lean/CombAnswer.lean) proves the cardinality in (30) with denominators cleared, the exact power of three in it, the size of the acting group, the action laws and trivial stabilizers for every eligible $n$. [CombWords](../../lean/CombWords.lean) defines the words and [CombArrange](../../lean/CombArrange.lean) verifies the sorting argument.
* The conversion of the source's gamma ratio to (30) is taken from the paper. The separate interpretation as colored linear extensions, including the permutation extraction and its inverse, is given in writing.
* The checker compares counts through $n=60$, checks both directions exhaustively through $n=2$ and runs 732 sample round trips. It also checks every pair of radices up to 24, performs 108 parent rotations and tests six negative controls.
