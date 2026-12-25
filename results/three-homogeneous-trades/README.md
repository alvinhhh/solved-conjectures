# Three-homogeneous Latin trades of every binary rank

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/CavAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Cavenagh’s conjecture and both constituent trades · Unrefereed · 25 December 2026 UTC**

[Cavenagh, CMUC 47 (2006), p. 338](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0602/caven.pdf#page=2) asks whether for each $n\ge2$ a minimal 3-homogeneous Latin trade occurs in the addition table of $(\mathbb Z/2)^n$ but cannot occur in rank $n-1$.

**Yes.** Both disjoint mates separately have least binary rank exactly $n$. At rank two the trade uses 12 cells. In every higher rank it uses $3(2^n-1)$ cells and meets every nonzero row, column and symbol. The key is to make the row and column symbol sets at a cell intersect in just two symbols. That forces the mate even on a hypothetical smaller trade.

## Relation to earlier work

The [2004 paper](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0402/cavenagh.pdf) contains rank-two and rank-three examples in the introduction and Example 13. Its [Theorem 45](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0402/cavenagh.pdf#page=18) gives an infinite family in even ranks. Section 8 leaves the least embedding rank of that family open. [Cavenagh and Falcón, Theorem 4.1 and Example 4.2](https://arxiv.org/pdf/2308.14987v1) give a multiplicative construction with a Mersenne prime. It yields $q$-homogeneous trades in rank $q$, including a 21-cell example for $q=3$.

The abstract family is covered by [Cavenagh's classification](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0602/caven.pdf#page=4). The construction here supplies a binary labelling of the prescribed least rank at every dimension from two onward. The field existence fact is a case of [Cohen's theorem](https://www.sciencedirect.com/science/article/pii/0012365X90902154), also discussed by [Cohen and Prešern](https://researchportal.hw.ac.uk/en/publications/primitive-finite-field-elements-with-prescribed-trace/). Both proofs here derive the needed case directly.

## Formal scope

[BinaryTrade.answer](../../lean/CavAnswer.lean) requires only $n\ge2$. It gives two mates, three uses of every active label in each class, minimality of both mates, separate embeddings and a cardinality obstruction for every smaller binary rank. [Minimal](../../lean/CavBase.lean) quantifies over every nonempty subshape with any proposed disjoint mate. Its total functions outside the indicated cells do not constrain the entries on the cells.

[The closure argument](../../lean/CavClosure.lean) applies to both cases. [Rank two](../../lean/CavTwo.lean) uses four explicit labels. [Inversion symmetry](../../lean/CavSymmetry.lean) and [the additive quotient](../../lean/CavQuotient.lean) supply [the construction](../../lean/CavRows.lean) for the remaining ranks. The cyclic reindexing, surface interpretation, generation criterion for minimal representations, and cyclic order-seven example are written consequences. The last example explains why minimum binary rank need not minimize the order over all abelian groups.

## Verification

Run the [pinned checker](../../lean/README.md) and the finite check from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py CavAnswer)
python3 -IB results/three-homogeneous-trades/verify.py
~~~

Lean 4.35.0 checked and replayed eight modules and 46 named declarations. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. The finite check covers ranks two through ten, including exhaustive subtrade searches at ranks two and three. It also tests what happens when the row multiplier need not generate the multiplicative group.
