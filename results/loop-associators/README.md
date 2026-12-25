# Two shorter tests for an abelian normal subloop

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/SVAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Two reductions and an eight-element obstruction · Unrefereed · 25 December 2026 UTC**

In condition (A3) of Stanovský and Vojtěchovský, either outer associativity identity can be dropped. Dropping both fails, even if the middle identity is kept. A commutative loop of order eight with a normal cyclic subloop of order four witnesses the failure.

## Question and prior work

The [arXiv version, pp. 10–11](https://arxiv.org/pdf/1509.05733v1#page=11) of *Abelian extensions and solvable loops* asks whether clause iii or v can be removed. The [Denver preprint](https://cs.du.edu/~mathfiles/preprints/nsm-math-preprint-1404.pdf) and [Vojtěchovský’s author copy](https://cs.du.edu/~petr/data/papers/abelian_extensions_and_solvable_loops.pdf#page=11) agree. A [different author manuscript, p. 10](https://www2.karlin.mff.cuni.cz/~stanovsk/math/solvable_loops.pdf#page=10) says that after removing iv the remaining identities are necessary. The exchange argument corrects that assertion. The exact wording in the [journal edition](https://doi.org/10.1007/s00025-014-0382-6) has not been verified.

The authors already derive iv from vi. Their proof of Theorem 4.1 also implicitly permits removal of v. Conjugation on the subloop gives a direct equivalence between iii and v in the presence of i and iv. This explains why the examples in the open remark, each of which separates iii from v, cannot meet i.

## Formal scope

[SVLoop](../../lean/SVLoop.lean) defines the loop laws, normality, the full identity stabilizer in the multiplication group and the six conditions. [SVEquiv](../../lean/SVEquiv.lean) proves the exchange for arbitrary loops. [SVWitness](../../lean/SVWitness.lean) checks the example, including arbitrary words in translations and inverse translations. [SVAnswer](../../lean/SVAnswer.lean) combines the two equivalences and the counterexample in `AssocTest.optimality`.

The inference from (A3) to abelianness in the ambient loop uses the paper's Theorem 4.1. The other three irredundance examples in the proof are written arguments with finite checks. Both points lie outside this Lean theorem.

## Verification

Run the [pinned checker](../../lean/README.md) from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py SVAnswer)
python3 -B results/loop-associators/verify.py
~~~

Lean 4.35.0 checked and replayed four modules and 23 named declarations. Their dependencies on axioms are subsets of `propext` and `Quot.sound`. The finite checker generates the multiplication groups of all four examples and tests every relevant tuple and inner mapping.
