# Natural conjugacy of equivariant maps

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Decision procedure](MATCHING.md) · [Class counts](TYPES.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Look at the image of an equivariant map $a$ and the arrows $y\mapsto a(y)$ inside it. Label each image point $y$ by the subgroups that fix at least one point of $a^{-1}(y)$. Two maps are naturally conjugate exactly when an equivariant bijection of their images preserves both the arrows and the labels. This works for every group action, including actions on infinite sets.

This gives a nonabelian extension of the classification in [Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier, §4.4, Theorems 4.27–4.29](https://run.unl.pt/server/api/core/bitstreams/bf832e57-a364-476a-883e-344af72902c1/content#page=38), *Journal of Algebra* 705 (2026), 276–353. The question is [Problem 7.4, p. 347](https://run.unl.pt/server/api/core/bitstreams/bf832e57-a364-476a-883e-344af72902c1/content#page=72), also [arXiv:2301.04252v3, p. 50](https://arxiv.org/pdf/2301.04252v3#page=50). As in that section the action is on the left and composition is right to left.

* [Classification and extension](PROOF.md) gives the image theorem, a witness count and an isomorphism test on trimmed systems for finite groups acting on finite sets. Incoming stabilizers at a given point must be compared inside that point's stabilizer. A dihedral example on eleven points shows why conjugacy in the whole group loses information.
* [Decision and realization](MATCHING.md) gives a polynomial algorithm on explicit finite action tables and a separate class enumeration using the possible trims.
* [One orbit type](TYPES.md) counts the classes by ordinary generating functions. The only group parameter required there is the class number of the equivariant automorphism group of one orbit.

## Relation to earlier work

For any transformation subsemigroup the criterion by two ambient witnesses inverse on the images is already in [Shah and Parray, Corollary 3.6, p. 62](https://as.yazd.ac.ir/article_2724_047788c8b2df53db06fa3b98e077b8ec.pdf#page=6), [DOI](https://doi.org/10.22034/as.2022.2724). The present test removes the ambient extensions from that criterion. The finite trim also recovers the original abelian cycle labels.

[Action tables](../action-tables/) give a related route to computing the relation via partial inner maps. They treat [Problem 7.7 of a separate paper](https://arxiv.org/pdf/2605.00041v1#page=24), whose object is the entire monoid of partial maps, with domains and multiplication. Here the object is the equivalence relation on individual endomorphisms.

## Verification

[GSetFibers.classify](../../lean/GSetFibers.lean) proves the image criterion in both directions, including the extension of a map on the image to an equivariant map on the whole set. The action laws state precisely how the identity, products and inverses act. Lean allows a label to be any set of group elements. This gives the same test because a point fixed by a set is fixed by the subgroup it generates.

The finite trim, the recovery of the abelian cycle labels, the algorithm and the counting results have written proofs. After [setting up Lean](../../lean/README.md), run `(cd lean && lake env python3 -B check.py GSetFibers)` from the repository root.

[The finite checker](verify.py) uses only the Python standard library. Run either command in this directory.

~~~sh
python3 -B verify.py
python3 -OB verify.py
~~~

Across six actions it compares the matching test and the exact witness formula with all four equations on every ordered pair of endomorphisms. There are 28,220 pairs, 1,428 related pairs and 71,336 ordered witnesses. The two maps in the dihedral example have no witnesses. This test uses the full fibre labels. Class totals come from the direct relation. The trim enumeration and generating functions have separate written proofs.
