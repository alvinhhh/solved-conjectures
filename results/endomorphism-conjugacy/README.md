# Conjugacy in endomorphism monoids of independence algebras

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Factor swaps](INTERPOLATION.md) · [Matrices](MATRIX.md) · [Lean scope](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

For an endomorphism $a$ of a nonempty independence algebra $A$, retain its image as a subalgebra, together with the restricted action of $a$. This **image system** suffices for several conjugacies. A single factor swap uses an intermediate quotient, and a sequence of swaps can be studied through two maps and a positive integer lag. All maps act on the right except in the explicit discussion of opposite multiplication.

In particular, two linear operators are c-conjugate exactly when each image, equipped with its restricted operator, embeds linearly into the other in a way that intertwines the actions. This works over any field and in any dimension. The proof extends maps from a basis of the image and chooses preimages for the remaining basis vectors.

## Questions and answers

* [Araújo, Konieczny and Malheiro, Problems 8.4–8.5, pp. 39–40](https://arxiv.org/pdf/1301.1568v3#page=39) ask for c-conjugacy at finite and infinite dimension. [The image theorem](PROOF.md) gives a mutual homomorphism test for all independence algebras. If there is exactly one constant the maps must reflect it. In vector spaces this says **mutual embeddings of the image modules over $F[t]$**. See [arbitrary linear maps](MODULES.md) for cardinal invariants for direct sums of torsion cyclics and [ordinal ranks](ORDINAL.md) for the locally finite case in countable dimension over any field.
* [Araújo, Kinyon, Konieczny and Malheiro, Problem 6.6, p. 32](https://arxiv.org/pdf/1503.00915v2#page=32) additionally asks for primary and trace conjugacy. [One swap](QUOTIENT.md) compares a quotient of the first algebra to a subalgebra of the second, with their induced actions. [Trace](STABLE.md) compares the stable systems on the original domain of group-bound elements.
* [Araújo et al., Problems 7.11–7.12, p. 51](https://arxiv.org/pdf/2301.04252v3#page=51), also [*Journal of Algebra* 705 (2026), p. 349](https://run.unl.pt/server/api/core/bitstreams/bf832e57-a364-476a-883e-344af72902c1/content#page=74), ask for finite-dimensional characterizations. [Finite matrices](MATRIX.md) gives a table, the exact positive distance and a separate test for conjugation by permutations of the underlying set. For general finite-rank independence algebras use the following guide.

| Relation | Data to compare |
| --- | --- |
| Left and Otto | [Morphisms of image systems](PROOF.md) in one and both directions |
| c | [Isomorphism of admissible cores](PROOF.md) |
| Natural | [Isomorphism of image systems](PROOF.md) |
| Unit | [Image isomorphism with independent lifts](QUOTIENT.md) |
| Single primary step | [Congruence and invariant subalgebra](QUOTIENT.md) |
| Primary closure, shift and trace | [Isomorphism of stable systems](STABLE.md) |
| Linear in the sense of (1.12) | [Stable systems and power ranks](STABLE.md) |
| External permutation | [Stable orbits decorated by rooted trees](STABLE.md) |

The inverse-semigroup relation (1.7) only applies when the monoid is inverse, in which case it coincides with natural conjugacy by [Proposition 2.14](https://arxiv.org/pdf/2301.04252v3). A finite-rank algebra may have infinitely many points. The tests characterize the relations and do not promise a finite algorithm for every infinite presentation or a canonical form for arbitrary modules.

## Length and prescribed maps

The [interpolation theorem](INTERPOLATION.md) proves $\sim_p^*=\sim_w$ at all ranks, without a group-bound hypothesis. For a related pair, if $\lambda$ is the least positive shift lag and $d$ the least positive primary length, then
$$
              \lambda\le d\le \lambda+\lfloor\lambda/2\rfloor.
$$
At infinite rank every lag pair is realized with its prescribed composites at that length. [Convexity](CONVEXITY.md) proves the same for linear and affine models at finite rank, including nontrivial named subspaces and translation spaces. [Free action models](ORBITS.md) with any fixed group and constant set realize the entire finite interval for each lag in all sufficiently large finite ranks.

## Relation to earlier work

[Shah and Parray, Theorem 3.5 and Corollary 3.6](https://as.yazd.ac.ir/article_2724_047788c8b2df53db06fa3b98e077b8ec.pdf) already give an ambient image-inverse witness criterion for natural conjugacy in transformation semigroups. Here an abstract isomorphism between the two image systems lifts to those witnesses by basis extension. The related [endomorphism-domain construction](https://github.com/alvinhhh/solved-conjectures/tree/main/results/endomorphism-domains) concerns partial inner automorphisms. The [transformation lag construction](https://github.com/alvinhhh/solved-conjectures/blob/84c8577c8146a03a45e3f3931014cfdfa642159f/results/transformation-lags/LAG.md) already includes the linear stage test. The convexity argument proves that its dimension bound is automatic. The matrix discussion credits the classical factor-swap and stable-part theorems.

There is also an application to [*Matrix theory for independence algebras*, Theorem 3.3 and Problem 9.4](https://doi.org/10.1016/j.laa.2022.02.021). For each matrix monoid identified there with endomorphisms under ordinary right-to-left composition, transport the tests to that algebra, reversing multiplication. For c-conjugacy this means using the [opposite test](PROOF.md), which for a nontrivial monoid with zero and finite rank requires isomorphic image systems. Without zero use the two-way Otto test. The one-way intertwiner test reverses direction. The other two-sided internal tests are unchanged, by interchanging the relevant arrows, or using the inverse for units. This concerns the represented monoids and uses no infinite-dimensional matrix representation.

## Verification

[Lean](../../lean/EndoConjugacy.lean) proves the left, Otto, c and natural conjugacy criteria from the basis extension property. The [formal statement](FORMAL.md) explains that hypothesis and the two-sided zero convention. The further results on quotients, shift equivalence, prescribed maps and classification have written proofs.

After [setting up Lean](../../lean/README.md), run `(cd lean && lake env python3 -B check.py EndoConjugacy)` from the repository root.

### Finite checks

In this directory run `python3 -IB verify.py` and `python3 -IB verify_paths.py` with Python 3.10 or newer. They use the standard library and explicit checks that remain active under optimization.

The first program checks eight small models, including a free action with two moving named constants and an affine plane with a prescribed translation. It compares image and stable criteria with finite monoid equations for 11,001 ordered pairs. For 47,751 witnesses of lags one through three it compares predicted feasibility with directly composed ladders. The second checks an obstruction for fixed composites on seven free orbits, and 3,582 ordered pairs of nilpotent partitions through size ten. Its distance comparison uses the classical one-step adjacency on partitions. These finite checks do not establish the infinite cases.
