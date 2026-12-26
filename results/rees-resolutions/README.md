# Resolving finite Rees matrix tables into transversals

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Cyclic exchanges](../../lean/ReesTrade.lean) · [Quotient lift](../../lean/ReesKernel.lean) · [Examples](verify.py)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

A transversal uses every row, column and product once. A resolution partitions all cells into transversals. [Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.4](https://arxiv.org/pdf/2608.25092v1#page=60) ask which finite Rees matrix semigroups have resolutions.

**One transversal suffices.** For $M(G,I,\Lambda,P)$ over a finite group, normalize the sandwich matrix to have a row and column of identities. A resolution exists precisely when at least one of the following holds.

* $G$ has odd order or its Sylow 2-subgroups are noncyclic.
* $|I|\,|\Lambda|$ is even.
* Some normalized matrix entry has even order.

[Theorem 5.1 of the source paper](https://arxiv.org/pdf/2608.25092v1#page=13) gives these conditions for one transversal. The new implication constructs a resolution whenever the conditions hold. The resulting resolution need not contain a prescribed transversal.

## Construction

Delete the two indices that pass straight through to the product. Split the smaller array into parts with prescribed row, column and symbol counts. Two factorizations of regular bipartite multigraphs restore the missing indices, and shifts of those indices partition the full table.

The difficult case has both index sizes odd and a group with no complete mapping. In a cyclic quotient of 2-power order, pair the initial colors and exchange two matchings in each pair. The exchanges preserve both margins and correct the excess of even or odd symbols. A resolution then lifts through the odd kernel.

The [proof](PROOF.md) also shows that an arbitrary finite semigroup has a resolution exactly when it is simple and has a complete mapping. This distinguishes the Rees matrix case from adjoining a new absorbing zero, which prevents a resolution for any nonempty original semigroup.

## Scope and antecedents

The group case is the classical correspondence between a complete mapping and an orthogonal mate of a group table. The [source paper, `4–5](https://arxiv.org/pdf/2608.25092v1#page=11) gives the group reduction, normalization and lifting of a single complete mapping. Related results include the [band parametrization](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/08/orthomorphism-fibers-and-cycle-spectra-of-finite-bands--522c8013084e/RESULT.md), which includes the rectangular-band shifts, and [counts of individual transversals for rectangular groups over $C_2$](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/08/exact-transversal-counts-for-rectangular-groups-over-c-2--6264cf1f154b/RESULT.md). The simplicity obstruction also follows from [Lemma 2.1 of *Orthogonal Semigroup Operations on Finite Sets*](https://doi.org/10.5281/zenodo.25131276). The Latin square of transversal labels here has no associativity requirement.

## Verification

[ReesLift](../../lean/ReesLift.lean) formalizes replacement of cells by resolvable blocks. [ReesKernel](../../lean/ReesKernel.lean) proves `ReesResolve.quotient_lift` for an arbitrary surjective group homomorphism, given a quotient resolution and a complete mapping on the kernel.

[ReesTrade](../../lean/ReesTrade.lean) proves both exchanges on the selected two-by-two subarray. `trade_exists` supplies the matchings, `trade_balance` proves the symbol-count correction under the input multiset equations, and `trade_pair_disjoint` separates different color pairs. The global assembly, the two graph factorizations, the structural reduction and the final classification are written proofs.

The [Python checker](verify.py) constructs eleven resolutions, including a noncommutative lift from $C_2$ to $S_3$. It verifies the three permutations for every transversal and exact coverage of every cell. Four deliberately invalid resolutions exercise the rejection tests.

From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py ReesKernel ReesTrade)
python3 -B results/rees-resolutions/verify.py
~~~
