# When is the partial inner automorphism monoid Clifford, a semilattice or a chain?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/InnerClasses.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

For an arbitrary semigroup $S$, the answers depend on natural conjugacy and the sets $D(a)=\{x: ax=x=xa\}$.

* **Clifford** holds exactly when naturally conjugate elements belong to the same sets $D(a)$.
* **Semilattice with identity** holds exactly when naturally conjugate elements are equal.
* **Chain** holds exactly when naturally conjugate elements are equal and the sets $D(a)$ are nested.

For each class **with zero**, also require that a finite intersection of the $D(a)$ equal the intersection of them all. This is automatic for finite $S$. For the integers under minimum the associated monoid is a chain with identity and has no zero.

## Source and scope

João Araújo, Wolfram Bentz, Michael Kinyon, Janusz Konieczny, António Malheiro and Valentin Mercier pose [Problem 7.13 on p. 25](https://arxiv.org/pdf/2605.00041v1#page=25) of [*The Inverse Monoid of Partial Inner Automorphisms of a Semigroup*](https://doi.org/10.1016/j.jalgebra.2026.04.059). The problem leaves the target class open. This result handles all three explicitly named examples. It uses the authors' [description of natural conjugacy and the generator domains](https://arxiv.org/pdf/2605.00041v1#page=3), the [definition of the monoid](https://arxiv.org/pdf/2605.00041v1#page=5) and the central-idempotent characterization of Clifford monoids.

The paper treats several special semigroups, as does the [SCOPE description for completely zero-simple semigroups](https://github.com/SCOPE-Science/SCOPE2026/blob/213b68b61c092f4355816dd0f2f5120641e70332/2026/11/08/the-partial-inner-automorphism-monoid-of-every-completely-zero-s--b82db1836ccf/RESULT.md). A bounded search through 15 December 2026 did not locate these tests for arbitrary semigroups. Priority is unconfirmed.

## Verification

[InnerLocal.problem_7_13](../../lean/InnerClasses.lean) proves all three equivalences including the zero requirement. [InnerLocal](../../lean/InnerLocal.lean) works with graphs of partial bijections on $S$. A formal identity permits either multiplier to be absent even when $S$ has no identity. If $S$ already has an identity, the extra symbol duplicates its action. [InnerZero](../../lean/InnerZero.lean) proves the finite intersection criterion. [InnerCentral](../../lean/InnerCentral.lean) proves that preservation of the sets $D(a)$ controls every word in the generators and is equivalent to the Clifford condition.

Run the [pinned checker](../../lean/README.md) from the repository root.

```sh
(cd lean && lake env python3 -B check.py InnerClasses)
python3 -B results/inner-monoid-classes/verify.py
```

Lean 4.35.0 checked and replayed five modules and 35 named declarations. The only dependencies on axioms are subsets of `propext`, `Classical.choice` and `Quot.sound`. The Python check computes natural conjugacy from §2 equations (i)–(iv) and independently closes the partial maps under composition. It compares both calculations for all 122 labelled semigroups of orders one through three and six larger examples.
