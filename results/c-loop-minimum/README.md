# Minimum size of a C-loop with an associator of order n

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/CLoopSize.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Counterexample and even-order construction · Written proof of the sharp minimum · Unrefereed · 25 December 2026 UTC**

[Conjecture 5.13 of Kinyon, Phillips and Vojtěchovský](https://arxiv.org/pdf/math/0412390#page=13) proposes lower bounds of $4n$ for odd $n$ and $8n$ for even $n$. The even bound fails. **A nonflexible C-loop of order 30 has an associator of order 6.**

The [proof](PROOF.md) gives the exact minimum for every nontrivial associator order.

| Order $n$ | Minimum size | Minimum if nonflexibility is required |
| --- | ---: | ---: |
| Odd $n>1$ | $4n$ | $4n$ |
| $n=2,4$ | $5n$ | $8n$ |
| Even $n\ge6$ | $5n$ | $5n$ |

An associator outside the nucleus projects to a nontrivial associator in a Steiner loop. The smallest such quotient has ten elements. On a suitable central extension the associator squares to a generator of the cyclic kernel. This gives the factor five. For an associator inside the nucleus the only potential smaller example in even order is excluded by reducing a cyclic nucleus modulo two.

## Relation to earlier work

We follow the numbering and associator convention of the [preprint, pp. 12–13](https://arxiv.org/pdf/math/0412390#page=12) of the [2007 paper](https://doi.org/10.1142/S0219498807001990). The extension method, permissible local tables and order-ten Steiner loop are already in [Proposition 4.1 and Example 4.4](https://arxiv.org/pdf/math/0412390#page=7). That Steiner loop alone gives the literal $n=2$ exception. Our argument chooses the tables to control the lift of an associator and determines the exact minimum, including the nonflexible regime motivating Corollary 5.12. The odd upper bound is that corollary.

The nucleus facts are from [Phillips and Vojtěchovský](https://arxiv.org/pdf/math/0701711#page=4). Other work on the same problem list concerns [elementary abelian nuclei](https://doi.org/10.5281/zenodo.25446031) and [nonabelian nuclei](https://doi.org/10.5281/zenodo.23450274).

A targeted search found no previous determination of the general minimum. The construction uses the original extension method. The disproof depends on computing the order of an associator whose image in the Steiner quotient is nontrivial.

## Verification

[CLoopExtension](../../lean/CLoopExtension.lean) verifies the two small integer tables and proves the two-sided unit and inverse laws, bijectivity of both translations and the C-identity. [CLoopBound.family](../../lean/CLoopSize.lean) proves that for every $m\ge1$ the construction has size $10m$ and an associator of exact order $2m$. It also proves nonflexibility when $m>2$. The theorem `CLoopBound.counterexample` specializes this to $30<8\cdot6$. The universal lower bounds and the applications of earlier constructions are written proofs.

The [pinned checker](../../lean/README.md) rebuilt and replayed two modules with 19 named declarations. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. Run from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py CLoopSize)
python3 -IB results/c-loop-minimum/verify.py
~~~

The Python program constructs the plane from its coordinates, checks every triple in six extensions of sizes 10 through 60 and four Klein-group extensions, and tests all 512 binary tables with zero border for the reduction in the lower bound. The finite tests complement the general proofs.
