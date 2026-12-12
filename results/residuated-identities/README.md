# The unique smallest witness for two residuated-lattice identities

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ResiduatedAnswer.lean) · [Finite check](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Answer

In [*Some decompositions of filters in residuated lattices* (2019), p. 217](https://www.anstuocmath.ro/mathematics/anale2019vol1/10_Piciu%20D.%2C%20Dan%20C.%2C%20Chirtes%20F.pdf#page=7), Dana Piciu, Christina Theresia Dan and Florentina Chirteș ask for a counterexample to the converse of their Theorem 3. In a bounded commutative integral residuated lattice put $r=x\to y$ and $s=y\to x$. They require $rs=r\wedge s$ at every pair, with
$$
x\wedge y\ne x(s\to r)\vee y(r\to s)
$$
at some pair.

**Six elements suffice, and every smallest solution is isomorphic to the same known algebra.** Take $0<a,b<c<d<1$ with $a,b$ incomparable. Make $1$ the unit, put $d^2=d$, and set every other product of proper elements to zero. Both residuals at $a,b$ equal $d$. Their product equals their meet, but the combined identity would require $0=c$.

The proof of minimality and uniqueness uses no search. At any failing pair in a lattice of at most six elements, the join of its two residuals must lie strictly between the join of the pair and the unit. That forces the order and all operations. A more general construction works over any bounded lattice, with failure precisely at incomparable pairs.

## Earlier work

The algebra appears as $R^{6,2}_{1,5}$ in [Galatos and Jipsen, *Residuated Lattices of Size Up to 6* (2017), p. 18](https://math.chapman.edu/~jipsen/preprints/RLlist3.pdf#page=18), first diagram in the third row. Their labels $c,d,b,a$ correspond to $a,b,c,d$ here. The idempotent coatom and its zero product with the element immediately below it determine all proper products by monotonicity. The same table appears in [DIV_MTL, model 11](https://github.com/rvasilero/DIV_MTL/blob/278f04ad4da8697bada1a4fe7707c91a65cc1d40/out/models-6.ndjson#L11), associated with [Flaut, Piciu and Vasile (2025)](https://doi.org/10.3390/math13223697).

The construction over arbitrary bounded lattices specializes [Galatos and Ugolini, *Gluing Residuated Lattices*, Lemma 2.6, pp. 629–630](https://doi.org/10.1007/s11083-023-09626-w). In their notation adjoin a unit to the base $M$, take the old products on $M$ to be zero, and use $\sigma(x)=0$ and $\gamma(x)=\max M$ on $M$, both fixing the unit. The lemma adds the idempotent coatom. Our proof verifies the operations directly.

The contribution here is to apply these algebras to the [2019 question](https://doi.org/10.2478/auom-2019-0011), prove an exact comparability criterion in the family and classify the minimum witnesses. Searches through 12 December 2026 UTC covered the paper and citing records, related work on $\alpha\gamma$-algebras, prelinearity, divisibility and gluing, preprints, forums, finite catalogues and public repositories. We found no earlier explicit answer or corresponding uniqueness theorem. Citation indexing and early database access were incomplete. Historical priority remains unconfirmed.

## Verification

[`PiciuDanChirtes.classification`](../../lean/ResiduatedAnswer.lean) combines the following results.

- [`Residuated`](../../lean/Residuated.lean) gives the full laws, finite tables and existence theorem. The numeric labels $0,1,2,3,4,5$ denote $0,a,b,c,d,1$ respectively.
- [`ResiduatedMinimum`](../../lean/ResiduatedMinimum.lean) produces six distinct elements from any counterexample.
- [`ResiduatedUnique`](../../lean/ResiduatedUnique.lean) proves uniqueness assuming just a bijection with `Fin 6`. The isomorphism preserves and reflects order and preserves both bounds and all four operations.
- [`ResiduatedFamily`](../../lean/ResiduatedFamily.lean) gives the extension and the equivalence of the combined identity at a pair with comparability of its members.

With the [pinned Lean setup](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py ResiduatedAnswer)
python3 -B results/residuated-identities/verify.py
```

The optional Python check enumerates sizes one through six. Every finite partial order has a linear extension. Label along it, with bottom first and top last. The script tries every subset of forward comparisons among interior points, enforcing transitivity and requiring all binary meets and joins. Products are bounded by the meet, have unit top and are symmetric. Each row preserves binary joins by adjunction. The script tries every row meeting these necessary conditions, checks associativity, reconstructs the greatest multipliers and verifies adjunction on all triples. It then tests the identities on all pairs.

At size six this gives 39 labelled orders, 158 algebras, 115 satisfying the product law, and a single witness with the two ordered failures $(a,b)$ and $(b,a)$. Different linear extensions can duplicate isomorphic structures. The Lean classification is independent of the enumeration.

AI systems identified the application, developed and formalized the proofs and checked them against the original question.
