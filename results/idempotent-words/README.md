# A parity test for idempotent words

[Catalogue](../../README.md) · [Proof](PROOF.md) · [All powers](POWERS.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

When does writing the same word twice give the same element?
In the Temperley–Lieb monoid with a free circle generator, one
coefficient of a binary determinant gives the answer.

[Louis H. Kauffman, §2, p. 4](https://arxiv.org/pdf/2609.34282v2#page=4)
asks for an algebraic characterization in the presentation.
[Paper 158, §10, second question](https://rstation.ai/problems/math/papers/158)
asks for a test on the generator word.

## The test

Move all circle factors $\delta$ to the front. If there is even
one, the word fails. Otherwise write $i_1,\ldots,i_m$ for the
subscripts of the remaining letters $U_i$ on $n$ strands. Allow
$n\ge 1$ and $1\le i_j<n$, including an empty word.

1. For each position $j$, mark the **earlier** positions $h$ with
   $|i_j-i_h|=1$. Use these bits as row $j$ of an $m$ by $m$
   matrix $A$.
2. Compute the nullity $d$ of $A$ over $\mathbb F_2$.
3. The word is idempotent if and only if the coefficient of $t^d$
   in $\det(A+tA^{\mathsf T})$ is one modulo two.

Equivalently, count permutations that send every position to one
with an adjacent subscript and move exactly $d$ positions to the
right. An odd count passes. For $U_1 U_2$ only the swap qualifies.
For $U_1 U_2 U_3 U_4$ the two forced swaps move too many positions
to the right. The [proof](PROOF.md) gives a cubic elimination
algorithm that avoids enumeration.

[All powers](POWERS.md) explains how to extract the through-rank
and stored circle count for every exponent from the original word.
Here the polynomial matrix is supplemented by the strand count
and the partition of the positions into equal subscripts. Those
classes matter even on four strands. The words $U_1 U_2 U_1$ and
$U_1 U_2 U_3$ have the same matrix but give different ranks on
squaring. The method also tests idempotence after erasing circles
and gives the first stabilization time in that quotient.

## Relation to previous work

The contribution here is the positional coefficient test and
the extraction of both power profiles from a single list of
occurrences. Several earlier results give other routes to
recognition or supply ingredients.

* [Borisavljević, Došen and Petrić](https://arxiv.org/abs/math/0008187)
  give normal forms and the word problem. [Dolinka et al.,
  Corollaries 3.5–3.6](https://arxiv.org/abs/1507.04838) characterize
  idempotents using diagram data. [Green, Theorems 3.2.3 and
  3.4.1 and §4.2](https://arxiv.org/abs/math/0304483) computes loop
  counts by heap-boundary nullity. That method applies separately
  to every repeated word.
* [East, Johnson and Kambites, Lemma 3.10 and Theorems 3.11
  and 4.1](https://arxiv.org/abs/2605.04630) develop diagram
  representations by compatible colorings, including the
  contribution from floating components. [Arias et al.,
  Proposition 3.13 and Corollary 4.3](https://arxiv.org/abs/2204.03581)
  give related tests for idempotent linear relations.
* The general background on pencils and powers of relations
  includes [Gernandt et al.](https://arxiv.org/abs/2203.08296)
  and [Berger et al.](https://arxiv.org/abs/2209.14234).
  The polynomial reduction uses the predictable-degree property
  of reduced bases, as in [Forney](https://doi.org/10.1137/0313029).
  The degrees in the second list come from a module with an
  extra constraint at $t=1$. Ordinary kernel degrees can give a
  wrong answer.
* [Joint profiles](../kauffman-conjugacy/PROFILES.md) describes
  possible sequence shapes and their realization. The present
  formulas compute the parameters for a given generator word.

A search on 31 December 2026 covering those works, citing papers,
preprints, public problem lists and repositories found no earlier
statement of this coefficient test or the joint parameter
extraction. Priority remains open to correction.

## Verification

* [WordChains](../../lean/WordChains.lean) proves the equivalence
  between successive boundary updates and chains of increment
  vectors, with an arbitrary final predicate, assuming the
  one-step compatibility identity and zero conditions.
* [WordObstruction](../../lean/WordObstruction.lean) proves the
  equivalence between equality of the two counts and absence of
  a nonzero extendible first vector. Its theorem
  `WordObstruction.freeIdempotenceIff` uses complete lists without
  duplicates, the two cardinality formulas and monotone pair
  and circle bounds to include the scalar test.
* [WordProfile](../../lean/WordProfile.lean) proves the arithmetic
  of the two lists, including first stabilization and the tests
  at powers one and two, assuming the profile formulas.

The written proof supplies the presentation and diagram
correspondence, the coloring formulas, the linear algebra of the
determinant, the polynomial basis calculation and their application
to the monoid. No finite search is needed for the proof.

From the repository root run

```sh
(cd lean && lake env python3 -B check.py WordObstruction WordChains WordProfile)
python3 -B results/idempotent-words/verify.py
```

The [supplementary checker](verify.py) compares polynomial
calculations against direct multiplication of planar pairings,
including the removed circles. It also counts admissible
permutations modulo two on short words.
