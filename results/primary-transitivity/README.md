# Which permutation groups preserve transitivity of primary conjugacy?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/PrimaryAnswer.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

[Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier, Problem 7.2](https://arxiv.org/pdf/2301.04252v3#page=50)
asks which permutation groups $G$ on a finite set $X$ have the property
that primary conjugacy in $\langle G,t\rangle$ is transitive for **every**
self-map $t$. Use the single product reversal of (1.5) on p. 3.

**Answer.** The trivial group in every degree, and the full symmetric
group in degrees at most three. In particular, every nonidentity
permutation on four or more points gives a rank-three obstruction.
The [proof](PROOF.md) uses two product reversals and the fact that
a neighbor of a constant must have constant square.

## Background

[Kudryavtseva and Mazorchuk, Theorem 10](https://publi.math.unideb.hu/paper/1148/download/10_5486_PMD_2007_3354.pdf#page=8)
classify the transitive closure on full transformations by cyclic type.
For transitivity under hypotheses on the semigroup, see
[Kudryavtseva, Corollary 4](https://arxiv.org/pdf/math/0605698#page=7),
[Araújo et al., Theorem 4.15](https://arxiv.org/pdf/1503.00915#page=18),
[Borralho, Theorem 1.1](https://arxiv.org/pdf/1911.07296), and
[Borralho and Kinyon, Corollary 11](https://arxiv.org/pdf/1911.05157#page=4).
Here the quantifier over all adjoined transformations is essential.
For example, adjoining only permutations gives groups, where the
relation is always transitive.

The numbering and the definition refer to [arXiv version 3](https://arxiv.org/abs/2301.04252).
The article appeared in the [Journal of Algebra 705 (2026), 276–353](https://doi.org/10.1016/j.jalgebra.2026.04.053).
We found no earlier classification with this quantifier in the sources checked.

## Formal proof

[`PrimaryTrans.classification`](../../lean/PrimaryAnswer.lean) proves the
equivalence without assuming $X$ finite. The size condition says that four
pairwise distinct points cannot be chosen. In particular, on an infinite set
only the trivial group works.

The [definitions](../../lean/PrimaryClosure.lean) use a predicate on maps
closed under composition, containing the identity and containing a two-sided
inverse for each member. A word is built from such a map or the adjoined
transformation by repeated multiplication. Both factors in each reversal
must be words. [Four points](../../lean/PrimaryFour.lean) suffice for the
obstruction. On three points the proof separates
[the full group](../../lean/PrimaryTriPos.lean) from
[proper nontrivial groups](../../lean/PrimaryTriNeg.lean).

From the `lean` directory run `lake env python3 check.py PrimaryAnswer`.
The import brings in all nine modules. The finite computations below are
independent examples.

## Finite checks

Run `python3 -IB verify.py` with Python 3.10 or newer.
The [checker](verify.py) computes every generated monoid and the
entire reversal graph for all 172 group and transformation pairs
through degree three. Exactly 30 pairs fail transitivity. In degrees
four through six it checks the rank drop along 91,392 ordered
completions on 14,832 pairs of a permutation and a moved three-set.
The argument in arbitrary degree is in the written proof.
