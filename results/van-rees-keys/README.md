# Changing a column can change the isotopy class

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/KeyAnswer.lean) · [Table checks](verify.py)

**✅ Fully Lean verified · Unrefereed**

[Kinyon and Wanless, Theorem 11 and Problem 5](https://arxiv.org/pdf/1103.0054v2#page=12) associate a Steiner quasigroup to each column of a van Rees loop. They ask whether two choices of column always give isomorphic quasigroups, or at least isotopic ones.

**Both answers are no.** On a loop of order 81, the columns $(0,0,0,0)$ and $(1,0,0,0)$ give quasigroups that remain different even when one may permute rows, columns and symbols independently.

The classification for this loop is exact. Keys $K,L$ give isomorphic systems if and only if they give isotopic systems, which happens precisely when their first entries are both zero or both nonzero.

| First entry of the key | Number of keys | Is the Steiner quasigroup van Rees? |
|---|---:|---|
| Zero | 27 | Yes |
| Nonzero | 54 | No |

The proof changes coordinates so that only the first entry $a$ of the key occurs in the multiplication. The obstruction is $a$ times a first-coordinate difference times the square of a planar determinant.

## Relation to earlier work

This uses the column convention in the [2014 revision](https://arxiv.org/abs/1103.0054v2) of [*Loops with exponent three in all isotopes*](https://doi.org/10.1142/S0218196715500356). The paper's order-27 examples do not separate keys. [Wanless's data](https://users.monash.edu.au/~iwanless/data/loops/) also include an order-81 Steiner quasigroup concerning a separate identity of Marczak.

[Yufeng Liu](https://doi.org/10.5281/zenodo.25437599) had already answered Problem 6 negatively. His work suggested looking for a two-step central extension. His [order-81 loop](https://hexagonmath.org/pdf/2612.04659v1#page=3) has a different product, and [page 5](https://hexagonmath.org/pdf/2612.04659v1#page=5) leaves the isomorphism question open for that example. The [comparison](PROOF.md#comparison-with-lius-loop) gives explicit permutations identifying all 81 of Liu's column systems. The counterexample here concerns Problem 5. The general order conjecture and the least order of a counterexample to Problem 5 remain separate questions.

## Verification

[VanReesKey.problem_five](../../lean/KeyAnswer.lean) checks the order and loop laws, both cube parenthesizations in every loop isotope, the two divisions, the Steiner laws for every key and the explicit failure of isomorphism and isotopy. The same module proves `classification` and `class_sizes`. [KeyClasses](../../lean/KeyClasses.lean) establishes the determinant formula. [KeyComparison](../../lean/KeyComparison.lean) checks the divisions and all the isomorphisms for Liu's formula.

The [pinned checker](../../lean/README.md) rebuilt and replayed eight modules with 79 named declarations. Only `propext`, `Classical.choice` and `Quot.sound` were used. Run from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py KeyComparison)
python3 -B results/van-rees-keys/verify.py
~~~

The standard-library Python checker computes both products by their coordinate formulas. It inverts the rows and columns independently, checks every column table against the proposed permutations, and verifies the braid calculation on all triples for each of the three reduced operations.
