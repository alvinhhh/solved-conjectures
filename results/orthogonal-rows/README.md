# No uniform row bound for orthogonal trades

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Prime avoidance](IDEALS.md) · [Tail probabilities](TAIL.md) · [Lean statement](../../lean/OrtAvoid.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unboundedness · Unrefereed · 29 December 2026 UTC**

**For every bound there are arbitrarily large primes at which every nontrivial orthogonality-preserving row permutation moves more rows than the bound.** The same prime works for every pair of distinct nonzero slopes.

This answers the question immediately after [Theorem 15 on p. 7 of Cavenagh, Donovan and Demirkale, *Orthogonal Trades in Complete Sets of MOLS*](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p15/pdf/#page=7) ([DOI](https://doi.org/10.37236/6338), [preprint after Theorem 4.4](https://arxiv.org/pdf/1607.04429v2#page=8)). They exhibit short trades for certain primes and give a logarithmic upper bound using slope two.

In the square of slope $a$ the symbol in cell $(r,c)$ is $ar+c$ modulo $p$. Two squares are orthogonal if the ordered pairs of symbols across their cells are all different. Permuting rows of the first square changes this pair to
$$
 (a\pi(r)+c,br+c).
$$
We can choose $a$, $b$ and the permutation after seeing $p$. Even with this freedom, the minimum number $\mu(p)$ of moved rows is unbounded.

## Why one prime rules out all the slopes

A trade on at most $B$ rows gives a small system of linear equations in their labels, with parameter $b/a$. Pinning one label to zero gives a determinant that must vanish. Over the reals a sum of squares forces all labels to agree, except at the two excluded slopes. Combining the determinants and removing these two factors gives a single integer polynomial with no real root.

There are arbitrarily large primes for which this polynomial has no root in the prime field. [The ideal-count proof](IDEALS.md) uses complex conjugation and linear growth of the number of ideals of bounded norm. It covers nonmonic polynomials and repeated roots.

## Scope

* [OrtAvoid](../../lean/OrtAvoid.lean) states the answer as `RowTrade.no_uniform_row_bound` directly in terms of the two symbols, including the distinct nonzero slopes and the moved-row count. It also proves the polynomial prime-avoidance lemma. [OrtPrime](../../lean/OrtPrime.lean) bounds the number of admissible slopes with small support at each sufficiently large prime for the normalized first square.
* The [written density argument](PROOF.md) shows that $\mu(p)>B$ has a positive rational natural density among primes for every fixed $B$. This argument uses Chebotarev. The [short cycles](TAIL.md) give the first three nontrivial tail probabilities $1/2$, $1/4$, $3/32$ at $B=3,4,5$ and convergence of every positive moment. These density and moment claims and the quantitative estimates for arbitrary cell trades and typical slopes are outside the Lean theorem.
* A whole-row permutation is a restricted kind of trade. The minimum here measures distance from a linear orthomorphism. Allowing two arbitrary orthomorphisms changes the question. The proof discusses the related constructions and bounds.

## Reproduction

From the repository root run `(cd lean && lake env python3 -B check.py OrtAvoid)` with the [pinned dependencies](../../lean/README.md).

Run `python3 -IB verify.py` and `python3 -IBO verify.py` from this directory with Python 3.10 or newer. The standard-library checker forms the small determinants, compares predictions with direct overlay tests for odd primes through 19 and checks both cycle constructions on finite examples. These tests do not decide the asymptotic statements.
