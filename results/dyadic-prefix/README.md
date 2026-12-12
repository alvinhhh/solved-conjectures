# Initial means after permuting a dyadic prefix

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/DyadicAnswer.lean) · [Existence](../../lean/DyadicSorted.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Priority correction · 12 December 2026

Our [initial entry](https://github.com/alvinhhh/solved-conjectures/blob/024d176d2e1adcb222fcf3acbf062d39d49c071f/results/dyadic-prefix/README.md) missed [SCOPE’s proof](https://github.com/SCOPE-Science/SCOPE2026/blob/23961eb19f155030e6d50064867c7a68d2cf9ba4/2026/10/12/resolution-of-the-dyadic-permutation-quantization-conjecture--f62919d32f58/RESULT.md), dated 12 October 2026. It proves the full conjecture for $n\ge k+2$ and every permitted permutation. We withdraw the claim of a new resolution. This entry is excluded from the original count.

The same proof works at $n=k+1$. For $r\le n-3=k-2$, the first pair estimate in that proof gives $2^{2-k}/3$, now equal to the competitor bound. Another atom contributes strictly positive error, which still rules out a shared cell. We retain the formal proof and the supplementary results without a priority claim.

## Statement

Put mass $2^{-j}$ at each positive integer $j$, and permute the first $k-1$ masses arbitrarily, where $k\ge2$. Among sets of at most $n$ real numbers, minimize the expected squared distance to the nearest member.

**Answer.** Every optimum starts with $1,2,\ldots,n-3$ in increasing order whenever $n\ge k+1$. This proves [Conjecture 1.5, following Definition 1.2](https://arxiv.org/html/2305.02372v1) of Juan Gomez, Haily Martinez, Mrinal K. Roychowdhury, Alexis Salazar and Daniel J. Vallez in [*Quantization for a set of discrete distributions on the set of natural numbers*](https://arxiv.org/abs/2305.02372) (3 May 2023). They ask for $n\ge k+2$. Their Theorem 1.3 assumes the initial means and describes the last three.

## Key idea

Set $u=2^{-n}$. Among the first $n-2$ atoms the exponents remain distinct and at most $n-2$. Thus any two adjacent atoms there have masses at least $4u$ and $8u$ in some order. Assigning both to one representative would use at least $8u/3$, the entire error budget of an explicit competitor. The infinitely many remaining atoms force a strict loss.

A [written supplement](EXTENSION.md) shows that the uniform threshold cannot be lowered for any $k\ge5$. For arbitrary positive prefixes and $n\ge k+2$, it also gives an exact test for when all optimizers or some optimizer have the required initial means.

## Earlier work

Cabasag, Huq, Mendoza and Roychowdhury used the adjacent-pair bound and positive residual error for the ordinary dyadic law in [Lemma 4.2.3, 2020 version](https://arxiv.org/html/2008.03255v1), now [Lemma 4.13 in §4.10](https://arxiv.org/html/2008.03255v3). The distinct-exponent observation extends that argument to every permutation.

An [earlier formalization](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2305.02372/Papers/arxiv_2305_02372/MainTheorem.lean#L159) takes the general conjecture as a hypothesis. [MathDB 358282](https://mathdb.com/p/358282/the-initial-means-conjecture-for-discrete-geometric-distribu) records the same question and listed no solutions when checked. The SCOPE result linked above supplies the full permutation argument.

## Verification

[Reproduce the Lean checks](../../lean/README.md). The theorem `DyadicMeans.initial_means` uses the full infinite series of weighted nearest squared distances. Its ordered optimizer competes against all real tuples of length $n$, including repetitions, which also represent every smaller nonempty set. Index $i$ in Lean denotes atom $i+1$. The development proves normalization, convergence, the error bound and the forced singleton cells. The theorem `DyadicMeans.sorted_exists` proves existence for every strictly positive prefix with this tail.

From the Lean directory run `lake env python3 -B check.py DyadicAnswer DyadicSorted`. The two roots cover 10 modules and 38 audited declarations. From this result directory run

```sh
python3 -B verify.py
```

The exact checker covers all 873 permutations for $2\le k\le7$ at $n=k+1,k+2,k+4$, including all 4,519 minimizing partitions in the 2,619 instances. It also checks the reversed prefixes at $n=k$ for $5\le k\le9$. The [finite cutoff argument](PROOF.md) and the [supplement](EXTENSION.md) are written proofs outside the formal theorem. The theorem does not rely on enumeration.

AI systems developed and formalized the proof and performed independent checks.
