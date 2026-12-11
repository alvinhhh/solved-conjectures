# How much can an injective morphism increase repetitions?

[Catalogue](../../README.md) · [Complete proof](PROOF.md) · [Exact checks](verify.py)

**⬜ Written proof without Lean · Unrefereed · 11 December 2026**

For a right-infinite word $w$, its asymptotic critical exponent $A(w)$ measures the largest repetitions that persist at arbitrarily large lengths. Fix a source alphabet of size $n\ge2$ and a finite target alphabet with at least two letters. Write $F(n)$ for the supremum of $A(h(w))/A(w)$ over all $w$ of finite asymptotic critical exponent and all injective morphisms $h$ of the free monoid.

**Answer.** The conjectured growth is linear, with sharp leading coefficient two.

$$
2n-3\le F(n)\le 2n,\qquad \lim_{n\to\infty}\frac{F(n)}n=2.
$$

This resolves the growth conjecture following [Open problem 2](https://arxiv.org/pdf/2506.04091v2#page=25) in the asymptotic sense. The exact value for general $n\ge3$ remains open here. The estimates do not imply an exact affine formula.

**Key idea.** Look at the same short window in each copy of a long repetition. At one carefully chosen position, occurrences of the same source letter must have identical offsets. A large class of aligned starts then gives a repetition in the source. In the opposite direction, a variable-length code uses one shared filler letter to pack $2n-3$ copies into the image while keeping the source exponent arbitrarily close to one.

## Source and novelty

Eva Foster, Aleksi Saarela and Aleksi Vanhatalo, [*Mapped Exponent and Asymptotic Critical Exponent of Words*](https://doi.org/10.1007/978-3-032-01475-7_17), DLT 2025. The locator and theorem numbers refer to [arXiv v2](https://arxiv.org/pdf/2506.04091v2), §§1.1, 3.2 and 4. Theorems 3.11 and 3.13 give a quadratic upper bound and a lower bound of $n/2$ for even $n$, the latter with input exponent exactly one. Theorems 3.19 and 3.22 already imply $F(2)=2$.

The upper bound uses the classical [critical factorization and covering results, Lothaire, §§8.2–8.3](https://igm.univ-mlv.fr/~berstel/Mps/Travaux/A/1983-2CriticalFactLothaire.pdf). The lower bound uses [Cassaigne’s binary word, Theorem 2.4](https://www.numdam.org/article/ITA_2008__42_4_701_0.pdf). The proof explains how these inputs enter.

**Novelty review, 11 December 2026.** Searches before and after the argument covered both arXiv versions, the [publication record](https://crossmark.crossref.org/dialog/?doi=10.1007%2F978-3-032-01475-7_17), author pages, indexed citations, GitHub, MathOverflow, Math Stack Exchange, Zenodo and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Queries included the title and identifier, “mapped asymptotic critical exponent”, “injective morphisms”, “alphabet size”, “linear bound” and “disjoint interpretations”. [Saarela’s finite-word bounds](https://arxiv.org/abs/2503.00960) and [Dvořáková and Pelantová’s results on rich sequences](https://arxiv.org/abs/2509.06104) concern different quantities. No equivalent resolution surfaced. The search used the full preprints and conference metadata. Recent or unindexed work may be missing.

## Reproduction

From the repository root, run with Python 3.10 or later and the standard library.

```sh
python3 -B results/mapped-critical-exponent/verify.py
```

The expected output is `7112 stage identities and decoding checks passed`. These finite checks cover the construction in §2 of the proof. The estimates on infinite words use only the written argument.

AI systems derived and independently checked the argument. No part of the proof is claimed as machine-formalized here.
