# How much can an injective morphism increase repetitions?

[Catalogue](../../README.md) · [Complete proof](PROOF.md) · [Exact checks](verify.py)

**⬜ Written proof without Lean · Unrefereed · 11 December 2026**

For a right-infinite word $w$, its asymptotic critical exponent $A(w)$ measures the largest repetitions that persist at arbitrarily large lengths. Fix a source alphabet of size $n\ge2$ and a finite target alphabet with at least two letters. Write $F(n)$ for the supremum of $A(h(w))/A(w)$ over all $w$ of finite asymptotic critical exponent and all injective morphisms $h$ of the free monoid.

**Answer to [Open problem 2](https://arxiv.org/pdf/2506.04091v2#page=25).** The exact supremum is

$$
F(n)=2n-2\qquad(n\ge2).
$$

The binary case was already implicit in the source. This determines the value for every larger alphabet and proves the authors’ linear-growth conjecture. It sharpens the [earlier bounds in this repository](https://github.com/alvinhhh/solved-conjectures/blob/6eebea1813478e8cc32c86b315921a57b1f9275d/results/mapped-critical-exponent/PROOF.md). The construction approaches the supremum.

**Key idea.** A long repetition gives many tilings of the same window. Compare the greatest output ray with the greatest ray starting at a tile boundary. If all $n$ tile types are needed at once, these two maxima force periodicity. For the matching construction, a prefix code makes repetitions much more expensive in the source at just one phase of the encoding.

## Source and novelty

Eva Foster, Aleksi Saarela and Aleksi Vanhatalo, [*Mapped Exponent and Asymptotic Critical Exponent of Words*](https://doi.org/10.1007/978-3-032-01475-7_17), DLT 2025. The locator and theorem numbers refer to [arXiv v2](https://arxiv.org/pdf/2506.04091v2), §§1.1, 3.2 and 4. Theorems 3.11 and 3.13 give a quadratic upper bound and a lower bound of $n/2$ for even $n$, the latter with input exponent exactly one. Theorems 3.19 and 3.22 already imply $F(2)=2$.

For related bounds on disjoint factorizations see [Donoso, Durand, Maass and Petite, Theorem 3.1](https://arxiv.org/pdf/2003.06328#page=10), citing Karhumäki and Maňuch. The proof here handles overlapping boundary sets with bounded multiplicity and rules out periodic rays throughout a compact family. The lower bound uses [Cassaigne’s binary word, Theorem 2.4](https://www.numdam.org/article/ITA_2008__42_4_701_0.pdf#page=4).

**Novelty review, 11 December 2026.** Searches before and after the argument covered both arXiv versions, the [publication record](https://crossmark.crossref.org/dialog/?doi=10.1007%2F978-3-032-01475-7_17), author pages, indexed citations, GitHub, MathOverflow, Math Stack Exchange, Zenodo and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Queries included the title and identifier, “mapped asymptotic critical exponent”, “injective morphisms”, “alphabet size”, “linear bound”, “2n−2”, “disjoint interpretations”, “aperiodic factorizations” and “recognizability”. [Saarela’s finite-word bounds](https://arxiv.org/abs/2503.00960) and [Dvořáková and Pelantová’s results on rich sequences](https://arxiv.org/abs/2509.06104) concern different quantities. The renewed search targeted the exact constant as well as linear growth. We found no independent resolution of the general exact value. The search used the full preprints and conference metadata. Recent or unindexed work may be missing.

## Reproduction

From the repository root, run with Python 3.10 or later and the standard library.

```sh
python3 -B results/mapped-critical-exponent/verify.py
python3 -B results/mapped-critical-exponent/disjoint.py
python3 -B results/mapped-critical-exponent/overlapping.py
```

[Decoding and marker checks](verify.py) cover 300 inputs and 11,712 markers, including changes of phase and joins between stages. Two additional tests exercise the maxima argument on circular binary examples with [disjoint cuts](disjoint.py) and [overlapping cuts](overlapping.py). They examine 1,285,677 and 571,783 cases respectively. These are finite diagnostics. The proof of the infinite statement uses no enumeration.

AI systems derived and independently checked the arguments. The verification label applies to the written proof. No Lean verification is claimed here.
