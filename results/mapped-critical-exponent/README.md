# How much can an injective morphism increase repetitions?

[Catalogue](../../README.md) · [Written proof](PROOF.md) · [Lean theorem](../../lean/WordAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

For a right-infinite word $w$, its asymptotic critical exponent $A(w)$ measures the largest repetitions that persist at arbitrarily large lengths. Fix a source alphabet of size $n\ge2$ and a finite target alphabet with at least two letters. Write $F(n)$ for the supremum of $A(h(w))/A(w)$ over all $w$ of finite asymptotic critical exponent and all injective morphisms $h$ of the free monoid.

**Answer to [Open problem 2](https://arxiv.org/pdf/2506.04091v2#page=25).** The exact supremum is

$$
F(n)=2n-2\qquad(n\ge2).
$$

The binary case was already implicit in the source. This determines the value for every larger alphabet and proves the authors’ linear-growth conjecture. It sharpens the [earlier bounds in this repository](https://github.com/alvinhhh/solved-conjectures/blob/6eebea1813478e8cc32c86b315921a57b1f9275d/results/mapped-critical-exponent/PROOF.md). The construction approaches the supremum.

**Key idea.** A long repetition gives many tilings of the same window. Compare the greatest output ray with the greatest ray starting at a tile boundary. If all $n$ tile types are needed at once, these two maxima force periodicity. For the matching construction, a prefix code makes repetitions much more expensive in the source at just one phase of the encoding.

## Source and novelty

Eva Foster, Aleksi Saarela and Aleksi Vanhatalo, [*Mapped Exponent and Asymptotic Critical Exponent of Words*](https://doi.org/10.1007/978-3-032-01475-7_17), DLT 2025. The locator and theorem numbers refer to [arXiv v2](https://arxiv.org/pdf/2506.04091v2), §§1.1, 3.2 and 4. Theorems 3.11 and 3.13 give a quadratic upper bound and a lower bound of $n/2$ for even $n$, the latter with input exponent exactly one. Theorems 3.19 and 3.22 already imply $F(2)=2$.

For related bounds on disjoint factorizations see [Donoso, Durand, Maass and Petite, Theorem 3.1](https://arxiv.org/pdf/2003.06328#page=10), citing Karhumäki and Maňuch. The proof here handles overlapping boundary sets with bounded multiplicity and rules out periodic rays throughout a compact family. The written proof of the lower bound uses [Cassaigne’s binary word, Theorem 2.4](https://www.numdam.org/article/ITA_2008__42_4_701_0.pdf#page=4).

**Novelty review, 11 December 2026.** Searches before and after the argument covered both arXiv versions, the [publication record](https://crossmark.crossref.org/dialog/?doi=10.1007%2F978-3-032-01475-7_17), author pages, indexed citations, GitHub, MathOverflow, Math Stack Exchange, Zenodo and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). Queries included the title and identifier, “mapped asymptotic critical exponent”, “injective morphisms”, “alphabet size”, “linear bound”, “2n−2”, “disjoint interpretations”, “aperiodic factorizations” and “recognizability”. [Saarela’s finite-word bounds](https://arxiv.org/abs/2503.00960) and [Dvořáková and Pelantová’s results on rich sequences](https://arxiv.org/abs/2509.06104) concern different quantities. The renewed search targeted the exact constant as well as linear growth. We found no independent resolution of the general exact value. The search used the full preprints and conference metadata. Recent or unindexed work may be missing.

## Lean proof

[`WordSupremum.open_problem_two`](../../lean/WordAnswer.lean) proves that the set of ratios is nonempty, that $2n-2$ is its least upper bound and that its supremum is $2n-2$. Both alphabets are arbitrary finite nonunary types. There is no assumption about the existence of a suitable source word.

[WordExponent](../../lean/WordExponent.lean) relates rational powers to matched factors. [WordFinite](../../lean/WordFinite.lean) uses the extended real limsup before restricting the domain to words of finite exponent. [WordMorphism](../../lean/WordMorphism.lean) takes the supremum over injective morphisms for each fixed word. [WordSupremum](../../lean/WordSupremum.lean) then combines the bounds in the order of the original question.

For the upper bound, [WordUpper](../../lean/WordUpper.lean) works with finite windows. Once long matches at small shifts are excluded, the two maxima force the same short-period contradiction used in the compactness argument. [WordRealBound](../../lean/WordRealBound.lean) deduces $A(h(w))\le(n-1)(\lfloor A(w)\rfloor+1)$.

For the lower bound, the formal proof constructs its own gap labels. Put $d=n-1$, fix a large integer $K$, and set the code parameter $T=32K^3$. In stage $j$ starting after $E$ source letters, take $N=KE+j+1$ sparse cells and $KN$ dense cells per copy. Their gap bases are $16K^3$ and $2K$, each increased by $2K(j\bmod 2)$. Add the [label](../../lean/WordLabels.lean) of the local cell index to the base. The labels force a long match inside a chunk to occur at a large shift. Stage parity separates adjacent stages, and the growth of $N$ separates more distant ones.

[WordMain](../../lean/WordMain.lean) proves the source estimate $A(w)\le 1+16(3(4d+5))^2/K$. The [output estimate](../../lean/WordOutput.lean) gives $A(h(w))\ge 2d-(3d+1)/(dK)$. Taking arbitrarily large $K$ proves the lower bound. [WordRelabel](../../lean/WordRelabel.lean) transports the construction to the given alphabets. The separate Cassaigne-based estimate in the written proof is outside the formal verification scope.

The checker rebuilds all 28 modules for this result, audits the named declarations and replays the proofs in the kernel. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Use the [pinned Lean 4.35.0 setup](../../lean/README.md) and Python 3.10 or later. From the repository root run

```sh
(cd lean && lake env python3 -B check.py WordAnswer)
python3 -B results/mapped-critical-exponent/verify.py
python3 -B results/mapped-critical-exponent/disjoint.py
python3 -B results/mapped-critical-exponent/overlapping.py
```

[Decoding and marker checks](verify.py) cover 300 inputs and 11,712 markers, including changes of phase and joins between stages. Two additional tests exercise the maxima argument on circular binary examples with [disjoint cuts](disjoint.py) and [overlapping cuts](overlapping.py). They examine 1,285,677 and 571,783 cases respectively. These are finite diagnostics. The proof of the infinite statement uses no enumeration.

AI systems derived the proofs, wrote the Lean formalization and independently checked the arguments against the source.
