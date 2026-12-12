# The frequency of bland and tasty gluings

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Definitions](../../lean/Glue.lean) · [General theorem](../../lean/GlueGeneral.lean)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

How often does gluing two fixed numerical semigroups give a bland semigroup? The answer depends on their largest length gaps and, in one case, just four extreme generators.

Fix additive submonoids $A,B$ of $\mathbb N_0$. Count each ordered pair of positive non-atoms $x\in A$, $y\in B$ with $\gcd(x,y)=1$ and $x,y<N$ once. Its gluing is $yA+xB$. Assume that there is at least one such pair. Factorization lengths use the minimal positive generators. A monoid with a positive largest successive length gap $q$ is **bland** if its length density equals $1/q$, and **tasty** if it is greater.

Write $a,b$ for the smallest and largest atoms of $A$, and $c,d$ for those of $B$. Let $D$ be the greater of their two maximum gaps, using zero for an empty gap set. Set $H(t)=t/2$ for $0\le t\le1$, and $H(t)=1-1/(2t)$ above 1.

| Condition | Limiting bland fraction |
|---|---|
| $D=0$ | $1$ |
| $D>0$ and a factor with maximum gap $D$ is bland | $H(d/a)-H(c/b)$ |
| $D>0$ and no such factor is bland | $0$ |

The tasty fraction is the complement. For example, for $A=\langle4,6\rangle$ and $B=\langle10,15\rangle$ the bland fraction is $H(15/4)-H(10/6)=1/6$. Dividing the generators by their common divisors and then counting in a new square would instead give $1/3$. The proof keeps the original cutoff.

## Question and related work

Cole Brower, Scott Chapman, Travis Kulhanek, Joseph McDonough, Christopher O’Neill, Vody Pavlyuk and Vadim Ponomarenko, [*Length density and numerical semigroups*](https://doi.org/10.1007/978-3-031-10796-2_3), *Combinatorial and Additive Number Theory V* (2022), 79–98. See the [opening of §5, p. 14](https://arxiv.org/pdf/2110.10618#page=14), and [Theorem 5.7, p. 17](https://vadim.sdsu.edu/bckmopp.pdf#page=17).

The question is open-ended. Theorem 5.7 computes the tasty proportion for a two-generated semigroup glued to itself. Its proof counts parameter pairs in half a square by symmetry. We extend the square-cutoff proportion to two arbitrary fixed factors and count presentations. Counting distinct output monoids can give a different statistic. If no valid pair exists, as when both monoids contain only even numbers, the proportion is undefined.

The main step is to recognize blandness using one set of lengths with all gaps maximal. For large gluing parameters this condition can be read from the two factors and the lengths at the single gluing degree $xy$. Outside two strips of bounded width, the latter test reduces to $cx\le by$ and $ay\le dx$. Standard normalization of additive monoids and counting primitive points with divisibility restrictions are background results. See [Fernández and Fernández, Theorem 3.4](https://arxiv.org/pdf/1310.3802#page=9) for the underlying density. Here the proof bounds the error relative to the exact number of eligible lattice points, avoiding evaluation of the density constant.

On 11 December 2026 (Pacific time), searches checked the article, citations, author publication lists, arXiv, OpenAlex, Crossref, DataCite, public problem lists, GitHub and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). Terms included *length density*, *tasty*, *bland*, *gluing*, *proportion*, *delta set* and *numerical monoid*. [Cisto, García-Sánchez and Llena](https://arxiv.org/abs/2311.06901) cite the density definition in a different setting. We found no earlier general formula for this proportion. The search cannot establish priority.

## Verification

The [cofinite theorem](../../lean/GlueFrequency.lean) proves both limits for arbitrary cofinite factors. [The general theorem](../../lean/GlueGeneral.lean) removes the cofiniteness restriction. Its only hypothesis is existence of one admissible pair. It uses the original extreme atoms and the [intrinsic infimum of length densities](../../lean/GlueDensity.lean). The proof includes [normalization](../../lean/GlueScaling.lean), [transport of the classification](../../lean/GlueScaleRegion.lean) and [primitive counts on the original grid](../../lean/ScaledWedge.lean).

Lean 4.35.0 checks the 19 modules, including `Gluing.gluing_frequency_all`. The lemma `Gluing.valid_count_positive` verifies eventual positivity of the denominator. The proofs use only the standard Lean axioms propext, Classical.choice and Quot.sound. The numerical illustration is provided for interpretation.

With the [pinned Lean environment](../../lean/README.md), run from the catalogue root

    (cd lean && lake env python3 -B check.py GlueGeneral)

AI systems developed the proof, formalized it and independently checked the counting convention and the results against the source.
