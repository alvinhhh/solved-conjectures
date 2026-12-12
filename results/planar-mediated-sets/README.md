# Reznick’s planar mediated-set dichotomy

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/MedGreatest.lean) · [Examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## Question and answer

Take the three vertices $\Delta$ of a planar triangle with even integer coordinates. A finite set of lattice points containing the vertices is **mediated** if each nonvertex is the midpoint of two distinct even points of the set. The greatest such set is denoted by $\Delta^*$.

**There are only two possibilities.** The set $\Delta^*$ consists of the vertices and their three edge midpoints, or it contains every lattice point in the triangle. The two descriptions can coincide.

For example, the triangle with vertices $(0,0),(2,4),(4,2)$ has the interior lattice point $(2,2)$. The only even lattice points are that point and the vertices. No two distinct even points average to $(2,2)$, so the greatest mediated set consists of just six points.

The key step in the [proof](PROOF.md) is to translate a point with no midpoint representation to the origin. A triangle of least area around the origin then has centroid zero. Minimality forces all other eligible points onto three rays. Midpoints on one ray must use points on that ray, and the two extremes on each ray can only be the corresponding vertex.

## Statement and previous work

Bruce Reznick announced the dichotomy in [1989](https://doi.org/10.1007/BF01442738). Jacob Hartzer, Olivia Röhrig, Timo de Wolff and Oğuzhan Yürük describe the unfinished proof and state the question as [Conjecture 2.12, manuscript p. 6](https://arxiv.org/pdf/1910.00502v2#page=6) in [*Initial Steps in the Classification of Maximal Mediated Sets*](https://doi.org/10.1016/j.jsc.2020.07.013). They tested the conjecture through maximum 1-norm 150.

We follow their simplex vertex convention, made explicit in [the proof of Theorem 3.5](https://arxiv.org/pdf/1910.00502v2#page=9). Finiteness and containment in the lattice points of the hull give the same greatest set by the argument below. The [last section of the proof](PROOF.md#conventions-that-affect-the-statement) explains how allowing arbitrary infinite sets or adding protected generators inside a triangle changes the answer.

[Iliman and de Wolff, §5.3](https://doi.org/10.1186/s40687-016-0052-2) give conditions for the full-hull conclusion using toric ideals. In particular, having at least four boundary lattice points on the half-triangle suffices. The distinct-summand theorem of [Powers and Reznick, §5](https://arxiv.org/pdf/1909.11008v1#page=7) uses an additional dilation. [Blanco and Martínez-Antón, p. 25](https://link.springer.com/content/pdf/10.1007/s10957-026-03048-5.pdf#page=25) still discuss the planar case as a conjecture in 2026.

Searches through 12 December 2026 UTC covered article versions, citation indexes, related lattice and sum-of-squares results, and public proof repositories. We found no accessible complete proof of this general statement. The account of the 1989 announcement comes from Hartzer and coauthors. The original page and some related theses were unavailable for full-text inspection. We make no claim of priority.

## Verification

[Med.dichotomy](../../lean/MedGreatest.lean) gives a single greatest set for both definitions and proves the disjunction for any three even points, allowing repeated or collinear points. [MedSource](../../lean/MedSource.lean) uses the real convex hull and the integer lattice. [MedArea](../../lean/MedArea.lean), [MedRay](../../lean/MedRay.lean) and [MedRigidity](../../lean/MedRigidity.lean) contain the geometric argument. [MedFinite](../../lean/MedFinite.lean) proves containment for the finite definition.

[MedExtra](../../lean/MedExtra.lean) formalizes both qualifications. `four_generator_example` proves that adding a fourth protected point can leave the triangular hull unchanged yet make both bounds strict. `four_generator_greatest` identifies the same greatest set for both definitions. `unrestricted_lattice` shows that dropping both restrictions allows the entire lattice.

With the [pinned Lean 4.35.0 environment](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py MedExtra)
python3 -B results/planar-mediated-sets/verify.py
```

The Lean check rebuilds and kernel-replays nine modules. Audited declarations use at most propositional extensionality, classical choice and quotient soundness. The Python check starts with all lattice points of the triangle and repeatedly deletes unsupported nonvertices until the set stabilizes. It checks all 2,148 noncollinear triples of the even grid $\{0,2,4,6,8\}^2$ and the extra-generator example. The proof is independent of this computation.

AI systems developed and formalized this proof and checked it against the source.
