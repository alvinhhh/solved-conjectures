# Krotov’s affine factorizations in infinite spaces

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Formal statement](../../lean/AffineClassification.lean) · [Partition definition](../../lean/AffinePartition.lean)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Yes, for example in $\mathbb Q^3$.** For an infinite affine space $E$ over a field $K$ with $|K|>2$, a nontrivial factorization exists exactly when $\dim_K E\ge 3$. The [construction](PROOF.md#two-countable-examples) also gives an example in countably infinite dimension over $\mathbb F_3$.

**Finite existence remains unresolved here.** The dimension bound also applies to finite spaces. The sufficiency proof requires infinitely many points.

## Question

Denis S. Krotov, [*Projective tilings and full-rank perfect codes*, arXiv:2207.00105v2, §5, Problem 2, p. 10](https://arxiv.org/pdf/2207.00105v2#page=10), asks whether there are two sets $U,V$ of at least two points each such that the following pieces partition affine space.

* The two sets $U$ and $V$.
* For each $(a,b)\in U\times V$, the whole line through $a,b$ with those two points removed.

Problem 2 places no finiteness restriction on the space. The [preliminaries on p. 3](https://arxiv.org/pdf/2207.00105v2#page=3) discuss infinite spaces while emphasizing finite coding applications. Krotov reports that the particular sizes $5,13$ in $\mathbb F_7^3$ fail despite the point count. The theorem answers the existence question in the infinite setting. It makes no claim about full-rank projective factorizations in Problem 1. Over the two-element field every punctured line is empty, so we exclude that convention-dependent case.

## Earlier work

A. Beutelspacher and P. J. Cameron, [*Transfinite methods in geometry*](https://www.maths.tcd.ie/EMIS/journals/BBMS/Bulletin/bul943/CAMERON2.PDF#page=3), *Bull. Belg. Math. Soc.* **1** (1994), 337–347, use cardinal avoidance and transfinite completion in incidence geometry. See in particular Lemma 3.2 and the proof of Theorem 3.1. Here adding two points creates every join to the opposite class. The key step places those points on a line through a prescribed target while ruling out all new unwanted intersections. Searches through 12 December 2026 UTC covered both preprint versions, related work in incidence geometry and coding theory, citations, public proof repositories and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5). No earlier equivalent construction surfaced. Coverage is incomplete. The wording here follows the [accepted manuscript](https://arxiv.org/abs/2207.00105v2), whose discussion of infinite spaces is more explicit than in [v1](https://arxiv.org/abs/2207.00105v1). The full text of the [journal version](https://doi.org/10.1007/s10623-023-01256-y) was unavailable for comparison.

## Verification

AI systems developed the argument and its formalization.

After choosing an origin, [`AffineTiles.infinite_classification`](../../lean/AffineClassification.lean) treats an arbitrary module over a field, with `Infinite E` on the point set and cardinal rank for dimension. `AffineTiles.necessary_rank` drops the infinitude hypothesis. [`Factorization`](../../lean/AffinePartition.lean) asks for exactly one piece index at each point, with a separate index for every mixed pair. The proof uses classical choice. The two specific enumeration rules in the written examples illustrate the construction and are outside the formal statements.

From the repository root, use Git, elan and Python 3.10 or later.

```sh
cd lean
lake exe cache get
lake env python3 -B check.py AffineClassification
```

The [checker](../../lean/check.py) rebuilds seven modules with Lean 4.35.0 and the [locked dependencies](../../lean/lake-manifest.json), treats warnings as errors and replays each module in the kernel. It audits [19 named declarations](../../lean/proofs.json) against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`.
