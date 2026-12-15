# Farthest Matroid Basis admits a deterministic PTAS

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

[Proof](PROOF.md) · [Source, §1.4](https://arxiv.org/pdf/2611.27934#page=9) · [Formal endpoint](../../lean/FarAnswer.lean) · [Exact tests](verify.py)

Mayank Goswami, Vasilis Livanos, Pasin Manurangsi, Arturo Merino, GiBeom Park and Adarsh Srinivasan ask in *The Power of Sampling for Finding Far-Apart Bases in Matroids* (2026) whether Farthest Matroid Basis has a polynomial-time approximation scheme.

**Yes.** Given any matroid by independence oracle and a nonempty list of bases, find a basis maximizing its minimum distance from the list. The distance is half the size of the symmetric difference. For every fixed $0<\varepsilon<1$, the algorithm attains at least $1-\varepsilon$ times the optimum, deterministically, in polynomial time. The accuracy can be supplied as the integer $b=\lceil1/\varepsilon\rceil$. The polynomial degree depends on $b$. The sharper running times suggested after Corollary 6.1 remain open here.

## Why branch on several edits at once?

Work relative to a nearest input basis to a guessed optimum. While some edits must have high total weight, a short prefix of the weight ordering contains a whole batch of optimal edits. The number of choices is exponential in the number of edits fixed by that branch. If no such step is needed, average a sequence of bases so every unforced edit has small marginal probability. Two separate products per input, one for additions and one for deletions, control the loss when rounding. A linear term protects distance from the anchor.

Goswami et al. prove a randomized scheme for large diameter and a general randomized quasi-polynomial scheme in Theorem 4.16. A [farthest-string PTAS](https://doi.org/10.1023/A:1019545003953) was already known to Deng, Li and Wang. That problem allows an independent choice of a symbol at each position. Here the constraints can be those of any matroid. The proof uses classical [weighted matroid intersection](https://doi.org/10.1016/0196-6774(81)90032-8) and the merge operation from [swap rounding](https://arxiv.org/abs/0909.4348). Searches through 15 December 2026 for the paper, farthest bases, related approximation schemes and string problems in papers, research deposits and public repositories found no general matroid PTAS. The search is incomplete.

## What Lean checks

* [FarPrefix](../../lean/FarPrefix.lean) bounds the number of batch choices and proves that a heavy edit set contains an enumerated nonempty batch.
* [FarSpread](../../lean/FarSpread.lean) bounds each edit count over light rounds by a discrete doubling argument. Take $2u=q$ and use $\lceil\lg(2n)\rceil$ for its $L$.
* [FarDistance](../../lean/FarDistance.lean) proves the distance identity, the forced overlap bound and the resulting simultaneous guarantee.
* [FarAnswer](../../lean/FarAnswer.lean) proves `FarBasis.rounded`. Given the shared forced edits, nearest anchor and final potential bound, every input distance $d$ satisfies $bd+R\ge bR$. Its integer test clears the denominator using $2z^H$ with $H$ at least the largest threshold.

The matroid oracle routines, search assembly, fractional potential estimates, exchange rounding and running-time analysis are proved in writing. The finite checks exercise the lemmas on sorted weights, light rounds, uniform and binary matroids, including loops and parallel elements. They are supplemental.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/farthest-matroid-basis/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py FarAnswer
```
