# Where a Catalan word descends

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Catalogue](../../README.md) · [Word bijections](PROOF.md) · [Dyck paths](PEAKS.md) · [Run lengths](CONTENT.md) · [Lean](../../lean/CatalanPaths.lean)

The word $001101$ ends in $1$ and drops once, at position $4$. Its Dyck path is
$$
U^4D^2\,UD\,UD^3.
$$
Two peaks have at least as many down-steps as up-steps. The other peak ends its ascent on the fourth up-step. Those two observations recover the last letter and the exact position of the descent.

[Baril, González and Ramírez, `4.7](https://jl.baril.u-bourgogne.fr/BGR.pdf#page=10) ask for a bijection explaining the relation between the two statistics. For every nonempty 120-avoiding Catalan word, the [map and its inverse](PEAKS.md) give a non-decreasing Dyck path whose semilength equals the word length. A final letter $k$ corresponds to **$k+1$ weakly symmetric peaks**. The shift is already necessary for the one-letter word $0$ and the path $UD$. Each other peak marks a descent, at the number of up-steps seen through its ascent.

[Baril, Kirgizov and Vajnovszki, `4](https://kirgizov.link/publications/bkv.pdf#page=15) also ask for three descent-preserving bijections. The [first-return construction](PROOF.md) pairs 101 with 120 and relates the counts at each letter to the same path. For 102 and 201, [moving complete alternating pairs](CONTENT.md) preserves even the ordered run lengths at each letter. The 001 and 012 map is an earlier composition bijection written in binary.

## Scope and credit

The equal counts were known. The path count also follows from [Elizalde, Flórez and Ramírez](https://doi.org/10.26493/1855-3974.2478.d1b). The rule for 102 and 201 [repairs a parity case](CONTENT.md#related-construction) in an auxiliary map of Baril, Mansour, Ramírez and Shattuck. The contributions here are the explicit correspondences, refinements and proofs. Priority is unconfirmed.

Lean checks the [three word equivalences](../../lean/CatalanMain.lean), [path bijection](../../lean/CatalanPaths.lean), [descent positions](../../lean/CatalanPeakPositions.lean), [level counts](../../lean/CatalanLevels.lean) and both joint counts. The sum obtained by forgetting content at the end of the run-length argument is a written corollary. See the [theorem list](PROOF.md#verification).

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -B results/catalan-words/verify.py
python3 -B results/catalan-words/peaks.py
cd lean
lake exe cache get
lake env python3 -B check.py CatalanPaths CatalanMain CatalanLevels CatalanPeakPositions CatalanPeakProduct CatalanCount
```
