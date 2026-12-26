# Co-chordal covers of Hamming distance graphs

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/CubeLayerCount.lean) · [Small case](verify.py)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

[Selvaraja, §5.5](https://arxiv.org/html/2611.20820v1#S5.SS5) asks whether any integers $r\ge2$ and $n\ge r+3$ give equality in the lower bound $2^r$ for the co-chordal cover number of the graph joining binary strings at distance greater than $r$. A cover may overlap, and a piece is co-chordal when its complement is chordal.

**No.** Even in dimension $r+3$, a cover with $2^r$ pieces would force every piece to use exactly one antipodal edge in each face of dimension $r+1$. Counting the longer diagonals restricts the possible patterns in the layers of dimension $r+2$ to two types. Those types cannot fit together across layers. In particular the five-dimensional example at $r=2$ needs at least five pieces. The exact minimum remains undetermined here.

## Related work

[Theorem 4.6](https://arxiv.org/html/2611.20820v1#S4.Thmtheorem6) establishes equality one dimension below the range in question. The induced matching lower bound, the coding construction in §5.5 and the [result on the theta invariant](https://github.com/rpinho/math-certificates/blob/main/conjectures/2611-20820-conj59-36/PROOF.md) concern different steps in the comparison. The last result makes strictness at the cover step especially relevant. A search through 26 December 2026 UTC for the source, its citations, chordality of cube powers and related cover results located no earlier resolution. Priority remains provisional.

## Verification

[CubeLayer.no_configuration](../../lean/CubeLayerCount.lean) proves the layer obstruction for every dimension $n\ge5$. It takes the two layer shapes, the specified pairs of marks for each color, uniqueness of the color at each directed incidence, uniqueness of the unordered edge of each color in a face, and the forcing rule at marks. The edge relation supplied by a putative extremal cover is symmetric. Lean derives the degree bounds, counts marks to obtain a fully marked vertex, and proves the final contradiction. The [special cases](../../lean/CubeLayerTests.lean) include dimension five and a dimension-four example for the uncolored conditions alone.

The reduction to dimension $r+3$, the graph-theoretic counts and the proof that a hypothetical extremal cover supplies the stated layer data are written arguments. The [independent finite check](verify.py) uses the counts and center condition to enumerate the possible four-dimensional layers and test their compatibility in dimension five. It finds 240 unordered layer covers with ten possible mark sets. The general proof needs no enumeration.

Run from the repository root with Python 3.10 or later and the [pinned Lean environment](../../lean/README.md).

~~~sh
python3 -IB results/cube-covers/verify.py
(cd lean && lake env python3 -B check.py CubeLayerTests)
~~~
