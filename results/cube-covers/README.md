# Co-chordal covers of Hamming distance graphs

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/CubeAnswer.lean) · [Small case](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

[Selvaraja, §5.5](https://arxiv.org/html/2611.20820v1#S5.SS5) asks whether any integers $r\ge2$ and $n\ge r+3$ give equality in the lower bound $2^r$ for the co-chordal cover number of the graph joining binary strings at distance greater than $r$. A cover may overlap, and a piece is co-chordal when its complement is chordal.

**No. Every such cover needs at least $2^r+1$ pieces.** Even in dimension $r+3$, a cover with $2^r$ pieces would force every piece to use exactly one antipodal edge in each face of dimension $r+1$. Counting the longer diagonals restricts the possible patterns in the layers of dimension $r+2$ to two types. Those types cannot fit together across layers. In particular the five-dimensional example at $r=2$ needs at least five pieces. The exact minimum remains undetermined here.

## Related work

[Theorem 4.6](https://arxiv.org/html/2611.20820v1#S4.Thmtheorem6) establishes equality one dimension below the range in question. The induced matching lower bound, the coding construction in §5.5 and the [result on the theta invariant](https://github.com/rpinho/math-certificates/blob/main/conjectures/2611-20820-conj59-36/PROOF.md) concern different steps in the comparison. The last result makes strictness at the cover step especially relevant. A search through 29 December 2026 UTC for the source, its citations, chordality of cube powers and related cover results located no earlier resolution. Priority remains provisional.

## Verification

[`CubeLayer.strict_cover`](../../lean/CubeAnswer.lean) starts with an arbitrary [cover](../../lean/CubeCover.lean). Each piece has a perfect elimination order in its complement, the characterization in §2.4 of the source. Pieces may share edges. Lean [restricts the cover](../../lean/CubeRestrict.lean) to dimension $r+3$ and [counts the face diagonals](../../lean/CubeFaces.lean). It then derives both layer patterns and all the incidence conditions used in [the final contradiction](../../lean/CubeLayerCount.lean).

The [finite check](verify.py) independently tests compatibility in dimension five. It finds 240 unordered covers of a four-dimensional layer, with ten possible sets of marks. The general proof uses no enumeration.

Run from the repository root with Python 3.10 or later and the [pinned Lean environment](../../lean/README.md).

~~~sh
python3 -IB results/cube-covers/verify.py
(cd lean && lake env python3 -B check.py CubeAnswer CubeLayerTests)
~~~
