# Liu’s inequality for cubes of medians

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Prior work](PRIOR.md) · [Lean theorems](../../lean/LiuTriangle.lean)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

Jian Liu, [*Two inequalities involving circumradius, inradius and medians of an acute triangle*](https://doi.org/10.28919/aia/8232), *Advances in Inequalities and Applications* (2023), article 1, [Conjecture 5, equation (4.5), p. 21](https://scik.org/aia/article/2023-1/aia-2023-1.pdf#page=21).

For every acute triangle the sum of the cubes of the median lengths is **strictly less** than
$(\sqrt 2+5\sqrt 5)/(8+8\sqrt 2)$ times the sum of the cubes of the side lengths.
The same bound holds weakly for every nonobtuse triangle, with equality exactly for right isosceles triangles. The paper calls the domain acute while identifying a right triangle as the equality case. These two results address both statements separately.

**Key idea.** After scaling the squared sides to sum to four, subtract the tangent at one. The three remainders are nonnegative. The largest side alone supplies the entire missing constant, and equality forces the other two sides to be equal.

## Formal statements

[LiuTriangle.lean](../../lean/LiuTriangle.lean) works with three pairwise distinct points in an arbitrary real inner product space. It therefore applies in particular to the Euclidean plane.

- `Liu.acute_triangle` assumes all three angles are strictly below $\pi/2$. It compares the cubes of actual vertex-to-midpoint distances with those of the opposite sides.
- `Liu.nonobtuse_triangle` permits all three angles up to $\pi/2$. It gives the weak bound and an equivalence for equality, naming each possible right vertex and its pair of equal incident sides.
- `Liu.vertices` gives the inner product form. `Liu.median_distance` proves Apollonius’ formula by the parallelogram law.
- `Liu.best_acute` proves optimality among constants valid on all acute **side triples** by continuity at the right isosceles shape.

[LiuMedians.lean](../../lean/LiuMedians.lean) proves the underlying real inequalities `Liu.conjecture5` and `Liu.acute`. The side hypotheses require positivity and each squared side to be at most, respectively strictly less than, the sum of the other two squares. Positive lengths meeting the weak hypotheses already satisfy the strict triangle inequalities since $b^2+c^2<(b+c)^2$ and cyclically. The law of cosines gives the angle interpretation. No obtuse or collapsed triangles are claimed.

## Verification

With Git, elan and Python 3.10 or later installed, run from the repository root

```sh
cd lean
lake exe cache get
lake env python3 -B check.py LiuTriangle
```

The manifest pins mathlib and its dependencies for Lean 4.35.0. The checker rebuilds both local modules from source with `-j1 -DwarningAsError=true`, checks seven registered declarations for unexpected axioms and replays the freshly compiled modules in the Lean kernel. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

AI systems developed and formalized the argument and independently checked the geometric statement and equality cases.
