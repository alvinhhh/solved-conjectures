# Weighted distances in the medial triangle

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/MedialAnswer.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

**Conjecture 5 holds.** Put $a=BC\ge b=CA\ge c=AB$ and $d=(b+c)/2$.
For every $P$ inside the triangle joining the three side midpoints,
all positive weights and every integer $n\ge1$,

$$
x\,PA^n+y\,PB^n+z\,PC^n<\max(x,y)d^n+\max(y,z)a^n.
$$

The proof uses only the three midpoint distance tables, a bound on the
sum of the distances, and two chords of a convex function. It works on
the closed medial triangle for every real exponent at least one.

[The exact region](REGION.md) is larger. Among points inside the original
triangle, the inequality holds for all positive weights at any fixed
real power $p\ge2$ exactly when $PA\le d$. Including the linear case
requires one more test, $PA+PB+PC<d+a$.

## Source

Shanpeng Zeng, Hongliang Fei and Xuezhi Yang,
[*Tracing the Origins and Generalizations of a Class of Moving Point Inequalities*](https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/view/56),
19(1), March 2026, pp. 42–52, online 30 November 2025.
Use the display labeled [Conjecture 5, printed p. 51](https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/download/56/43/212#page=10).

The paper credits Fei with the linear case as Inequality J.
The [2019 weighted power bounds](https://www.fx361.com/page/2019/0709/17500318.shtml)
apply throughout the original triangle and have a different right side.
We found no earlier proof of the stated medial bound for all powers.

## Verification

[MedialTriangle.weighted_bound](../../lean/MedialAnswer.lean) proves
the full conjecture for interior points and positive integer powers.
It combines [midpoint geometry](../../lean/MedialTriangle.lean)
and [the power and weight estimates](../../lean/MedialPowers.lean).
From `lean` run `lake env python3 check.py MedialAnswer`. The extension
to the boundary, real powers and the exact regions have written proofs.

Run `python3 -IB verify.py` in this directory for [independent examples](verify.py).
For integer sides up to 32 and powers one through six, the script checks
all seven nonempty subsets of vertices with indicator weights at each
midpoint. It uses integer squares for the one radical in each row and
also verifies a point in a 3–4–5 triangle separating the two regions.
