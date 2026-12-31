# The sharp coefficient for products along cevians

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/CevianProducts.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

**Conjectures 1–4 are false as stated.** In a triangle with side squares
$16,5,5$, a single strictly interior point gives a sum of $707/100$
against an upper bound of $7$. The four statements share this special
case, so we count the disproof once.

**What survives.** The sharp coefficient uniform in the positive weights
is $2/(4^n+1)$ for every positive integer $n$. At $n=1$ this replaces
$1/3$ by $2/5$. For $n\ge2$ the conjectured coefficient suffices.
The [sharp bound](SHARP.md) also determines the supremum for each fixed
triple of weights. The two extremal limits come from an equilateral
triangle and a flattening isosceles triangle.

## Source and scope

Shanpeng Zeng, Hongliang Fei and Xuezhi Yang,
[*Tracing the Origins and Generalizations of a Class of Moving Point Inequalities*](https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/view/56),
19(1), March 2026, pp. 42–52, published online 30 November 2025.
See [§4, p. 51](https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/download/56/43/212#page=10)
and the definitions on pp. 43 and 47. The $A_1,B_1,C_1$ are intersections
with the opposite sides. These conjectures allow obtuse triangles.

We found no prior answer or equivalent sharp formula in the sources
checked. For the related 2019 article by Fei and Zeng we could check
only the [issue listing](https://m.fx361.com/bk/sxtb/201912.html).

## What is verified

[CevianProducts.counterexample](../../lean/CevianProducts.lean) proves
all four negations. It checks strict interiority, side order, the open
segments defining the intersections, Euclidean lengths, products and
the failed inequality. Run `lake env python3 check.py CevianProducts`
from `lean`. The independent [rational check](verify.py) solves the line
intersections from the input coordinates. Run `python3 -IB verify.py` here.

The additional optimality and higher-power results in [SHARP.md](SHARP.md)
have written proofs.
