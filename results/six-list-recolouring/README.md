# Logarithmic dependence on the gap for six-list recolouring

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ColourLogAnswer.lean) · [Checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

[Cranston, Wang and Yu, §5, page 18](https://arxiv.org/pdf/2612.08268v1#page=18) ask whether their exponential dependence on $1/\varepsilon$ for six-list recolouring can be made polynomial. **Logarithmic dependence suffices.**

Let $G$ be a finite simple graph with maximum average degree at most $15/4-\varepsilon$, where $\varepsilon>0$. Give each vertex a finite list of at least six colours. Any two proper list-colourings are joined by single-vertex recolourings with at most

$$
4488\left(5+\max\left(0,\left\lfloor5\log_{3/2}(1/\varepsilon)\right\rfloor\right)\right)
$$

changes at each vertex. When the maximum average degree is strictly below $15/4$, its gap is at least $1/(4n)$ for $n\ge1$ vertices. This gives diameter $O(n\log n)$ for arbitrary six-lists. The endpoint $15/4$ remains open here. [Zheng and Lu](https://arxiv.org/abs/2609.32688) already give the latter asymptotic bound for a common palette.

The proof assigns disjoint intervals of the exterior recolouring sequence to adjacent vertices needing assistance. This bounds the extension cost linearly in the size of the configuration. A weighted discharging argument then finds a sufficient configuration of logarithmic size.

## Verification

[ColourFormal.list_recolouring_log](../../lean/ColourLogAnswer.lean) gives the displayed bound for each vertex and its product with the vertex count for the total length. [The graph model](../../lean/ColourLogMain.lean) checks the density condition over every nonempty subgraph. Every step changes exactly one vertex and all colourings obey the lists. The separate numerical statement `six_list_recolouring_log` uses exactly six colours per list and the weaker additive constant 6 in place of 5. The corollary `six_list_diameter_log` gives the real-valued bound without the floor for exactly six colours per list. The asymptotic notation and historical comparisons are outside these formal statements.

The standard-library checker tests the move and discharging inequalities, interval splitting and simulated extensions. Some tests use floating-point arithmetic. The proofs are independent of those computations.

From the repository root run `python3 -IB results/six-list-recolouring/verify.py` and `(cd lean && lake env python3 -B check.py ColourLogAnswer)`.
