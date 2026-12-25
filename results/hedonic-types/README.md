# When do stable groups lose welfare?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/HedonicTypes.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

In a simple symmetric fractional hedonic game, a player gets the fraction of their group who are friends. Group size includes the player. A grouping is Nash stable if no one can gain by moving alone. The price of stability divides maximum total welfare by the best total welfare in a stable grouping.

[Hanaka, Ikeyama and Ono, Section 6](https://arxiv.org/pdf/2612.33066v2#page=19) ask which graph parameters beyond vertex cover bound this ratio. [Jung, version 1.1.0](https://doi.org/10.5281/zenodo.25617015) identifies specific cases left open. The results below address those cases for finite undirected graphs with at least one edge.

**Three neighborhood types give a sharp uniform bound of two. Four already allow unbounded loss.** The four-type graph consists of two cliques and two independent sets arranged on a path. A divisibility constraint forces the cliques into the same group. Many independent players must then follow, diluting the welfare of the larger clique.

| Restriction | Result | Proof |
|---|---|---|
| Neighborhood diversity at most three | Price at most two, with supremum two | [§2](PROOF.md#2-three-neighborhood-types-suffice-for-a-factor-of-two), [§4](PROOF.md#4-twin-cover-one-and-two) |
| Neighborhood diversity four | Price $\Omega(n^{1/5})$ along a family | [§3](PROOF.md#3-four-types-permit-unbounded-loss) |
| Twin cover at most one | Price strictly less than two, with supremum two | [§4](PROOF.md#4-twin-cover-one-and-two) |
| Twin cover two | Price $\Omega(\sqrt n)$ along a family | [§4](PROOF.md#4-twin-cover-one-and-two) |
| Deleting one vertex leaves a forest | Price can grow linearly with $n$, even at pathwidth two | [§5](PROOF.md#5-deleting-one-vertex-to-obtain-a-forest) |
| Maximum degree at most three | Price one, with optimal stable groups of size at most five. Degree four admits price $6/5$ | [§6](PROOF.md#6-maximum-degree-three) |
| No triangle and no $K_{2,3}$ subgraph | Price one, even allowing four-cycles | [§7](PROOF.md#7-triangles-and-common-neighbors) |
| Deleting at most one edge leaves a forest | Exact maximum $36/35$, attained on eight vertices | [§8](PROOF.md#8-deleting-one-edge-to-obtain-a-forest) |

The three-type lower bound uses the single-clique example of Section 4. Its three types are the center, the leaves and the remaining clique vertices. The vertex and edge deletion results differ even when only **one** deletion is needed. In the edge case only a triangle can cause any loss.

## Prior work and scope

* [Hanaka, Ikeyama and Ono, Theorem 4.2](https://arxiv.org/pdf/2612.33066v2#page=13) already give unbounded price at bounded neighborhood diversity. In their notation $\{x,y\},\{z\},W,A,B$ are five types. Their family also has a twin cover of size three. The transition proved here is at **four** neighborhood types and **two** cover vertices.
* [Jung, version 1.1.0](https://doi.org/10.5281/zenodo.25617015) reports a bound of four for at most three types, along with bounds for other parameters and unbounded examples. Section 2 gives an independent argument. In particular the middle and final independent types can both split across the groups.
* [Bilò et al.](https://jair.org/index.php/jair/article/view/11211) treat trees, triangle-free graphs and several other classes. Their lower bound approaching two on block split graphs provides the sharpness example here. [Hanaka, Ikeyama and Ono, Theorem 5.7](https://arxiv.org/pdf/2612.33066v2#page=19) bound the price on block split graphs. The one-vertex cover in Section 4 is a **twin cover** and permits several disjoint cliques outside it.
* [Kaklamanis et al., Lemmas 7–8 and Theorem 9](https://repository.essex.ac.uk/29051/1/Hedonic%20games.pdf#page=14) give the girth-at-least-five result and credit the stability of optimal star partitions in triangle-free graphs to Bilò et al. Section 7 extends the star decomposition to the indicated common-neighbor bound.

These results address the structural question. The general and split-graph leading constants, the sharp growth rate at four types, and the full dependence on feedback edge number are left open. Searches of the literature and public collections found no equivalent resolution of the stated thresholds. Priority remains uncertain.

## Verification

From the repository root with the [pinned Lean project](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py HedonicTypes)
python3 -IB results/hedonic-types/verify.py
```

The nine Lean theorems cover selected parts of the proofs.

* §2. `balanced` verifies four cross-multiplied no-gain tests from the rounding bounds.
* §3. `window`, `no_split`, `dilution`, `parameters` and `four_types` prove the integer exclusion, the deductions from the deviation inequalities over any finite set of outside groups, and the size estimates.
* §§5–7. `feedback_boundary` proves the strict crossing comparison. `local_table` checks the 120 pairs of rows for the degree-three proof. `repack` gives the welfare comparison from the matching edge count.

The graph constructions, the derivation and completeness of these tests, the welfare and matching arguments, and the twin-cover and one-cycle proofs are written mathematics. Lean does not formalize the graph model or the final price theorems.

The Python checker uses integers and rational arithmetic. It tests 18,335 triples in the three-type case, checks small four-type graphs and the parameter formulas for $5\le m\le120$, and examines the two cover constructions and the path examples. It checks every one of the 203 labelled partitions for the degree-four example and all 4,140 for the eight-vertex graph. The larger examples use symmetry and stated necessary conditions for stability. These are finite checks.
