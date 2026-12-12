# Which point sets have the most stable placements?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/GridCount.lean) · [Six-label check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

Alex McDonough, Ulrich Reitebuch and Martin Skrodzki, [*Combinatorial and asymptotic results on the neighborhood grid*](https://doi.org/10.1016/j.dam.2025.03.028), Discrete Applied Mathematics 372 (2025), 48–64, [Conjecture 6.15, p. 63](https://ms-math-computer.science/preprint/2025_MRS_NeigborhoodGrid.pdf#page=19).

For a rectangle of $w$ columns and $h$ rows, take $N=wh$ points with both coordinates using the ranks $1,\ldots,N$ exactly once. A stable placement puts one point in each cell, with first coordinates increasing strictly along every row and second coordinates increasing strictly up every column.

**Answer.** For $w,h>1$ and $N>4$, exactly $2F_{N+1}$ point sets attain the largest possible number of stable placements, where $F_1=F_2=1$. Order the points by first coordinate. The maximizing sequences of second coordinates are precisely the increasing or decreasing sequence with any collection of pairwise disjoint adjacent swaps. Each normalized point set counts separately, including its reflections.

**Key idea.** Equality in the column-sorting bound forces every increasing array of labels to survive sorting by second coordinate. Two cuts enclosing six labels select the same three rows in adjacent columns, even when the rows are scattered. Three small arrays then force the order of all comparisons at distance at least two. Overlapping intervals carry that order across the rectangle.

## Verification

After the [pinned Lean 4.35.0 setup](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py GridCount)
python3 -B results/neighborhood-grid-maximizers/verify.py
```

[GridPoints](../../lean/GridPoints.lean) defines actual sets of rank pairs and proves the correspondence with permutations and their stable placements. [GridBase](../../lean/GridBase.lean) proves the sorting bound and its equality criterion. [GridTests](../../lean/GridTests.lean), [GridSix](../../lean/GridSix.lean) and [GridGlue](../../lean/GridGlue.lean) establish necessity. [GridSymmetry](../../lean/GridSymmetry.lean) proves the converse and handles transposition. [GridFibonacci](../../lean/GridFibonacci.lean) proves the count in one orientation.

In the [final module](../../lean/GridCount.lean), `Grid.swap_classification` gives the exact characterization and `Grid.conjecture_6_15` proves the requested count for all eligible rectangles. The checked declarations use only standard Lean axioms from `propext`, `Classical.choice` and `Quot.sound`. The Python cross-check runs over all 720 permutations on six labels and recovers the 26 maximizers. No computational enumeration is needed for the general proof.

## Prior work checked on 11 December 2026

The authors proved the sorting bound and constructed both families in Theorem 6.2 and Lemmas 6.10–6.12. They also checked the $2\times3$ case. The contribution here is necessity for every eligible rectangle. The $2\times2$ case is expressly excluded. The [earlier MathOverflow discussion](https://mathoverflow.net/questions/280429/) concerns the upper bound for squares. [Uhlmann’s historical account](https://doi.org/10.1016/j.jpdc.2020.04.001) was accessible only in part.

Sinkovits, Oran and Boris, [The Stability and Multiplicity of the Monotonic Lagrangian Grid](https://archive.org/details/DTIC_ADA325866) (1997), §II, Appendix and Table 1, give a bound on the number of admissible orderings and enumerate them for sample configurations. The report does not give a classification of all maximizing point sets.

We checked [preprint revisions](https://arxiv.org/abs/1710.03435), the journal, author pages, talks, citation indexes, forums, GitHub and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/fe3cce1ac8ecd8016a206100f1fb5013b58b3795). Searches included neighborhood and neighbourhood grids, stable-state maximizers, the Fibonacci count and the Monotonic Lagrangian Grid. We found no prior full classification. These searches cannot establish priority.

AI systems developed and formalized the converse and the count, and independently reviewed the arguments against the source.
