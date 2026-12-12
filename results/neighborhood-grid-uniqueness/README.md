# A unique stable state on every three-column grid

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/GridUnique.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

Alex McDonough, Ulrich Reitebuch and Martin Skrodzki, [*Combinatorial and asymptotic results on the neighborhood grid*](https://doi.org/10.1016/j.dam.2025.03.028), Discrete Applied Mathematics 372 (2025), 48–64, [Conjecture 5.11, p. 58](https://ms-math-computer.science/preprint/2025_MRS_NeigborhoodGrid.pdf#page=13).

**Yes.** For every integer $n\ge1$ there is a set of $3n$ points with exactly one stable placement on a $3\times n$ grid. Each coordinate uses every rank from $1$ through $3n$ once. Stability means that the first coordinates increase strictly along each row and the second coordinates increase strictly up each column.

The authors proposed the following three points in row $i$, counted from the bottom, for $1\le i\le n$.

$$
(i,3i-2),\qquad (2n+1-i,3i),\qquad (2n+i,3i-1).
$$

We prove their placement is forced. Read a candidate placement in increasing order of the second coordinate, then read it in reverse after a half-turn and coordinate complementation. The two readings put a bound on the number of unfinished horizontal adjacencies. If any row first deviates from the proposed order, the right column must remain ahead until it overflows.

The result proves positivity of $\mathcal U(3,n)$ for all heights. The counting problem in Open 5.10 remains separate.

## Verification

After the [pinned Lean 4.35.0 setup](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py GridUnique)
python3 -B results/neighborhood-grid-uniqueness/verify.py
```

`Neighborhood.points_iff` describes the proposed set. `Neighborhood.conjecture_5_11` proves existence and uniqueness among **all** stable bijections from cells to those points. `Neighborhood.unique_rank_grid` packages both rank conditions and strict row and column inequalities in a single existential theorem. All checked declarations use only standard Lean axioms from `propext`, `Classical.choice` and `Quot.sound`.

The Python script checks 5,771 local reverse transitions, the forward transitions at equal heights and direct placement counts through height six. The general theorem uses no enumeration cutoff.

## Prior work checked on 11 December 2026

The [original paper](https://arxiv.org/abs/1710.03435) supplies the construction and the first seven cases, also recorded by Skrodzki in [OEIS A394932](https://oeis.org/A394932). The related [MathOverflow discussion](https://mathoverflow.net/questions/280429/) concerns the upper bound on the number of stable states. [Uhlmann’s article](https://doi.org/10.1016/j.jpdc.2020.04.001) concerns the earlier Monotonic Lagrangian Grid. Only portions of that article were accessible.

Sinkovits, Oran and Boris, [The Stability and Multiplicity of the Monotonic Lagrangian Grid](https://archive.org/details/DTIC_ADA325866) (1997), §II, Appendix and Table 1, give a bound on the number of admissible orderings and enumerate them for sample configurations. The report does not give the three-column family at arbitrary height.

We checked the journal and preprint versions, author pages and talks, citation indexes, alternate grid terminology, forums, public repositories and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). Searches for unique stable states, the conjecture number, the rank construction and the OEIS identifier found no earlier all-height proof. These searches cannot certify priority.

AI systems developed the all-height proof, formalized it and independently checked the reasoning and the correspondence with the source.
