# A minimum cut formed by all peripheral vertices

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/OuterAnswer.lean) · [Examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

**No.** For each $k\ge6$ a graph of connectivity $k$ on $13k$ vertices has exactly $k$ peripheral vertices. Removing them leaves two components. Six terminal labels suffice to make every terminal an endpoint of a diameter while all other vertices have smaller eccentricity.

Hu, Zhan and Zhang asked in [Conjecture 3, p. 4](https://math.ecnu.edu.cn/zhan/papers/Hu_Zhan_Zhang_2024.pdf#page=4) of *Graphs with Many Independent Vertex Cuts* ([2024 journal article](https://doi.org/10.1007/s00373-024-02811-7), [2022 preprint](https://arxiv.org/abs/2210.15151)) whether one can always remove $k$ peripheral vertices together and leave a connected graph when there are at least $k$ and the graph is $k$-connected. They prove the case $k=2$. The construction here refutes the universal claim and leaves $k=3,4,5$ undecided.

A separate [written extension](PROOF.md#4-more-peripheral-vertices-than-required) gives diameter-three examples with $h$ extra peripheral vertices for every $h\ge1$, taking $k=3h+6$. Every eligible deletion fails.

## Earlier work

A disconnected interior can already occur with six peripheral vertices. See the construction of Chartrand, Johns, Tian and Winters (1994) reproduced by [Johns, Winters and Hlavacek, pp. 224–225, Figure 1](https://combinatorialpress.com/article/ars/Volume%20097-A/volume-97-A-paper-17.pdf). Its vertex $w_3$ has degree two. Figure 1 of Hu, Zhan and Zhang also has a degree-two vertex. The challenge here is maintaining connectivity up to the very size of the cut. [Cheng, Tang and Zhan](https://arxiv.org/abs/2412.03869) study minimum cuts inducing independent sets or forests.

A search through 15 December 2026 of revisions, citations, work on graph interiors and eccentricity levels, forums and public problem collections found no earlier resolution. Some citation searches were rate limited. Priority remains provisional.

## Verification

[`PeripheralCut.counterexamples`](../../lean/OuterAnswer.lean) proves the first family for all $k\ge6$. The [definitions](../../lean/OuterGraph.lean) use connectivity of the induced graph on the complement of each deletion. Distances, diameter and eccentricity use Mathlib's simple graphs. The Lean conclusion includes the vertex count, the full periphery and failure of **every** eligible choice. Section 4 is outside the formal result.

From the repository root, with the [pinned toolchain](../../lean/README.md), run

```sh
(cd lean && lake exe cache get && lake env python3 -B check.py OuterAnswer)
python3 -IB results/peripheral-cut/verify.py
```

The optional standard-library program checks distances and cuts directly. For the first family it checks $k$ disjoint connected dominating sets, one of which survives any smaller deletion intact. It also checks the ten possible cuts in the 415-vertex example from §4. The proofs do not depend on finite enumeration.
