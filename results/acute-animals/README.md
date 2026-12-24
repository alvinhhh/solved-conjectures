# Counting full acute directed animals

**✅ Fully Lean verified · Research direction · Unrefereed · 21 December 2026 UTC**

[Proof](PROOF.md) · [Bacher, §5](https://arxiv.org/pdf/2403.08120v5#page=11) · [Lean theorems](../../lean/AnimalCount.lean) · [Reproduce the counts](verify.py)

An animal starts at the origin and grows to the right on the triangular lattice. A new row can open only after two sites have appeared in the neighboring row toward the origin. Axel Bacher described the one-sided case using progressive Dyck paths and pointed out the difficulty of counting shapes that can extend on **both** sides.

**The count factors over adjacent rows.** Fix the row sizes and the starting row. For each adjacent pair, let $p$ be the size of the row nearer the start and $c$ the size of the other. Read the two rows together from left to right. Their first two sites must come from the nearer row. The other positions contribute $\binom{p+c-2}{c}$ possibilities. Multiply over pairs, then sum over starting rows and ordered lists of positive sizes with the required total. The key step is that every combination of these orders determines exactly one set of lattice sites.

The first ten counts, starting at one site, are $1,1,3,8,23,69,214,680,2202,7241$. At 22 sites there are **22,031,256,447** shapes.

## Where did growth start?

For a uniform shape with at least two sites and known row sizes, choose a pair of sites in the same row uniformly from all such pairs. Its row has exactly the distribution of the starting row. With sizes $(1,3,4,2,1)$, the three possible rows contain 3, 6 and 1 pairs respectively. Of the 200 shapes, 60, 120 and 20 start in those rows.

There is also a sharp answer when only the number of sites $n$ and the span $w$ are given. Number the rows $0,\ldots,w$ from the bottom. For $2k+1<w$, rows $k$ and $k+1$ are equally frequent as starts until $n=2w+k$. From that size onward the inner row wins strictly. Its first lead is **one** if $k=0$ and **two** otherwise.

For example, with seven rows the most frequent starting positions narrow from five rows to three to one.

| Sites | Row 0 | Row 1 | Row 2 | Row 3 | Row 4 | Row 5 | Row 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 0 | **1** | **1** | **1** | **1** | **1** | 0 |
| 13 | 1 | 19 | **21** | **21** | **21** | 19 | 1 |
| 14 | 18 | 205 | 244 | **246** | 244 | 205 | 18 |

The [proof](PROOF.md) also gives the corresponding formulas for any positive opening requirement $d$ and a bijection for the acute case with progressive bridges beginning up, down, up.

## Prior work and scope

Bacher poses a research direction in [*Progressive and Rushed Dyck Paths*, GASCom 2024, p. 33](https://arxiv.org/pdf/2403.08120v3#page=5), retained in the [expanded version, §5](https://arxiv.org/pdf/2403.08120v5#page=11). He specifies the two-site condition and the correspondence for half-animals. He does not state a numbered conjecture or propose a formula for the full class.

For the underlying lattice and the description by heaps, see [Bacher, Definition 3.1 and Figure 7](https://arxiv.org/pdf/0906.4536#page=11) with the coordinates interchanged, and [Bousquet-Mélou and Rechnitzer](https://doi.org/10.1016/S0012-365X(02)00352-7). [Baril, Bevan and Kirgizov, §3](https://arxiv.org/pdf/1906.11870#page=6) use Grand-Dyck paths for ordinary directed animals. The ordinary animal–walk correspondence and the heap description are earlier work. Here the additional conditions are the progressive rule and the three-step prefix. The count and the exact comparison of source positions use the restricted orders in adjacent rows.

A search on 21 December 2026 covered the paper's revisions, [the author's publication list](https://www-lipn.univ-paris13.fr/~bacher/), arXiv, indexed web results and GitHub code and commits. Queries included “full acute animals”, “acute directed animals”, the paper identifier, progressive bridges, and row profiles of triangular animals and heaps of dimers. The first ten counts did not occur consecutively in the 402,998 sequences in the [OEIS data](https://oeis.org/stripped.gz) dated 20 December 2026. No earlier statement of the two-sided enumeration or the sharp source threshold was located. Searches can miss equivalent formulations, unindexed work and sequences with different conventions. Priority remains unconfirmed.

## Verification

The [site definition](../../lean/AnimalSites.lean) tests every off-axis point against **both** adjacent rows. [AnimalQuota](../../lean/AnimalQuota.lean) proves equivalence with the first-entry rule. [AnimalProfile](../../lean/AnimalProfile.lean) proves the product by a bijection. [AnimalSource](../../lean/AnimalSource.lean) proves the source law with denominators cleared and proves positivity in the multirow case. [AnimalBridge](../../lean/AnimalBridge.lean) constructs the equivalence with walks and preserves row populations.

The [main module](../../lean/AnimalCount.lean) proves finiteness and gives `DirectedAnimals.Quota.acute_count` for all areas, `bridge_count` for prescribed extents and `acute_step` for the sharp threshold and first increase. The general $d$ statements are `total_count`, [`source_threshold`](../../lean/AnimalThreshold.lean) and [`first_difference`](../../lean/AnimalJump.lean). The proof uses Lean 4.35.0 with [pinned mathlib](../../lean/README.md). The 25 modules in this entry have 130 [registered declarations](../../lean/proofs.json). Their only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The numerical checks are independent of the proof. [verify.py](verify.py) constructs site sets by single-point growth for small sizes. It checks the determinant formula on 7,418 groups of population lists, including groups where two reflected rows have equal size. It also counts walks and compares the results with row products in every nonempty category through 22 sites, grouped by size, the two extents and the size of the starting row. It tests 3,250 source comparisons for $1\le d\le5$ and evaluates the unrestricted count at size 100. From the repository root, run

```sh
python3 -IB results/acute-animals/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py AnimalCount
```

For a third count through 22 sites, [columns.cpp](columns.cpp) enumerates subsets of supported sites a column at a time. It counts 30,625,709,227 distinct shapes across sizes 1 through 22 and agrees in all 3,872 categories. This optional check uses a C++20 compiler. From the repository root, run

```sh
tmpdir=$(mktemp -d)
c++ -O3 -std=c++20 results/acute-animals/columns.cpp -o "$tmpdir/columns"
"$tmpdir/columns" > "$tmpdir/counts"
python3 -IB results/acute-animals/verify.py "$tmpdir/counts"
```
