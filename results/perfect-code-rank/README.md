# Can equivalence lower the rank of a perfect code?

[Catalogue](../../README.md) · [Written proof](PROOF.md) · [Lean theorem](../../lean/Equivalence.lean) · [Exact checks](verify.py)

**No for both of Krotov’s explicit tilings, for Schönheim’s construction from linear seeds, and for the 2002 Phelps–Villanueva family.** These are specific parts of Remark 1. Other perfect codes can lose rank.

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

## First tiling

Let $q=p^s\ge4$ be a prime power, $m\ge3$ and $n=(q^m-1)/(q-1)$. Take the perfect code constructed from Krotov’s Theorem 1 by Proposition 1, allowing every choice of nonzero column representatives. After any coordinate permutation and any independent permutations of the $q$ symbols in each coordinate, the affine span is still $\mathbb F_q^n$. Its rank remains $n$.

A coordinate check assigns each symbol in each position a value in an abelian group, assigns zero to the zero symbol, and sums to zero on every codeword. The space of $\mathbb F_p$-valued checks has dimension $m(s-1)$ over $\mathbb F_p$. At $q=4$, $m=3$ this gives three independent binary checks on a code of affine rank 21 over $\mathbb F_4$.

If rank dropped, a nontrivial affine equation after relabelling would give a nonzero check in which each coordinate function is zero or injective. We show that every check factors through an additive map on the horizontal syndrome space that kills the horizontal unit vectors. A zero at a nonzero symbol then forces a whole coordinate function to vanish in any proposed affine equation. Applying this on all axes rules out the equation.

## Second tiling

For $q\ge4$ and $m\ge5$, either tile of [Theorem 2](https://arxiv.org/pdf/2207.00105v2#page=7) may supply the columns, with the other prescribing the syndrome. In each orientation the affine rank stays $n$ after every equivalence. In fact, every equivalent code has only the zero normalized check, even with values in an arbitrary abelian group. Each tile contains two disjoint spanning sets of directions. These let us complete two partial words to codewords with the same remaining symbols and cancel the corresponding terms of the check. See the [second proof](THEOREM2.md).

## Switching and recursion

The [switching proof](SWITCHING.md) treats two further families. Schönheim’s recursion preserves rank minimality for every parity correction fixing zero, provided the seed contains zero, has at least two positions and is already rank-minimal. This includes the original linear seeds. Independently, for $q>2$ any set containing strictly more than $(q-2)/q$ of a linear code of covering radius at most one is rank-minimal. This covers the switches in Phelps and Villanueva (2002) for $q\ge3$, $m\ge4$. The threshold is sharp for $q>3$.

## How much rank can be lost?

For a full-rank scalar-closed perfect code of length $N_m=(q^m-1)/(q-1)$ with $q^{m-1}\ge3$, a relabeling losing at least $r$ dimensions, $1\le r\le m$, forces the translation kernel of the original code to have dimension at most $N_{m-r}-(m-r)$. For every $q>4$ and $m\ge2$ this is attained with a specified relabeling losing exactly $r$ dimensions. Another relabeling can lose more. See the [proof and constructions](TRADEOFF.md).

## Question and prior work

Denis S. Krotov, [*Projective tilings and full-rank perfect codes*](https://doi.org/10.1007/s10623-023-01256-y), *Designs, Codes and Cryptography* **91** (2023), 3293–3303. The references below use [arXiv:2207.00105v2](https://arxiv.org/abs/2207.00105v2), 12 June 2024.

- [Remark 1, p. 2](https://arxiv.org/pdf/2207.00105v2#page=2) asks whether equivalence can reduce rank. In the preceding discussion Krotov credits [Fraser and Gordon](https://doi.org/10.1017/S0017089500003803) with the observation that a symbol permutation in a single position can change a code’s rank when $q\ge4$. [Section 2, p. 3](https://arxiv.org/pdf/2207.00105v2#page=3) defines rank by affine span.
- [Proposition 1, p. 4](https://arxiv.org/pdf/2207.00105v2#page=4) pulls back a tile under a matrix of representatives. [Theorem 1, pp. 5–6](https://arxiv.org/pdf/2207.00105v2#page=5) supplies the particular pair of tiles. [Corollary 1, p. 7](https://arxiv.org/pdf/2207.00105v2#page=7) establishes perfection, starting rank and kernel dimension. The issue here is rank throughout the equivalence class.
- The rank result covers this construction for every $q\ge4$ and $m\ge3$. For $q=3$ every permutation of the alphabet is affine, so the written proof handles that case directly. The arguments use the displayed tilings. The two switching results above have their own hypotheses. We leave the remaining families in Remark 1 open here.
- [Krotov’s 2009 workshop question, p. 5](https://people.kth.se/~olohed/Openproblemsalll.pdf#page=5) studies the binary rank of a symbol-indicator embedding. For $q=2^s$, the normalized binary checks on the first code form its annihilator in the coordinates for nonzero symbols. Thus its embedded binary rank is $n(q-1)-m(s-1)$. [Heden and Krotov](https://arxiv.org/abs/1001.0001) describe codes of deficient rank. Their structural theorem begins with a rank deficiency. The problem here is to exclude it after arbitrary equivalence.

The comparison with prior work is limited to the identified sources. It does not establish priority or exclude other solutions.

## Formal statements

In [Equivalence.lean](../../lean/Equivalence.lean), the two factors of the syndrome space are the horizontal and vertical spaces in that order. The cyclic strips in the first tile are encoded by `Strip`. The set `U` is the graph of `g`. The other tile consists of pairs $(B(y),y)$, where `bump` is $B(y)_i=\mathbf 1_{y_i=1}$. Thus `code` asserts exactly that the weighted column sum `syn` lies in this tile.

- `Krotov.representatives_exist` supplies matrices satisfying `Representatives`. This condition says that the nonzero scalar multiples enumerate the first tile minus zero bijectively. It specifies no preferred scaling or ordering.
- `Krotov.factor` and `Krotov.make_check` give both directions of the classification for arbitrary abelian values. `Krotov.rigid` excludes checks in which a nonzero root forces the entire component to be zero, except for the zero check.
- `Krotov.full_rank` proves that the affine span after relabelling equals the ambient space. This and `Krotov.prime_dimension` need only coverage of the first tile’s nonzero points by column multiples. They allow additional or repeated columns.
- `Krotov.theoremA` gives length, full affine span, affine rank over $\mathbb F_q$ and dimension of the normalized checks on the original code over $\mathbb F_p$. It assumes a finite field of characteristic $p$ and cardinality $p^s\ge4$, $p$ prime, $m\ge3$, a finite column index type, representatives and arbitrary relabellings. No rank or perfection hypothesis is supplied.

For the second tiling, [KrotovTwoConstruction.lean](../../lean/KrotovTwoConstruction.lean) contains `KrotovTwo.theorem2_U` and `KrotovTwo.theorem2_V` for every representative family. It also constructs both families. [KrotovTwoAnswer.lean](../../lean/KrotovTwoAnswer.lean) proves the full-rank and normalized-check theorems even when extra columns are permitted. The general [two-block argument](../../lean/KrotovTwoGeneral.lean) applies to any prescribed syndrome set containing zero and generating the additive group.

The identification with Krotov’s paper, the tiling and perfection argument, and the ternary observation are in the written proof. They lie outside the formal theorem.

[SchonRank](../../lean/SchonRank.lean), [SwitchStable](../../lean/SwitchStable.lean) and [SwitchPhelps](../../lean/SwitchPhelps.lean) prove the recursion, covering and exceptional-set results. [RankDefect](../../lean/RankDefect.lean) proves the bound, and [RankTradeoff](../../lean/RankTradeoff.lean) gives the attaining perfect codes. The source identifications and geometric count of words in a Phelps–Villanueva component are written separately in [§3](SWITCHING.md#3-the-all-rank-construction-of-phelps-and-villanueva).

## Reproduction

With the [pinned setup](../../lean/README.md) and Python 3.10 or later, run from the repository root

```sh
(cd lean && lake env python3 -B check.py Equivalence KrotovTwoConstruction RankTradeoff SchonRank SwitchPhelps SwitchSharpExistence)
python3 -B results/perfect-code-rank/verify.py
```

The checker compiles all 40 modules from source with a single worker and warnings as errors, audits 139 named declarations, and replays the compiled modules in the kernel. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.

The independent finite check constructs the first pair of tiles by set operations at $m=3$ and tests all tile sums. It forms a matrix with one row per weight-three codeword and one column per position and nonzero symbol. Each row records the three position-symbol pairs occurring in the word.

| $q$ | Length | Rows | Columns | Rank over $\mathbb F_p$ | Nullity |
| --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 21 | 630 | 63 | 60 | 3 |
| 5 | 31 | 2,480 | 124 | 124 | 0 |

The row constraints bound the check space from above. For $q=4$, the coefficient of $t$ in each horizontal syndrome coordinate, in the basis $1,t$ with $t^2+t+1=0$, vanishes on the entire second tile. These three checks span the computed binary nullspace. Of the 63 nonzero pairs of binary checks, none gives a field-valued check with all components zero or injective. For $q=5$ the nullspace is already zero. These checks use a single choice of representatives per field. The proof is independent of the computations.

AI systems derived and formalized the mathematical argument.
