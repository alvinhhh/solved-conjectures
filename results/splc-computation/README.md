# The complexity of Lindahl equilibrium with separable piecewise-linear utilities

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Finite certificates](FINITE.md) · [Directed search](LINE.md) · [Lean theorem](../../lean/LineAnswer.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 12 December 2026 UTC**

**Computing an approximate allocation and its personalized prices is PPAD-complete.** The result holds for every fixed positive rational additive error, even with one common breakpoint and fixed finite sets of budgets and slopes. Just reporting the funding levels to within $0.01$ of a single qualifying allocation is PPAD-hard.

## Question and precision

Christian Kroer and Dominik Peters leave the computation of Lindahl equilibria for separable piecewise-linear concave (SPLC) preferences open in [§5.6, p. 32](https://arxiv.org/pdf/2503.16414v3#page=32) of [*Computing Lindahl Equilibrium for Public Goods with and without Funding Caps*](https://doi.org/10.1145/3848506). We apply their [Definition 6, p. 28](https://arxiv.org/pdf/2503.16414v3#page=28) to the SPLC domains $[0,B]$, where $B$ is the total budget. There is a single personal unit price per **original** project. Each buyer can compare with any bundle in the full box that fits their personal budget. The [precise search problem](PROOF.md#1-problem-and-theorem) specifies the binary encoding and all four equilibrium conditions.

The result concerns additive approximation in the given utility and money units. It gives neither an exact rationality theorem nor a fixed relative-error lower bound. It does not establish hardness of finding a core allocation. The [counterexample to merging segment prices](https://github.com/alvinhhh/solved-conjectures/tree/b7e5eaab19d72d87307835f8ea937eaed401a775/results/splc-layers) concerns a different issue, the failure of a particular way to recover Lindahl prices.

## Why separable utilities suffice

A vertex in a threshold game is represented by a level of public funding. Two buyers on a directed edge share the cost of an extra project. The first buyer spends less on this project when the source vertex receives more funding. The second covers the difference, changing the price offered at the target vertex. The [edge calculation](PROOF.md#7-the-edge-calculation) bounds this effect for **every** qualifying answer, including when funding is exactly at a kink.

* With $N$ buyers and error $10^{-40}/N$, each buyer values at most three projects and each project has at most five supporters.
* For [fixed positive additive error](PROOF.md#9-fixed-additive-error), replicate both participants and projects. Individual budgets, unit breakpoints and slopes remain unchanged. Support sizes and total budget grow. Averaging the copies can make the resulting bundle unaffordable, so a common scaling step is essential.
* For membership, a [continuous update](PROOF.md#2-a-continuous-map-with-one-price-per-project) shifts price shares toward buyers requesting more of each project. A small residual gives a common affordable allocation with exact aggregate feasibility and price sums.

## Prior work

[Pyne and Verma, Theorem 7.1](https://arxiv.org/pdf/2612.10875v1#page=34) give a route to PPAD membership for the usual polynomial-bit pair problem when each participant has a nonzero utility. The specific numerator and denominator bounds used here follow from our separate argument in §§2–4. Normalize budgets by $B$ and use the utility $v_i(y)=u_i(B\min(y,\mathbf 1))$ with the minimum taken coordinatewise. It is monotone and concave and can be evaluated exactly at rational inputs. Use $\alpha=1+\varepsilon/(1+\max_i u_i(B\mathbf 1))$ and multiply the returned allocation by $B$, keeping prices unchanged. Every original affordable alternative scales to an affordable alternative, so the multiplicative guarantee implies the desired additive one. Our direct argument also permits identically zero utilities and supplies explicit tolerances for the segment update.

The new lower bound concerns **separability**. The hard utilities in [Pyne and Verma, Construction 3 and Theorems 6.3–6.4](https://arxiv.org/pdf/2612.10875v1#page=30) apply a cap to sums of different project levels. [Private Fisher market hardness](https://arxiv.org/pdf/2604.27276v3#page=21) is also close. The [duality of Tao and Zheng, Theorem 2 and Remark 1](https://arxiv.org/pdf/2511.04572v2#page=14) changes the utility class. For example, a positive two-good linear utility has a fixed-proportions dual. Our proof reduces directly from [threshold games, Theorem 4.23 of *Pure-Circuit*](https://arxiv.org/pdf/2209.15149v3#page=41).

Searches on 11 December 2026 (Pacific time) covered arXiv versions, author pages, citing papers, public forums and GitHub. Terms included the paper identifiers, Lindahl, public goods, SPLC, separable utility, PPAD and threshold games. We also checked the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md), problem descriptions and result summaries from [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and records from [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). No earlier matching separable lower bound surfaced. Index coverage is incomplete.

## Verification

[SplcMap](../../lean/SplcMap.lean) proves the prefix representation, continuous update bounds and recovery of solutions from small residuals. [SplcBids](../../lean/SplcBids.lean) proves the supporting-line and spending estimates. [SplcReduction](../../lean/SplcReduction.lean) connects the constructions and proves the graph decoder, including coarse reports. [SplcCopies](../../lean/SplcCopies.lean) proves the quantitative replication argument and the fixed $10^{-70}$ specialization. The [finite certificate proof](FINITE.md) extends these results to buyer-specific schedules. Lean proves the common subdivision, exact real existence, finite grid recovery, a rational demand test against all real alternatives, and explicit bounds on the size of each answer coordinate.

- [Schedule.Valid.search](../../lean/SplcSegments.lean) proves totality and exact agreement with the equilibrium and fraction-size conditions.
- [Table.Valid.certificate](../../lean/SplcCertificate.lean) computes an accepted report from any completely labeled cell and proves such a certificate exists.
- [Game.sparse_search and Game.fixed_search](../../lean/SplcSearch.lean) prove valid instances, existence and decoding from every accepted answer, including graph preprocessing. The [allocation-only estimates](../../lean/SplcExtract.lean) use a single underlying real pair.
- [Binary.directed](../../lean/LineInterface.lean) gives predecessor and successor functions on bit strings. Every permitted endpoint yields an accepted market report. [Binary.sizes](../../lean/LineCost.lean) bounds vertex and report lengths by explicit polynomials in the original request length.
- [Wire.both](../../lean/LineAnswer.lean) composes this search with both graph reductions. The [four-bit answer](../../lean/LineDigits.lean) gives a threshold-game solution even at ties.
- The [direct membership proof](LINE.md#5-length-and-construction-cost) gives the uniform Boolean circuit construction and bit costs in writing. The external threshold-game hardness theorem and the [PPAD classification](PROOF.md#10-scope-of-verification) remain outside Lean.

All 955 registered declarations in 105 modules passed a clean Lean 4.35.0 build, fresh import and kernel replay. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. From the repository root with [the pinned dependencies](../../lean/README.md) and Python 3.10 or later, run

```sh
(cd lean && lake env python3 -B check.py LineAnswer)
python3 -B results/splc-computation/verify.py
python3 -B results/splc-computation/check_grid.py
python3 -B results/splc-computation/check_line.py
```

The optional checker tests six graph markets, six independent fixed-point examples, 113 residual readouts, 16 rejection controls and an asymmetric replication example where the unscaled mean exceeds a personal budget. Use `--show` for the graph witnesses. The [grid checker](check_grid.py) evaluates a complete cell and an example where a repeated breakpoint changes the output size test. The [circuit checker](check_line.py) compares both neighbors with a geometric construction on small grids and reproduces the [72-bit example](LINE.md#6-reproduction). The proof does not rely on sampling.

AI systems derived the argument, formalized it and independently checked the result.
