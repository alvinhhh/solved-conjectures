# Short trades in three dimensions and the threshold for voter types

[Catalogue](../../README.md) · [Integer boxes](PROOF.md) · [Integrally convex sets](GEOMETRY.md) · [Four-type construction](FOUR.md) · [Exact finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

**For a simple game with at most three voter types, weightedness is equivalent to passing the ordinary trade tests of lengths two and three.** This answers [Freixas, Freixas and Kurz, Question 8.1](https://arxiv.org/pdf/1603.00329v2#page=21) affirmatively, with no bound on the number of shift-minimal winning profiles. A voter type is a class of interchangeable voters. A trade of length $j$ replaces $j$ winning coalitions with $j$ losing coalitions, keeping every voter's occurrence count unchanged. Repetitions are allowed.

This also determines the type threshold in [Question 8.5](https://arxiv.org/pdf/1603.00329v2#page=22). For fixed $t$, there exist complete simple games with exactly $t$ types realizing **every shortest trade length $m\ge3$ if and only if $t\ge4$**. At three types and below the theorem rules out even $m=4$. At four types [Takeyama](https://zenodo.org/records/25076108) already established existence. The [construction here](FOUR.md) realizes precisely the positive multiples of $m$ as trade lengths on $5(m-1)$ voters at $t=4$. Adding types preserves the entire set of lengths.

The [geometric proof](GEOMETRY.md) establishes the same short-trade conclusion for every finite integrally convex domain in dimension three. Together with the planar theorem and the earlier four-type constructions, this gives the dimension threshold in [Kashimura, Numata and Takemura, Conjecture 5.1](https://arxiv.org/pdf/1002.2839#page=17). Their implication holds in dimensions two and three and fails in every dimension from four onward. The [box proof](PROOF.md) uses an elementary coordinate argument after the common lattice reduction.

Voting question numbering follows [arXiv:1603.00329v2](https://arxiv.org/abs/1603.00329v2) ([journal article](https://doi.org/10.1007/s11238-017-9606-z)). The invariant test, in which every winning input must be shift-minimal, is different. In [the example after Lemma 6.1](https://arxiv.org/pdf/1603.00329v2#page=17), two copies of $(1,1,2)$ win and balance the losers $(0,2,3)$ and $(2,0,1)$. The winner dominates $(1,0,3)$ strictly. That two-trade is invisible to the invariant test.

## Why dimension three matters

The [box theorem](PROOF.md) permits **arbitrary** two-colorings of the lattice points of a three-dimensional integer box. Whenever the two convex hulls meet, equal sums exist using two or three points of each color. In a game, the box records the numbers of participating voters from each type. A cyclic allocation within each type turns the profile equality into a trade among individual voters.

This is the box case in dimension three of [Kashimura, Numata and Takemura, Conjecture 5.1](https://arxiv.org/pdf/1002.2839#page=17). A box satisfies their [integral convexity condition](https://arxiv.org/pdf/1002.2839#page=6) by independently rounding each real coordinate up or down to the neighboring integers and interpolating. For two nonempty finite colors their [Condition H](https://arxiv.org/pdf/1002.2839#page=3) is equivalent to disjoint convex hulls. A common convex combination would require all positive-coefficient points on both sides to lie on the first separating hyperplane and then on every subsequent tie space, contradicting a monochromatic final space. Conversely, strict separation gives H directly.

Their [Example 4.7](https://arxiv.org/pdf/1002.2839#page=11) shows why length three is necessary. In the box from $(0,0,0)$ to $(5,4,3)$ color the points of score $12x+15y+20z\le60$ red except $p=(2,1,1)$, and color all other points blue. Then

$$
 (5,0,0)+(0,0,3)+(1,3,0)=3p.
$$

Only $p$ has score 59, no point has score 61, and score 60 occurs only at the three axis intercepts, as one checks by reducing modulo three. Thus the only blue pair with total score at most 120 is $p,p$. Any red pair with its score 118 must contain an intercept, and each intercept exceeds $2p$ in one coordinate.

In every fixed dimension $d\ge4$, there is no finite bound on the length needed, even on boxes. This already follows from the earlier four-type theorem by projecting a trade to profiles, lifting any shorter profile trade, and appending irrelevant coordinates. The [four-type note](FOUR.md) gives explicit boxes.

## Earlier results

- [Kashimura, Numata and Takemura, Theorems 4.1–4.2](https://arxiv.org/pdf/1002.2839#page=9) give the planar results. [Blanco and Santos, Theorem 3.3](https://arxiv.org/pdf/1409.6701#page=8) supplies the width-one theorem for the five-point circuit used in the proof.
- [s66lem](https://github.com/Okidoki9903/unsolved-science/pull/2641/files) gives a planar reduction and the hierarchy for $t\ge5$. [brean0](https://github.com/Okidoki9903/unsolved-science/pull/2663/files) covers the planar obstruction and hence the three-type case when a nonconstant weak separator already exists. The main work here treats genuinely three-dimensional obstructions.
- The intersection of three types and two shift-minimal winning profiles is the subject of Conjecture 8.4. [Takeyama](https://zenodo.org/records/24758197) and [Open Math Results](https://github.com/kolinhuang0427/open-math-results/blob/31809c956b629271fd5705cc83d6dc4e8c6e311e/targets/ffk-1603.00329-t3r2-3tr/PROOF.md) give that special case, including a classification of extremal examples. The proof here allows any number of rows and makes no such classification.
- For four types see [Takeyama's statement](https://github.com/sntntHb/threshold-q85-t4-lean4/blob/f0b94aecd9010b250f443f453e9b6f0fff69edfa/Question8_5_T4.lean#L2220-L2227) and [accompanying submission](https://github.com/Okidoki9903/unsolved-science/pull/4801).

## Verification scope

[TradeDet](../../lean/TradeDet.lean) proves the five-vertex determinant obstruction. [TradeHeight](../../lean/TradeHeight.lean) proves the residue and small-volume contradictions for a tetrahedron. Both are conditional on [specified geometric inputs](FORMAL.md). A [direct width argument](WIDTH.md) is included for the five-vertex case.

[TrCorners](../../lean/TrCorners.lean) proves that the axis constraints cannot exclude all eight tetrahedron candidates. [TrFive](../../lean/TrFive.lean) proves that the final point in the two-layer argument fits the box under the stated exclusions and coordinate hypotheses. [TrPlane](../../lean/TrPlane.lean), [TrGame](../../lean/TrGame.lean) and [TrBalance](../../lean/TrBalance.lean) prove the four-type integer parametrization, prices and tie decisions, and the exact spectrum of balanced profile tallies. The geometric reduction, width theorem, derivation of the exclusions, separation, voter lift, type comparisons and extension to larger type counts are in the written proofs. The [general geometric argument](GEOMETRY.md) shares the minimal-witness reduction, the two-layer parametrization and the excluded lattice points with the box proof. It replaces coordinate separation by constraints on facet normals.

Run `python3.13 -IB verify.py` and `python3.13 -IBO verify.py` for finite checks of the four-type construction. The default cases cover 1,735,528 profiles for twelve parameter choices, reconstruct individual trades and include fourteen rejection tests. The proof for arbitrary parameters is independent of these computations.


From the full catalogue checkout, change to the [Lean directory](../../lean/) and use the pinned toolchain and dependencies.

~~~sh
lake env python3 -B check.py TrCorners TrFive TrPlane TrGame TrBalance TradeHeight TradeDet
~~~
