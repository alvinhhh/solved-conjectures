# Two exact bounds for pairwise maximin shares under cloning

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/PmmsLift.lean) · [Exact verification](verify.py)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

## The two cases

In pairwise maximin share fairness, an agent compares her bundle with the best smaller share she can guarantee by splitting the goods held by herself and one other agent. A factor of $q$ requires her own value to be at least $q$ times this benchmark for every rival.

Haoyu Wu, Zhe Hou and Jin Song Dong, [*Sharp Nonexistence Threshold and Constant-Surplus Lifting for Pairwise Maximin Share*](https://arxiv.org/abs/2612.14349v1), [§5.2, immediately after Corollary 2 on p. 7](https://arxiv.org/pdf/2612.14349v1#page=7), ask about retaining the Feldman–Nissan factor as the number of agents increases, and extending Wang's nine-good instance. The first case loses precision in their Theorem 6, and in the second every row fails their sufficient test.

One argument handles both. Given a problematic allocation, one clone must hold so much of the original stock that a second agent can violate the fairness requirement by restricting a fixed partition to their two bundles.

| Old instance | New number of agents | Number of goods | Optimal factor of the constructed instance |
| --- | --- | --- | --- |
| Feldman and Nissan | $n\ge6$ | $n+19$ | $(\sqrt{79}-5)/4$ |
| Wang | $n\ge3$ | $n+6$ | $87151/88293$ |

The first family uses positive real weights and gives the same upper bound on the positive integer infimum by approximation. The second uses positive integer weights directly. These are optima of particular instances. The overall best universal guarantee, full-rank strict rankings and arbitrary padding at a fixed endpoint are outside these claims.

## Sources and prior work

The operation of adding clones and special goods is due to Wu, Hou and Dong in this setting. We use their [Theorem 6 and Appendix C.4](https://arxiv.org/pdf/2612.14349v1#page=6). The original real example and its finite optimum are from Michal Feldman and Yael Nissan, [*Pairwise Maximin Share and Its Epistemic Relaxation*, Theorem 5.2 and Appendix C](https://arxiv.org/pdf/2612.06515v1#page=18). For Yuanhongde Wang, *A Polynomial-Time 5/6-EPMMS Algorithm and Improved Simultaneous PMMS–EFX Guarantees*, Table 2, we use the matrix and ratio reproduced in [Wu, Hou and Dong, Appendix C.6](https://arxiv.org/pdf/2612.14349v1#page=15). The checker derives the two old optima from the displayed weights.

On 15 December 2026 the [source record](https://arxiv.org/abs/2612.14349) listed v1, submitted 9 December. Searches covered the title and identifier, both base instances, their factors, PMMS cloning, preprints and public repositories. The [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/26e8ea0280ab43a5507e500fb890d152258134fd), [Flare](https://github.com/FlareZ123/sniper/tree/953b5481022c7dfae42c68a216a0e22bad615907), [TrureTuring](https://github.com/the-omega-institute/trureturing/tree/2d94fb70c0e1ab5367888eae0915eb9f305f6265), [AFTD](https://github.com/rainwangphy/aftd-platform/tree/c98cdd45ea4fad6d9ad0cac28188c81e762c9b87) and [SCOPE](https://github.com/SCOPE-Science/SCOPE2026/tree/213b68b61c092f4355816dd0f2f5120641e70332) were among the collections checked. In particular, [TrureTuring's related result](https://github.com/the-omega-institute/trureturing/blob/2d94fb70c0e1ab5367888eae0915eb9f305f6265/Problems/wu-hou-dong-2026-pmms-surplus-six-linear-weights.md) addresses the distinct strict-ranking question at $78/79$. We found no matching resolution of these two lifts. The paper is recent, indexing can lag and the search cannot establish priority.

## Verification

[PmmsLift.lean](../../lean/PmmsLift.lean) proves the new upper-bound argument for arbitrary finite goods and agents with real weights, given the split and numerical hypotheses. `PmmsLift.isolated` proves that every special must be alone in its bundle. `holders` forces every holder to be a clone, and `project` retains a complete allocation to all nonclones and one clone, with their mutual split inequalities intact. `two_types` and `nine_goods` check scalar bounds. The first takes the displayed rational enclosure for the irrational factor as a hypothesis.

The [written proof](PROOF.md) relates the pairwise inequalities to the standard benchmark, instantiates the hypotheses from both matrices, identifies the surviving rows with the base profile and extends attaining allocations. The finite optima and the continuity argument also remain outside Lean. All 13 registered declarations passed clean compilation in Lean 4.35.0, a fresh import and kernel replay, with reported axioms contained in `propext`, `Classical.choice` and `Quot.sound`.

Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py PmmsLift)
python3 -B results/pmms-lift/verify.py
```

The optional Python 3.10+ checker enumerates all 19,683 labelled allocations for Wang and computes every two-way benchmark exactly. For Feldman and Nissan it works in $\mathbb Q(\sqrt{79})$. Up to permutations within one type, 1,727 triples pass all strict internal comparisons. Swapping the first two good types gives the possible triples for the other type. Pairing triples whose totals exhaust the goods leaves 3,074 candidates, each ruled out by a cross-type comparison. The checker separately verifies an attaining allocation and the bounds used for both lifts.
