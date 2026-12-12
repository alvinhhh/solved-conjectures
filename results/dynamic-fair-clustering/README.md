# Tie breaking cannot rescue three reactive clustering rules

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean model](../../lean/PaddedGame.lean) · [Lean theorem](../../lean/PaddedDefeat.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 12 December 2026 UTC**

**Three centers suffice for unbounded loss when the arriving voter triggers an exact block.** Five suffice when the policy waits for its claimed approximation to fail. In either model an adaptive insertion sequence defeats every tie-breaking policy, even one that switches between least-supported-center deletion (LSC) and the two versions of GreedyCapture on Current Centers (GCCC) at each swap. For any fixed budget at least as large as the stated bound and any finite factor, a finite metric can be fixed before play.

## Question and answer

Evi Micha, Satish Panda and Vasilis Varsamis ask in [§3, pp. 6–7](https://arxiv.org/pdf/2612.10239v1#page=7) of [*Dynamic Consistent Proportionally Fair Clustering*](https://arxiv.org/abs/2612.10239v1) whether suitable tie breaking gives constant proportional fairness throughout insertions. They also conjecture at least logarithmic loss for truncated GCCC. Their Theorem 3.2 gives linear loss for particular tie choices in LSC and growing GCCC.

The paper describes how to discard a center once a new one has been proposed. It leaves open exactly when to intervene. We prove [two precise statements](PROOF.md#1-what-changes-on-an-insertion).

* Under the **target trigger** with $k\ge5$, a policy keeps the old set when it still satisfies the claimed approximation. The construction permits an arbitrary proposed site on failure and even lets the policy switch deletion rules.
* Under the **fresh exact trigger** with $k\ge3$, a policy responds to an arriving voter who joins a quota strictly preferring one feasible site. The [three-center construction](PROOF.md#7-three-centers-under-the-fresh-exact-trigger) forces a unique fresh proposal and handles all three rules together. This reading permits earlier exact blocks created by a deletion to persist, as can occur in the [incremental argument in Appendix A](https://arxiv.org/pdf/2612.10239v1#page=29).

Both statements allow distinct points. They address the specified reactive rules. The analysis allows the stream to depend on the current centers. It leaves other intervention rules and unrestricted recourse-one policies outside the scope of this result.

## Key idea

For the fresh exact trigger we put four groups in each of two copies. Three groups strictly prefer the next site. Which three changes with the step. The capture rules protect that same site using three fixed groups instead. With one spare slot, at least one copy can always advance.

For the target trigger the two copies each have a moving pair of centers. The remaining fifth slot can shield the preceding site in at most one copy. Advance an unshielded copy and force four sites to survive the deletion. After finitely many stages one copy is left with a full quota of voters far from the chosen centers and very close to a common alternative.

## Prior work

The [public TeX source of v1](https://arxiv.org/src/2612.10239v1) includes a commented theorem at lines 410–413 of `arxiv.tex` and two proof attempts around lines 2140–2346 claiming tie-independent logarithmic loss for the two GCCC variants. Lines 2089–2094 also consider LSC with a prescribed approximation factor, a proposal at a violating group and unfavorable ties. We credit these earlier ideas. Those drafts are absent from the rendered paper. Our proof is independent of them. The result here gives unbounded loss even at fixed $k$ and also treats LSC.

Searches on 11–12 December 2026 covered the paper identifier and title, author pages, the [EC program](https://ec26.sigecom.org/program/accepted-papers/), preprints, citations, public forums and GitHub, including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md), [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). We found no earlier matching fixed-budget result. A follow-up on 12 December also checked for results on three centers with switching. The live arXiv record still listed v1. Search coverage is incomplete, especially for recent citations and forum comments.

## Verification

[`FiveCenters.Padded.distinct_centers`](../../lean/PaddedDefeat.lean) proves the **target-trigger** result for every $k\ge5$ and every real $A\ge1$, with distinct voter locations. It fixes a finite metric and initial voters before quantifying over all initial committees and permitted responses. Each later insertion is a fresh point, chosen adaptively. The result includes arbitrary proposed sites and changes of deletion rule.

[ClusterGame.lean](../../lean/ClusterGame.lean) and [ClusterPlay.lean](../../lean/ClusterPlay.lean) prove the underlying five-center game. [PaddedGame.lean](../../lean/PaddedGame.lean) treats the larger metric, assignment and capture conditions. [PaddedProjection.lean](../../lean/PaddedProjection.lean) transfers the comparisons, quota tests and responses. [Section 6](PROOF.md#6-distinct-points-and-every-larger-budget) explains the two ways of separating voters and why the paper's deletion rules satisfy the conditions on formal traces. The correspondence is a written argument.

[ThreeCenters.lean](../../lean/ThreeCenters.lean) proves the phase comparisons, support bounds and quota arithmetic, and a finite strategy in the reduced **fresh exact** game. Its theorem `ThreeCenters.reduced_loss` uses local assignment and capture tests as hypotheses. The metric construction, the realization of those tests by the arrival sequence and the extension to distinct voters and larger budgets in [Section 7](PROOF.md#7-three-centers-under-the-fresh-exact-trigger) are written proofs. The alternative fresh exact examples in Sections 4–5 also remain written.

The five target-trigger modules (61 registered declarations) and the separate three-center module (28 registered declarations) passed clean Lean 4.35.0 builds, fresh imports and kernel replay. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py PaddedDefeat)
(cd lean && lake env python3 -B check.py ThreeCenters)
python3 -B results/dynamic-fair-clustering/verify.py
```

The optional checker uses exact arithmetic for the five-center examples and the new three-center construction, with repeated locations and with separate leaves. The default sizes are 1 through 4, plus a single longer route at size 42. The general proof is independent of these finite tests.
