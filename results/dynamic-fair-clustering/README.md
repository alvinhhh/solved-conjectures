# Tie breaking cannot rescue three reactive clustering rules

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Both Lean theorems](../../lean/CaptureGames.lean) · [Formal construction](FORMAL.md) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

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

Searches on 11–12 December 2026 covered the paper identifier and title, author pages, the [EC program](https://ec26.sigecom.org/program/accepted-papers/), preprints, citations, public forums and GitHub, including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md), [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). We found no earlier matching fixed-budget result. A further search on 12 December covered the title, identifier, GCCC terminology and three centers with switching, including the [reference updates](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e) and [Flare updates](https://github.com/FlareZ123/sniper/tree/14549a206191c1b1dd8daf5097b1d141014b6f1e). The live arXiv record still listed v1. Search coverage is incomplete, especially for recent citations and forum comments.

## Verification

[CaptureGames.lean](../../lean/CaptureGames.lean) proves both statements in full. [The formal construction](FORMAL.md) gives the exact metric, order of arrivals, trigger predicates and deletion rules.

* `ThreeCenters.Fresh.fresh_obstruction` covers every $k\ge3$ under the fresh exact trigger. The proof starts with $k$ distinct seeds, constructs the preparation and all subsequent arrivals, and proves the support tests. [`fresh_exact`](../../lean/FreshGame.lean) also records the unique proposal at each trigger and its support counts on both sides of the insertion.
* `FiveCenters.Padded.target_obstruction` covers every $k\ge5$ under the target trigger. The [projection](../../lean/CaptureProjection.lean) connects actual assignments and ordered capture events to the five-center argument.
* In both statements the finite instance precedes the policy's initial choice. [Every internal node](../../lean/CaptureTrees.lean) has a legal response and covers all permitted responses. Every terminal node has a fairness violation. [Each of the three rules](../../lean/CaptureExistence.lean) can complete a deletion. The alternative examples of §§4–5 and the particular shortest-path implementation in §7 are written illustrations. The two formal proofs use integer metrics.

The combined proof has 30 modules and 416 registered declarations. The pinned Lean 4.35.0 check rebuilds them, imports the results in a fresh process, audits the dependencies of the registered declarations and replays each module in the kernel. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py CaptureGames)
python3 -B results/dynamic-fair-clustering/verify.py
python3 -B results/dynamic-fair-clustering/check_fresh.py
```

[The first optional checker](verify.py) tests the examples in the written proof. [The second](check_fresh.py) tests the integer metric, the altered order of arrivals, the choices of omitted site and both capture modes in the fresh game. Neither checker is a premise of the formal results.
