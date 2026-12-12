# Tie breaking cannot rescue three reactive clustering rules

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean model](../../lean/ClusterGame.lean) · [Lean theorem](../../lean/ClusterPlay.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 12 December 2026 UTC**

**Five centers already suffice for unbounded approximation loss.** For every fixed $k\ge5$ and every claimed finite factor, an adaptive sequence of insertions defeats least-supported-center deletion (LSC) and both versions of GreedyCapture on Current Centers (GCCC) under either of two reactive update conventions. This holds for every tie-breaking policy. The finite metric and the stream length may depend on the factor.

## Question and answer

Evi Micha, Satish Panda and Vasilis Varsamis ask in [§3, pp. 6–7](https://arxiv.org/pdf/2612.10239v1#page=7) of [*Dynamic Consistent Proportionally Fair Clustering*](https://arxiv.org/abs/2612.10239v1) whether suitable tie breaking gives constant proportional fairness throughout insertions. They also conjecture at least logarithmic loss for truncated GCCC. Their Theorem 3.2 gives linear loss for particular tie choices in LSC and growing GCCC.

The paper describes how to discard a center once a new one has been proposed. It leaves open exactly when to intervene. We prove [two precise statements](PROOF.md#1-what-changes-on-an-insertion).

* Under the **target trigger** a policy keeps the old set when it still satisfies the claimed approximation. The construction permits an arbitrary proposed site on failure and even lets the policy switch deletion rules.
* Under the **fresh exact trigger** a policy responds to an arriving voter who joins a quota strictly preferring one feasible site. Each of the three rules separately fails. The two proofs use different configurations. This reading permits earlier exact blocks created by a deletion to persist, as can occur in the [incremental argument in Appendix A](https://arxiv.org/pdf/2612.10239v1#page=29).

Both statements allow distinct points. They address the specified reactive rules. The analysis allows the stream to depend on the current centers. It leaves other intervention rules and unrestricted recourse-one policies outside the scope of this result.

## Key idea

Two copies each have a moving pair of centers. The remaining fifth slot can shield the preceding site in at most one copy. Advance an unshielded copy and force four sites to survive the deletion. After finitely many stages one copy is left with a full quota of voters far from the chosen centers and very close to a common alternative.

## Prior work

The [public TeX source of v1](https://arxiv.org/src/2612.10239v1) includes a commented theorem at lines 410–413 of `arxiv.tex` and two proof attempts around lines 2140–2346 claiming tie-independent logarithmic loss for the two GCCC variants. Lines 2089–2094 also consider LSC with a prescribed approximation factor, a proposal at a violating group and unfavorable ties. We credit these earlier ideas. It is absent from the rendered paper, and our argument does not rely on the attempts. The result here gives unbounded loss even at fixed $k$ and also treats LSC.

Searches on 11–12 December 2026 covered the paper identifier and title, author pages, the [EC program](https://ec26.sigecom.org/program/accepted-papers/), preprints, citations, public forums and GitHub, including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md), [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/a4243b7a6bd98ff5eca6f6f199fdb8757e2d782f) and [mjkang-estrella/math](https://github.com/mjkang-estrella/math/tree/f7d0080a4ca602f95060c899ecca13a087e0414c). We found no earlier matching fixed-budget result. Search coverage is incomplete.

## Verification

[`FiveCenters.five_centers`](../../lean/ClusterPlay.lean) proves the target-trigger result at $k=5$ for every real $A\ge1$, including the finite metric, initial forcing, individual arrivals, fair prefixes, all permitted responses and finite adversarial failure. The model counts voters separately at coincident locations. [`NearestAssignment` and `GCTrace`](../../lean/ClusterGame.lean) give necessary conditions for the two kinds of deletion. The trace records removed groups, their capturing sites and the earlier-radius constraint for every omitted candidate. The proof covers all traces satisfying those conditions. The correspondence from the paper's pseudocode to those conditions, the distinct-location and larger-budget extensions, and the two fresh-exact arguments are written proofs.

Both modules and 34 registered declarations passed a clean Lean 4.35.0 build, fresh import and kernel replay. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py ClusterGame ClusterPlay)
python3 -B results/dynamic-fair-clustering/verify.py
```

The optional checker uses exact arithmetic for both trigger conventions with repeated and distinct voters. The default sizes are 1 through 4. These checks illustrate the proof and are not needed to extrapolate a bound.

AI systems derived the argument, formalized the target-trigger construction and independently checked the result.
