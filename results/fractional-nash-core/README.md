# Voter utility is unique in the fractional Nash core

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/Nash.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Yes.** Any two fractional Nash core solutions of the same approval election give each voter the same total fraction of approved candidates. This holds even when the solutions use different weights. The selected candidates and weighted utilities can change, as the [two-voter example](PROOF.md#exact-boundary-example) illustrates.

The proof compares each solution’s personalized prices against the other’s. Two logarithmic inequalities must both be equalities. On a candidate whose selected fraction changes, both weights must equal one. Subtracting each voter’s budget equations now gives equality of unweighted utilities.

## Question and prior work

Ashish Goel, Zhihao Jiang and Chenghan Zhou, [*Nash Core in Multiwinner Election*](https://arxiv.org/abs/2609.00486v1), 2026, [§6, first conjecture on p. 26](https://arxiv.org/pdf/2609.00486v1#page=26). This is the unnumbered fractional uniqueness question. Their [Definition 3](https://arxiv.org/pdf/2609.00486v1#page=4) requires a capped committee to maximize weighted log welfare even against nonnegative comparison vectors whose individual entries exceed one. Their Theorem 1 gives a proportional payment description. We derive the needed price conditions directly from the optimization and compare solutions across different weights.

[Becker, Greger and Peters](https://arxiv.org/abs/2609.11912v2) address existence of discrete core committees. [Kroer and Peters](https://arxiv.org/pdf/2503.16414v3#page=34) ask a broader question about utilities at optima of a capped public-goods program. The proof here addresses the fractional Nash core question directly. It requires no existence theorem or coalition-size restriction and makes no discrete-core claim.

On 11 December 2026 (Pacific time), searches covered arXiv revisions, author bibliographies, OpenAlex and Semantic Scholar citing records, DataCite, GitHub files and issues, and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md). Queries used the title, preprint number, fractional Nash core, voter utility uniqueness, Lindahl equilibrium and funding caps. No earlier proof of this conjecture surfaced. New and unindexed work may be missing.

## Verification

[Nash.utility_unique_withBot](../../lean/Nash.lean) covers real budgets, nonempty approval ballots and the authors’ log-zero convention using a bottom value for minus infinity. It allows independent candidate weights for the two solutions. For a positive budget, the uniform comparison vector proves finite incumbent welfare. At budget zero every feasible allocation vanishes. The result is vacuous if there are no voters.

The more general `Nash.Core.unique` allows any nonnegative linear valuations at positive budget when both weighted log objectives are finite. The verified theorems use only `propext`, `Classical.choice` and `Quot.sound`.

Run from the repository root with [the pinned Lean environment](../../lean/README.md) and Python 3.10 or later.

```sh
(cd lean && lake env python3 -B check.py Nash)
python3 -B results/fractional-nash-core/verify.py
```

The optional rational check considers three candidates, one to three voters, half-unit allocation steps and four choices of weight for each fully selected candidate. It certifies optimality using the price inequalities and compares 3,711 pairs of solutions. The proof for arbitrary finite elections is independent of these tests.

AI systems derived the proof, wrote the formalization and independently checked the argument.
