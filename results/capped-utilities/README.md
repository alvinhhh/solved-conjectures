# Unique utilities under project funding caps

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/CappedUtilities.lean) · [Exact examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**Yes.** For fixed valuations in Kroer and Peters’ capped public-goods program, every optimal contribution matrix gives every participant the same utility. In one [example](PROOF.md#exact-examples-and-the-role-of-scaling), the funding vector changes from $(1,1,2)$ to $(1,2,1)$ while the utility vector stays at $(10,15)$.

The midpoint of two optima reveals a common set of contribution shares. Each project whose funding changes is strictly between zero and its cap at the midpoint. A participant who values such a project spends their full budget and has the same value per unit of contribution on every such project. The difference in their utilities is therefore proportional to the difference in their total spending, which is zero.

## Question and scope

Christian Kroer and Dominik Peters, [*Computing Lindahl Equilibrium for Public Goods with and without Funding Caps*](https://doi.org/10.1145/3848506), [§5.1, Program (16), pp. 24–25](https://arxiv.org/pdf/2503.16414v3#page=24), [first technical question in the conclusion, p. 34](https://dominik-peters.de/publications/lindahl-journal.pdf#page=34).

The budgets are positive reals. The program uses upper bounds on spending, so some participants may have money left over. Each project may have a positive finite cap or no cap. The authors require every nonzero valuation to exceed one. This normalization matters, as the proof’s last example shows. The comparison uses the same normalized values in both solutions. The result concerns optimizers of Program (16). The set of all Lindahl equilibria can be larger, as [Example 5](https://arxiv.org/pdf/2503.16414v3#page=30) illustrates.

## Prior work

Kroer and Peters prove the connection to Lindahl equilibrium in Theorem 8. The utility question for the uncapped setting was already known. Tao and Zheng’s [*Fisher Meets Lindahl*](https://arxiv.org/pdf/2511.04572#page=42) lists funding caps as a further direction. [*Approximating the Core*](https://arxiv.org/pdf/2612.10875#page=9) also uses the equilibrium literature. Neither provided an answer to this uniqueness question.

Searches on 11 December 2026 (Pacific time) covered both authors’ publication lists, the paper’s revisions, OpenAlex citing records for the conference and journal versions, arXiv, DataCite, public GitHub files and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md). Terms included the paper identifier, the wording of the question, utility uniqueness, capped public goods, Lindahl equilibrium and Shmyrev’s program. No prior answer surfaced. The searches may miss unindexed or differently worded results.

## Verification

The main theorem [`CapProgram.unique_utilities`](../../lean/CappedUtilities.lean) proves equality of the full utility vectors given any two optimal solutions. Zero-valuation entries are fixed at zero, and zero payments contribute zero even on entirely unfunded projects. `CapProgram.admissible_iff` formally reduces missing caps to redundant finite bounds. The theorem permits finite sets of any size and does not need a lower bound on total cap capacity or a nonempty support assumption. The short existence argument and illustrative certificates are separate from the formal uniqueness theorem.

All 19 registered declarations were rebuilt and replayed with Lean 4.35.0. They use only `propext`, `Classical.choice` and `Quot.sound`. From the repository root with [the pinned dependencies](../../lean/README.md) and Python 3.10 or later, run

```sh
(cd lean && lake env python3 -B check.py CappedUtilities)
python3 -B results/capped-utilities/verify.py
```

The optional checker uses rational arithmetic and exact logarithm identities. It certifies five pairs of distinct global optimizers, including changes in which projects receive funding, then checks ten cases that should be rejected. The general proof is independent of these examples.

AI systems derived the argument, formalized it and independently checked the result.
