# A three-arm counterexample to the conditional-maximum policy

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/MirPolicy.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

**The proposed policy is suboptimal.** Its unique first choice yields $181/64$. Reversing the priority of the two negative-mean arms gives $183/64$.

## Question

Gal Bahar, Omer Ben-Porat, Kevin Leyton-Brown and Moshe Tennenholtz, [Near-Linear MIR Algorithms for Stochastically-Ordered Priors](https://arxiv.org/abs/2502.12766), 2025, [§6.1, Conjecture 1](https://arxiv.org/html/2502.12766v2#S6.SS1). Without stochastic ordering, does pairing an arbitrary positive-mean arm with the negative-mean arm of highest conditional-maximum score give an optimal policy in the Goal MDP?

[The proof](PROOF.md) separates two events. Success of a positive-mean arm earns the same maximum under either policy, yet this reward can reverse the proposed ranking. Restricting the maximum to the negative-mean arms gives an optimal rule for exactly two such arms, with any positive number of positive-mean arms. A second example shows why this correction fails for three negative-mean arms.

## Prior work

The score appears in [Learning under Invariable Bayesian Safety, Proposition 13](https://arxiv.org/html/2006.04497#A6), and [Proposition 15 of the later preprint](https://arxiv.org/html/2502.12766v2#A6) for one positive-mean arm. The proof explains the difference between the displayed score and the exchange argument. The conjecture for arbitrary instances already appears as [Conjecture 6.1 in version 1](https://arxiv.org/html/2502.12766v1#S6.SS1). The example respects independence and lies outside the paper’s stochastic-order guarantee.

Searches on 31 December 2026 covered both preprints, the [proceedings record](https://doi.org/10.1007/978-3-032-03639-1_21), citing work, author and title variants, discussions and public solution catalogues. No earlier counterexample to the displayed index was located. This search cannot exclude unindexed work.

## Verification

[MirPolicy.counterexample](../../lean/MirPolicy.lean) proves the finite disproof, including the product law, index comparison, admissible actions, stopping and payoff calculations, recursive values and strict gain. Both policies use rational portfolios, so the better policy is also feasible when arbitrary real probabilities are allowed. No optimality computation is needed to disprove the claim.

Optimality of the alternative in this example, the general two-negative-arm rule and the four-arm limitation are proved in writing. The [exact checker](verify.py) independently evaluates all feasible vertices in every state of the first problem and sums over paths and product outcomes for both examples.

From the repository root with the [pinned Lean environment](../../lean/README.md), run

```sh
python3 -IBO results/mir-index/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py MirPolicy
```
