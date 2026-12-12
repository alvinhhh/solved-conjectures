# Convergent price and funding updates for capped public goods

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean model](../../lean/CappedDynamics.lean) · [Convergence lemmas](../../lean/Extragradient.lean) · [Numerical examples](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

**A first-order method for public goods with funding caps converges to a Lindahl equilibrium.** It reports a feasible allocation and personalized prices at every step. The full sequence converges to one equilibrium pair, so there is no need to average the outputs.

The method maintains one number per participant and one per project. Each participant’s number discounts their valuations across all projects. Normalizing the discounted values on a project gives its personalized prices, even when its current funding is zero. Two evaluations of prices and spending, together with coordinatewise clipping, give the next state. A separate scaling of the reported allocation keeps every participant within budget.

## Research direction and scope

Christian Kroer and Dominik Peters ask for a first-order method or natural dynamics in the capped setting in the [second technical question on p. 34](https://arxiv.org/pdf/2503.16414v3#page=34) of [*Computing Lindahl Equilibrium for Public Goods with and without Funding Caps*](https://doi.org/10.1145/3848506). We address the first-order question under [Definition 1, p. 7](https://arxiv.org/pdf/2503.16414v3#page=7).

Budgets are positive reals and valuations are nonnegative and linear. Every project has a supporter and may have a positive finite cap or no cap. The method allows participants who value nothing and instances in which the caps prevent spending the entire budget. An agent’s comparison bundles face the original caps and that agent’s personalized budget, with no aggregate budget restriction. Prices sum to one even on unfunded projects and vanish on zero valuations.

The [proof](PROOF.md) specifies every parameter, including a zero start. The result concerns exact real arithmetic. It gives no bit-complexity bound, finite-precision guarantee, uniqueness of the limit across starting states, or incentive guarantee. Internal funding can exceed a budget. Every **reported** allocation is affordable, and utility maximization holds at the limit.

## Prior work

Kroer and Peters provide the [capped entropic program and its equilibrium analysis](https://arxiv.org/pdf/2503.16414v3#page=24). They also discuss conic solvers in §5.5. Peters’ [calculator](https://dominik-peters.de/demos/lindahl/) already uses SCS, and his [Lean development](https://github.com/DominikPeters/optlib/blob/2b8644c60627342b47732f708ec5d0c79c60fd7e/Optlib/Lindahl/ShmyrevCappedKKT.lean#L744) proves equilibrium recovery from optimal contributions. Tao and Zheng’s [*Fisher Meets Lindahl*, §8](https://arxiv.org/pdf/2511.04572v2#page=42) discusses funding caps as a further direction.

We use [Korpelevich’s extragradient method](https://cs.uwaterloo.ca/~y328yu/classics/extragrad.pdf) and the standard entropy and log-sum-exp identity. The contribution here is an explicit smooth formulation on a finite box, the recovery of equilibrium under the original caps and convergence of the resulting price and allocation updates.

On 11 December 2026 (Pacific time) searches covered the paper’s revisions, both authors’ work, OpenAlex citations to the conference and journal papers, public preprints, discussions, GitHub code and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5/CONTENTS.md). Terms included the paper identifier, Lindahl equilibrium, funding caps, dynamics, proportional response, first-order methods, extragradient, Shmyrev and saddle formulations. We found no prior resolution giving such a capped iteration and convergence proof. Searches can miss differently worded or unindexed work.

## Verification

[`Funding.Instance.converges`](../../lean/CappedDynamics.lean) proves feasibility of every report and joint convergence of allocations and prices to a Lindahl equilibrium for the original input. `Funding.Data.converges` allows a range of initial states, normalizations and step sizes. [`BoxVI.exists_solution` and `BoxVI.converges`](../../lean/Extragradient.lean) supply the existence and convergence arguments. The elementary derivative calculation and operation count in the exposition are separate from the formal theorem, which works directly with the explicit field.

All 48 registered declarations in the two modules were rebuilt and replayed under Lean 4.35.0. They use only `propext`, `Classical.choice` and `Quot.sound`. From the repository root with [the pinned dependencies](../../lean/README.md) and Python 3.10 or later, run

```sh
(cd lean && lake env python3 -B check.py CappedDynamics)
python3 -B results/capped-dynamics/verify.py
```

The optional checker runs eleven deterministic problem and starting-state combinations, including a participant with an all-zero valuation row, six doctest examples and six negative controls. It checks supplied equilibrium certificates and computes individual demands by fractional knapsack. The eleven convergence examples use a larger admissible step and several row normalizations. A separate check reproduces the proof’s first update with its default step. They play no role in the general proof.

AI systems derived the argument, formalized it and independently checked the result.
