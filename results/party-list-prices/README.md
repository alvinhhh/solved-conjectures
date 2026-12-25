# Four projects with no Phragmén price equilibrium

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/PartyPrices.lean) · [Exact check](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

Can one always choose a tie order under which the projects in a party-list budgeting game have a pure Nash equilibrium? Faliszewski et al. conjectured an algorithm to find both the order and the prices [after Proposition 5](https://arxiv.org/pdf/2407.18092v2#page=8). The [conference paper](https://proceedings.neurips.cc/paper_files/paper/2025/file/6eb655da59bf93db6ad09582536c776c-Paper-Conference.pdf#page=5) lists this case as conjectural.

**No.** Give the two projects supported by 78 voters a delivery cost of 40 each. Give two other projects separate groups of 9 and 55 voters and delivery costs of 8.95 and 55. With a budget of 100, every price vector admits a profitable deviation under every fixed tie order.

The two projects sharing voters would have to quote the same price. If that price or the nine-voter project's price is high enough, the nine-voter project can ask for more before the second purchase. Otherwise the second project can raise its price by 0.1 and still fit.

## Verification

[Use the pinned Lean project](../../lean/README.md) and run from the repository root

```sh
(cd lean && lake env python3 -B check.py PartyPrices)
python3 -IB results/party-list-prices/verify.py --all
```

`PartyPrices.no_nash` quantifies over the four real reports, project priorities and funded sets. The formal game uses hundredths of a unit. Its `Run` predicate processes each project's affordability time by comparing its bid plus all earlier purchases with the budget. The [proof](PROOF.md#proof) explains how these times follow from the three disjoint electorates. `Outcome` preserves project identities when a deviation changes which of the two same-party projects comes first. No numerical search is used in the Lean proof. The module uses Lean 4.35.0 with Mathlib. Its audited theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The optional standard-library program checks all 24 tie orders directly with `--all`. Its default uses the symmetry swapping the two equally costly projects. It divides the space of reports into regions with a fixed purchase history. For each possible deviation history, eliminating the new price gives a system of linear inequalities on the original reports. The program checks that profitable deviations cover the entire space, retaining strict inequalities at tie boundaries. It checks infeasible regions by nonnegative combinations of constraints.

## Related work

The source proves existence in the party-list case with zero delivery costs and gives a counterexample with overlapping ballots. This instance has disjoint parties and positive delivery costs. [Project Submission Games](https://arxiv.org/abs/2508.09741) studies the choice of projects to submit. Here projects themselves choose their reported costs.

Searches by title, identifier, rule and delivery costs, including recent public problem and solution collections, did not locate an earlier answer to this conjecture. Some metadata requests timed out. Priority remains unconfirmed.
