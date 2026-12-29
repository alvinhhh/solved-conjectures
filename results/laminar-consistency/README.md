# Consistency fails even when every laminar part has a seat

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/LaminarAnswer.lean) · [Exact check](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

Can an approval-based committee rule be consistent and satisfy laminar proportionality when every recursive subproblem must have at least one seat? Papasotiropoulos and Schierreich leave this open [after Theorem 8](https://arxiv.org/pdf/2612.37812v1#page=16).

**No.** With 66 candidates and 65 seats, two ways of partitioning the very same electorate force different unique winners. This holds even when the rule may return ties and may depend on voter and candidate identities.

## Why two partitions matter

When two elections have any winning committee in common, consistency requires their combined election to return exactly the common winners. The difficulty is that on a laminar election the rule may choose just one of several acceptable committees.

Start with five pairs of elections. In each pair the rule can omit one of two candidates on each side. Select one winning committee in each election. The two selected omissions have only four possible combinations, so the same combination occurs at two indices. Add elections with a uniquely determined winner on each side. The [construction](PROOF.md#balance-of-the-two-sums) balances every ballot count, and the [voter labels](PROOF.md#fixing-voter-labels-before-choosing-the-pair) fit both partitions without changing any of the four elections already chosen.

## Scope and sources

The ambient candidate set is fixed. In each recursive part only candidates approved in that part are available. For the positive-seat convention see [Peters and Skowron, Definitions 2–3, February 2024 version](https://dominik-peters.de/publications/laminar.pdf#page=10). In particular the common-candidate step requires a nonunanimous remainder. This is [Definition 7 of the question paper](https://arxiv.org/pdf/2612.37812v1#page=5) restricted to positive seat counts. Its Theorem 8 already proves incompatibility when zero-seat branches are allowed. Peters and Skowron had ruled out welfarist rules.

Searches by title, identifier and axiom names, including public problem and solution collections, found no earlier answer to the positive-seat question. The question is recent and priority is uncertain.

## Verification

From the repository root, using the [pinned Lean project](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py LaminarAnswer)
python3 -IB results/laminar-consistency/verify.py
```

The written argument is independent of the program. The standard-library checker uses integer voter counts. It reconstructs the laminar committees, checks 935 auxiliary elections and their images for each of 40 choices of indices and omissions, and checks both the ballot totals and the available labels.

[`LaminarConsistency.impossible`](../../lean/LaminarAnswer.lean) proves the contradiction for any rule on the labelled subelectorates. It assumes consistency on disjoint electorates. It requires nonempty outcomes and proportionality only for laminar elections with 65 seats. Some intermediate unions need not be laminar.

Each voter has a ballot type and a distinct slot. Any rule on indexed voters restricts to these profiles by fixing one voter identity for each type and slot. A rule on ballot multisets is a special case. Only the [proportionality condition](../../lean/LaminarModel.lean) depends just on counts. A split of a count into two numbers is realized by partitioning the voters of that type between the children. In the other direction, counting voters at each node of a labelled tree gives the same recursion. This explains how the formal model applies even to rules that distinguish voters with identical ballots.

The formal proof constructs the [initial trees](../../lean/LaminarStart.lean), bounds their possible winners by a [weighted ballot inequality](../../lean/LaminarPayment.lean), and builds the [935 rotations](../../lean/LaminarRotations.lean). It verifies the proportionality conditions for every auxiliary election and proves that its winner is forced. These facts discharge the hypotheses of the [labelled consistency argument](../../lean/LaminarConsistency.lean).
