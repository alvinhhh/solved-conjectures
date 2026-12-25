# Consistency fails even when every laminar part has a seat

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/LaminarConsistency.lean) · [Exact check](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Can an approval-based committee rule be consistent and satisfy laminar proportionality when every recursive subproblem must have at least one seat? Papasotiropoulos and Schierreich leave this open [after Theorem 8](https://arxiv.org/pdf/2612.37812v1#page=16).

**No.** With 66 candidates and 65 seats, two ways of partitioning the very same electorate force different unique winners. This holds even when the rule may return ties and may depend on voter and candidate identities.

## Why two partitions matter

When two elections have any winning committee in common, consistency requires their combined election to return exactly the common winners. The difficulty is that on a laminar election the rule may choose just one of several acceptable committees.

Start with five pairs of elections. In each pair the rule can omit one of two candidates on each side. There are only four pairs of omissions, so two pairs of elections agree. Add elections with a uniquely determined winner on each side. The [construction](PROOF.md#balance-of-the-two-sums) balances every ballot count, and the [voter labels](PROOF.md#fixing-voter-labels-before-choosing-the-pair) fit both partitions without changing any of the four elections already chosen.

## Scope and sources

The ambient candidate set is fixed. In each recursive part only candidates approved in that part are available. For the positive-seat convention see [Peters and Skowron, Definitions 2–3, February 2024 version](https://dominik-peters.de/publications/laminar.pdf#page=10). In particular the common-candidate step requires a nonunanimous remainder. This is [Definition 7 of the question paper](https://arxiv.org/pdf/2612.37812v1#page=5) restricted to positive seat counts. Its Theorem 8 already proves incompatibility when zero-seat branches are allowed. Peters and Skowron had ruled out welfarist rules.

Searches by title, identifier and axiom names, including public problem and solution collections, found no earlier answer to the positive-seat question. The question is recent and priority is uncertain.

## Verification

From the repository root, using the [pinned Lean project](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py LaminarConsistency)
python3 -IB results/laminar-consistency/verify.py
```

The written argument is independent of the program. The standard-library checker uses integer voter counts. It reconstructs the laminar committees, checks 935 auxiliary elections and their images for each of 40 choices of indices and omissions, and checks both the ballot totals and the available labels.

Lean proves the pigeonhole argument, the consistency argument for labelled electorates, the assignment of the ten initial electorates, and the exact ballot balance. Each voter is a ballot paired with a slot. The two Boolean sides encode $U,V$. Each candidate in $X,Y$ is indexed by a Boolean, and a linked ballot adds the member opposite the omitted one.

The theorem `LaminarConsistency.no_consistent_rule` takes as hypotheses the admissible winning omissions on the ten initial elections and the existence of a schedule with the indicated column counts and forced winners on each row. The [proof](PROOF.md#auxiliary-elections) supplies these hypotheses outside Lean. Among the 935 rotations, a given member of $F$ occurs in $L$ on 340 rows. A member of $S$ occurs in $K,J$ on 0 and 748 rows respectively, and a member of $G$ on 660 and 22 rows. The recursive laminar axiom and the construction of the rotations are outside the formal theorem.
