# Full local stability for ranked committees

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/FullLocal.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

**Deciding whether a fully locally stable committee exists is $\Sigma_2^{\mathrm P}$-complete.** Hardness persists when the input includes an ordinarily locally stable committee and the electorate size is divisible by the number of seats plus one.

Aziz, Elkind, Faliszewski, Lackner and Skowron ask about this problem [just before Section 6](https://arxiv.org/pdf/1701.08023#page=20) of *The Condorcet Principle for Multiwinner Elections: From Shortlisting to Proportionality*. Under [Definition 3](https://arxiv.org/pdf/1701.08023#page=8), more than $\ell n/(k+1)$ voters can block a committee of size $k$ with a common proposal of $\ell$ names. Each of those voters must be able to match the proposal to their best $\ell$ winners, improving at least one rank without worsening any. The proposal can retain winners. The election has $n$ explicit strict rankings.

The authors' Theorem 5 settles verification of a given committee. For existence, the new reduction lets a committee choose a truth assignment. It arranges that a canonical committee passes every proposal size except possibly one. At that size a blocking group must exhibit a satisfying extension of the chosen assignment. The blocking group exceeds the quota by one voter.

[Section 6 of the proof](PROOF.md#6-a-distinction-between-two-definitions) separates the original rule from a lexicographic core test with a Hare quota. Neither implies the other for a given committee.

## Verification

The [Lean module](../../lean/FullLocal.lean) formalizes support by a bijection onto a top subset of winners. It proves the outsider, favorite, rank and prefix restrictions, singleton support and the incompatibility of strict improvements in opposite orders. Its final theorem `FullLocal.critical_iff` proves the equivalence between a compatible transversal clique and the critical support test under the stated layer, rotation and vote-count conditions. The construction of the ballots, the derivation of those conditions from the ballots, the bounds at other sizes and the complexity reduction are in the written proof.

From the repository root, run `(cd lean && lake env python3 -B check.py FullLocal)` to check the formal statements.

In this directory run `python3 -IB verify.py` with Python 3.10 or later. It checks the two separating examples, cross-checks rank tests on 2,446 small comparisons, and tests six committees across three profiles with 60 seats and 170,800 voters each. It generates all improving proposals for the nonsignal voters, then uses the total mass of the remaining voters to bound which other proposals need examination. It also exercises ties and 18 changes to forced seats. These are finite tests of the construction.
