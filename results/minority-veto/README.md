# When can a minority veto without deciding?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Ordered profiles in Lean](../../lean/TopsListAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

Which anonymous, unanimous, winner-monotone tops-only rules attain the upper bound $\lceil n/2\rceil$ on the RAT-degree? [Yoshimura asks this in §3.2](https://arxiv.org/pdf/2611.18282v1#page=10) for $n\ge2$ voters and at least three alternatives. Voters may be indifferent below their unique top.

**Exactly those rules under which every list of fewer than half the ballots either leaves every alternative possible or fixes the winner.** A list that excludes one alternative and leaves at least two possible allows a voter to manipulate safely. One can test the condition using only the outcomes of the rule.

The proof draws on both of Yoshimura’s arguments in [Appendix A](https://arxiv.org/pdf/2611.18282v1#page=19). Applying them to the possibilities after each list yields the characterization. A search through 25 December 2026 found no prior statement of the equivalence. The search was limited.

## Verification

[Lean setup](../../lean/README.md). From the repository root run

```sh
(cd lean && lake env python3 -B check.py TopsListAnswer)
python3 -IB results/minority-veto/verify.py
```

* [`TopsVote.list_answer`](../../lean/TopsListAnswer.lean) proves the equivalence on ordered profiles, assuming anonymity explicitly. The [profile translation](../../lean/TopsProfile.lean) preserves the weak and strict comparisons, the least amount of information needed and the value $n$ when manipulation is impossible.
* [`ratDegree_eq_half_iff_fintype`](../../lean/TopsAnswer.lean) gives the finite-set version on ballot multisets, including a proof of the upper bound. [`manipulable_iff_partial`](../../lean/TopsPartial.lean) characterizes manipulability for each number of observed ballots. The lemmas `exists_safe_of_partial`, `not_safe_of_open` and `not_safe_of_decided` treat individual lists.
* The optional checker compares the criterion to the preference definition on 1,156 small rules. The argument uses the full weak-order domain.
