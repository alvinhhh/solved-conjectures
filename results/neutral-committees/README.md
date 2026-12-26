# A symmetry obstruction to proportional committee selection

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/NeutralRule.lean) · [Finite check](verify.py)

**✅ Fully Lean verified · Unrefereed · 26 December 2026 UTC**

**No anonymous neutral rule satisfying rank-PJR+ always has connected outcomes in rank-PJR+.** Even if the rule and every intermediate committee need only satisfy the weaker rank-JR condition, the answer remains negative.

Chris Dong and Jannik Peters pose the question in [*All's Fair that Ends Fair? Reconfiguring Proportional Committees with Ordinal Preferences*, §5, p. 20](https://arxiv.org/pdf/2612.13647v1#page=20). Their [definitions on pp. 3–4](https://arxiv.org/pdf/2612.13647v1#page=3) permit a rule to return any nonempty set of committees. A connecting path changes one member per step and may pass through committees the rule does not select.

A profile of 54 voters choosing nine members suffices. A permutation of candidate names preserves the rankings up to a permutation of voters. If the rule selects any committee, it must select its image as well. The [swap lemma](PROOF.md#what-a-single-swap-can-change) forces these two committees to lie in different components, **whichever committee the rule chooses**.

## Related results

The row and column construction builds on [Dong, Frank, Peters and Suksompong, Example 2 and Theorem 3.1](https://arxiv.org/html/2504.15157#S4), and [Dong and Peters, Theorem 5.1](https://arxiv.org/pdf/2612.13647v1#page=17), which separates two possible outcomes of the Expanding Approvals Rule. The present obstruction applies to every anonymous neutral selection from the proportional outcomes. It leaves open the optimal approximation factor for connecting arbitrary proportional committees.

## Verification

The [Lean development](../../lean/NeutralRule.lean) represents a strict ranking by its nested prefixes of cardinality $\min(r,m)$ at every rank $r$, where $m$ is the number of candidates. Such a chain adds exactly one candidate at each of the first $m$ ranks and is equivalent to a strict total order. The fixed electorate has 54 voters and the committee size is nine. A rule for all elections would restrict to a rule on this electorate and candidate set.

* `NeutralGrid.prescribed_profile` and `NeutralGrid.transport` construct complete strict rankings with the required symmetry.
* `NeutralGrid.good_of_jr` derives the three necessary conditions from voter-level rank-JR. `NeutralGrid.lost_line` and `NeutralGrid.separated` prove the swap obstruction for arbitrarily long walks.
* `NeutralGrid.symmetric_obstruction` combines these facts. `NeutralGrid.no_connected_jr` and `NeutralGrid.no_connected_plus` rule out anonymous neutral nonempty rules with the stated connectivity properties.

The impossibility proof does not need a particular elected outcome. The written proof and [checker](verify.py) additionally give one explicit rank-PJR+ committee, fixing the fourth positions of the private voters for this purpose.

Run `python3 -IB verify.py` or `python3 -IBO verify.py` with Python 3.10 or newer. The checker constructs all 54 strict rankings on 2,958 candidates and checks their symmetry and the quota assignment. It also enumerates a graph that keeps the six line choices and whether each of the nine cells has a selected local candidate. Every genuine rank-JR path projects to a walk in this graph, possibly with repetitions. The graph allows extra states and moves. None of its 164 states reaches its image, even with those extra possibilities. Its 11 components describe this relaxation only.
