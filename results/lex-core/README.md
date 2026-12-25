# Verifying the committee core on restricted domains

[Catalogue](../../README.md) · [Strict rankings](PROOF.md) · [Candidate intervals](CI.md) · [Voter intervals](VI.md) · [Lean theorems](../../lean/LexCore.lean)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Pierczyński and Skowron ask in [Question 2](https://arxiv.org/pdf/2108.01987#page=19) how hard it is to verify whether a given committee belongs to the core under the standard lexicographic extension. We consider discrete committees, explicit ballots and a nonempty blocking coalition. With $n$ voters and $k$ seats, a group $S$ can propose $T$ if $n|T|\le k|S|$. Every member of the group must strictly prefer the proposal.

| Ballots | Complexity of verification | Proof |
| --- | --- | --- |
| Strict rankings, even with a common favorite | coNP-complete | [Common prefix](PROOF.md#2-the-common-prefix-forces-unanimous-support) |
| Recursively single-top-crossing strict rankings | Polynomial time | [Active names and a bounded gap](PROOF.md#3-the-price-of-an-active-set) |
| Single-peaked or single-crossing strict rankings | Polynomial time | [Shorter algorithms](PROOF.md#7-shorter-algorithms-on-two-ordinary-domains) |
| Approval, each voter approves an interval of candidates | coNP-complete | [Reduction from Max-Cut](CI.md) |
| Approval, each candidate is approved by an interval of voters | coNP-complete | [Reduction from exact interval coverage](VI.md) |

A common favorite suffices for the original single-top-peaked, single-top-crossing and top-monotonic restrictions. Requiring single-top-crossing after **every** candidate deletion gives the polynomial case. Its algorithm recovers a sequence of favorite names from nested voter sets and remembers just the last five names and one bit. It needs no witnessing order.

The two interval results are separate. Neither proof requires both interval conditions simultaneously. Both give hardness for linearly consistent approvals and hence for seemingly single-crossing approvals by [Proposition 3 and the discussion that follows](https://arxiv.org/pdf/2108.01987#page=11). The voter-interval argument uses [Alimi, Mömke, Popa and Ruderer, Lemmas 12 and 13](https://arxiv.org/pdf/2611.04889#page=13). It converts a size constraint enforced by their exact-coverage tests into a blocking threshold.

For unrestricted weak orders, hardness was already known from approval ballots by [Brill, Gölz, Peters, Schmidt-Kraepelin and Wilker, Theorem 5.3](https://arxiv.org/pdf/1911.08365#page=13). The strict reduction adapts the Pareto comparison in [Aziz, Lang and Monnot, Theorem 2](https://arxiv.org/pdf/1803.06644#page=8). The common prefix forces a blocking coalition to include every voter.

## Verification

From the repository root run `(cd lean && lake env python3 -B check.py LexCore)`.

The [Lean module](../../lean/LexCore.lean) checks the strict-ranking construction. `LexCore.blocked_iff_hits` equates a block in the constructed election with a hitting set of the required size. Two-element rows give Vertex Cover. `LexCore.blocked_iff_score` proves the symmetric-difference score test. `LexCore.no_reverse_three` proves the axis obstruction under the stated ranking assumptions, and `LexCore.first_charge` proves the local counting rule under the gap hypothesis.

The written proof connects these facts to the recursive domain and proves the path algorithm, its running time and the two shorter algorithms. The approval reductions, external results and complexity classifications are also written arguments.

The following finite checks use only Python 3.10 or later and its standard library.

* [verify.py](verify.py) checks 98 graph instances and compares the ordinary-domain algorithms against literal blocking on 2,261 single-peaked and 2,865 single-crossing committee tests.
* [check_recursive.py](check_recursive.py) checks the recursive condition under candidate deletion and compares path scores with exhaustive proposals on 3,762 committees across 251 profiles.
* [check_ci.py](check_ci.py) compares maximum cuts with direct blocking in 205 candidate-interval elections on 71 graphs.

```sh
python3 -IB verify.py
python3 -IB check_recursive.py
python3 -IB check_ci.py
```
