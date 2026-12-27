# Rank-PJR+ exchanges on a single-peaked axis

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/PeakExchange.lean) · [Exact checks](verify.py) · [Detours](DETOURS.md)

**✅ Fully Lean verified · Unrefereed · 27 December 2026 UTC**

The verification covers the existence, connectivity and path-length theorem.

[Dong and Peters, §7, p. 21](https://arxiv.org/pdf/2612.13647v1#page=21) ask whether committees satisfying rank-PJR+ can be reconfigured on restricted preference domains. **On every strict single-peaked profile the answer is yes.** For $n\ge1$ voters, $m$ candidates and $1\le k\le m$ seats, a qualifying committee exists and any two are joined by at most $2k^2(m-1)+k$ exchanges. Each exchange replaces one winner with one outsider and preserves exact rank-PJR+.

The candidates have a common linear order. Every voter's first $r$ names form an interval in that order at every rank $r$. The voters need no common ordering. Following [Brill and Peters](https://arxiv.org/abs/2302.01989), if $\ell n/k$ or more voters share an **unelected** name in their top $r$, their combined top sets must contain at least $\ell$ winners. This is required for every group, every rank and each integer $1\le\ell\le k$.

The difficulty is that removing a winner can make a new demand active. The proof fixes one required name at a time. To install it, try moving each unfixed winner to the first vacancy toward that name. If all moves fail, the groups blocking them collectively need more voters than exist. The count uses the geometry of intervals and the nesting of each voter's top sets across ranks.

This question differs from [ordinary rank-PJR on a candidate axis](../committee-line/README.md) and [local stability with single-crossing voters](../committee-crossing/README.md). [Dong, Frank, Peters and Suksompong, Theorem 5.1](https://arxiv.org/pdf/2504.15157v1#page=17) obtain shortest paths for JR in the candidate-interval approval setting. Here a common path must work at every rank. In a separate [written example](DETOURS.md), rank-PJR+ requires $3h$ swaps where unrestricted exchanges need $2h$.

## Verification

[PeakExchange.lean](../../lean/PeakExchange.lean) proves existence, connectivity and the length bound in `PeakExchange.rank_plus_connected`. A `Profile` records finite top sets that are nested and are intervals. This covers strict single-peaked rankings by taking their actual prefixes, with the empty prefix at rank zero and the full set after rank $m$. The theorem does not need the additional prefix-size condition `Strict`. `RankPlus` quantifies over all voter groups. `Good` imposes the committee size and candidate range, and `Walk` checks the two one-element differences at every step.

The algorithm's running-time discussion and the [separate detour example](DETOURS.md) are written arguments. The [Python checker](verify.py) tests the construction against all voter groups for anonymous profiles with up to four candidates and four voters, and with five candidates and up to three voters. It also computes the six-voter example's exact distance. These are finite checks.

From the repository root run

```sh
(cd lean && lake env python3 -B check.py PeakExchange)
python3 -IB results/peak-exchange/verify.py
python3 -IBO results/peak-exchange/verify.py
```
