# The trade test for two shift-minimal winning profiles

[Upper bound](PROOF.md) · [Three rows](COMMON.md) · [More rows](MORE.md) · [Type bound](BOUND.md)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

**Every nonweighted complete simple game with exactly two shift-minimal winning profiles admits a trade of length two or three.** There is no restriction on the number of types of voters. This answers [Freixas, Freixas and Kurz, Question 8.2](https://arxiv.org/pdf/1603.00329v2#page=21) affirmatively. The bound three is attained by an eleven-voter game from their Lemma 8.3.

A simple game declares which coalitions win, with the empty coalition losing, the full electorate winning and every superset of a winner winning. In a complete game, voters can be ranked by desirability. A voter of a stronger type can replace a weaker one in a winning coalition without causing defeat. A profile records the number of participants of each type. The minimal winning profiles under comparison of all prefixes are the **rows**. A game is weighted if nonnegative individual weights and a quota give exactly its winning coalitions.

An ordinary trade of length $m$ balances $m$ winning coalitions against $m$ losing coalitions, voter by voter. Repetitions are allowed. A $k$-trade robust game has no trade of any length from one to $k$. Only the ordinary test is used here. The invariant version restricts the winning side to shift-minimal profiles.

## Which row counts allow arbitrarily long tests?

For [Question 8.6](https://arxiv.org/pdf/1603.00329v2#page=22) the answer is **exactly $r\ge3$**. In fact, for each $r\ge3$ and $m\ge3$ there is a complete game with

* exactly four intrinsic types of voters,
* exactly $r$ shift-minimal winning profiles,
* positive ordinary trade lengths precisely $m,2m,3m,\ldots$.

Taking $m=k+1$ supplies every requested robustness level $k\ge2$. The [three-row games](COMMON.md) have $4m-4$ voters for $m\ge4$, and 14 voters for $m=3$. The [larger families](MORE.md) change the number of rows while preserving the same relation among five tied profiles. Conversely [the path proof](PROOF.md) rules out even a first trade of length four for one or two rows.

The path proof represents each coalition by cumulative counts of omitted voters. A trade can first be relaxed to a prefix inequality. If no two-trade exists, rounding a midpoint leaves just one position where the two row bounds are in the opposite order. The proof uses that restriction to shorten any certificate to at most three terms per side. It permits arbitrary class sizes, including singletons.

## Can the number of voter types grow at fixed row count?

[An elementary bound](BOUND.md) shows that absence of ordinary two-trades forces $t\le 1+2r(r+1)$. It follows that the fixed-row extension claimed in [Lemma 6.5, p. 19](https://arxiv.org/pdf/1603.00329v2#page=19) fails even as an existence statement. Already for $r=2$, the type count of a game with shortest trade three cannot grow indefinitely. Earlier work by s66lem allows the row count to change.

## Earlier work and scope

Question numbers follow [arXiv:1603.00329v2, §8](https://arxiv.org/pdf/1603.00329v2#page=21).

* The [one-row bound](https://arxiv.org/pdf/1603.00329v2#page=23) is known even for the invariant test. The two-row ordinary bound here allows arbitrarily many voter types. [Takeyama](https://zenodo.org/records/24758197) and [Open Math Results](https://github.com/kolinhuang0427/open-math-results/blob/31809c956b629271fd5705cc83d6dc4e8c6e311e/targets/ffk-1603.00329-t3r2-3tr/PROOF.md) address the intersection of three types and two rows, including the classification in Conjecture 8.4. We make no general classification of the games attaining length three.
* [s66lem](https://github.com/Okidoki9903/unsolved-science/pull/2641) establishes the aggregate prefix reduction used in Section 1 in Theorem C. Proposition E.1 gives a one-sided gap of at most one between row prefixes after a choice of orientation. Section 2 of the path proof obtains a single exceptional position after removing redundant tests. The same [earlier paper](https://github.com/Okidoki9903/unsolved-science/blob/0ffa5535b675677d2d66b45827fe9b9a8aa14ffd/submissions/solutions/ARXC-30163/artifacts/s66lem-freixas-kurz-section-8-trade-robustness-theorems/SOLUTION.md) treats Lemma 8.3 and gives a hierarchy for fixed type counts from five upward and explicit examples at $(r,m)=(3,4),(4,5)$. [brean0](https://github.com/Okidoki9903/unsolved-science/pull/2663) also supplies the fourteen-voter example at $(3,4)$. The five-point dependence in [the three-row proof](COMMON.md) for $m\ge4$ is a projection of s66lem's Theorem A. That proof spells out the projection and the new decisions on the entire four-dimensional box.
* [Takeyama](https://zenodo.org/records/25076108) gives every length at four voter types, the positive direction of Question 8.5. The additional restriction here is that the **number of rows is prescribed at the same time**, even for three rows. Results on long invariant trades, such as [this fixed-row construction](https://github.com/Okidoki9903/unsolved-science/pull/4848), impose a different condition on the winning side.

## Verification scope

[RowJoint](../../lean/RowJoint.lean) proves the parameter conditions for the three-row family, feasibility and incomparability of its generators, the five boundary decisions and the price bounds with equality cases. [RowBalance](../../lean/RowBalance.lean) proves the exact set of positive lengths for arbitrary balanced profile tallies of this family, including a parameter choice for each $m\ge3$. Its tallies use integer repetitions of winner–loser pairs. Repetition one allows arbitrary lists, and expanding repetitions recovers lists. The passage to individual voters, intrinsic type comparisons, upper bound for two rows and extension to $r\ge4$ are in the written proofs.

The type bound is a written proof. The finite checks below use Python 3.10 or later and the standard library.

* Run `python3 -IB verify.py` to test 29 parameter choices with $3\le r\le7$ across 353,610 profiles. The script compares all decisions with the down-set of the proposed maximal winning omissions, checks the entire tie set, reconstructs the trade among named voters and enumerates possible tied multiplicities through length $2m$. It also tests ten deliberately invalid cases.
* Run `python3 -IB verify_pairs.py --max-n 10` to check 221,871 unordered pairs of incomparable binary omission paths on five through ten positions, in a fixed order. The [checker](verify_pairs.py) tests the prefix inequalities from [Section 1](PROOF.md#1-paths-and-trades) with all multisets of two or three minimal losing paths as needed. Of the 172,084 pairs on ten positions, 134,579 have shortest trade two, ten have shortest trade three and 37,495 have neither length. The program counts generator pairs, not isomorphism classes. It does not compute weights. Omitting `--max-n 10` stops at nine. Each invocation allows five CPU seconds and reports incomplete runs.
* Run `python3 -IB verify_seed.py` to check all 2,048 named coalitions of the eleven-voter example. The [program](verify_seed.py) compares the 1,471,470 winning pairs with the 55,611 losing pairs, allowing repetitions. It also checks a three-trade and the failure of the proposed projection after one class is appended.

The general arguments are independent of these finite computations.
