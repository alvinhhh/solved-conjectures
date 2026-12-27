# Factor two fails for proportional committee paths

[Catalogue](../../README.md) · [Lower bound](PROOF.md) · [Upper bounds](UPPER.md) · [Lean](../../lean/RankCuts.lean)

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

**Two committees can both satisfy rank-PJR+ and still have no path of single swaps through committees satisfying even 2-rank-JR.** This answers the factor-two subquestion in [AFTD OP-3372](https://rainwangphy.github.io/aftd-platform/problems/#OP-3372) negatively for both axioms. The exact optimal factors remain open.

[Dong and Peters, Theorem 4.3 and Proposition 4.4](https://arxiv.org/pdf/2612.13647v1#page=13) gave an upper bound of 3 and ruled out every factor below 2. Their [conclusion](https://arxiv.org/pdf/2612.13647v1#page=21) asks for the optimal approximation. We use the endpoint and path conditions of Theorem 4.3, also used in OP-3372.

Write $\alpha_X$ for the infimum of factors $\alpha\ge 1$ such that any two exact $X$ committees in any finite election with strict rankings can be joined by a path through $\alpha$-$X$ committees. Each step replaces one member. The bounds below apply to the two choices of $X$ separately.

$$
\begin{aligned}
59/29 &\le \alpha_{\mathrm{rank\text{-}JR}} \le 31/12,\\
59/29 &\le \alpha_{\mathrm{rank\text{-}PJR+}} \le 1+d,
\quad d>1,\quad d(d-1)^2=1 .
\end{aligned}
$$

The common lower bound is about $2.03448$. The upper bounds are about $2.58333$ and $2.75488$. Failure at $59/29$ itself is not asserted.

## Why two fails

The [construction](PROOF.md) tests the same committee at three different ballot ranks. One rank prevents it from moving very far from the starting rows before adding seven members of a certain family. The other two force incompatible conditions just before and just after that seventh addition. The contradiction survives detours through arbitrary candidates.

For the [upper bounds](UPPER.md), remove members from an endpoint in increasing order of the voter mass assigned to them. Repair each partial committee in order of rank. If two lists of repairs charge many of the same voters, their prefixes can share a repair. If the overlap is small, fixing both prefixes leaves a smaller instance of the same problem.

## Verification

[RankCuts.lean](../../lean/RankCuts.lean) proves the three inequalities from bounds on the numbers of unrepresented voters, projects individual exchanges of finite sets to count changes and rules out every finite walk satisfying these bounds and the common-candidate condition. It proves that the obstruction applies for infinitely many integer parameters for every real factor below $59/29$, including factor two.

The formal argument uses the conditions `Coverage` and `Safe` in [the lower bound](PROOF.md). The construction of the ballots, the proof that their approvals supply those conditions and the exact proportionality of both endpoints are written arguments. Both upper bounds are written proofs.

The two standard-library checks run on Python 3.10 or newer, with or without optimization.

* [`python3 -IB verify.py`](verify.py) checks polynomial inequalities for all integers $s\ge12$. It constructs the designated endpoint assignments at $s=12,13$, counts the segment sizes without listing the ballots, and examines all 1,001 count states with at most ten missing rows. The actual ballots can be much larger than these representations.
* [`python3 -IB budgets.py`](budgets.py) checks the finite budget cases and the rational inequalities for the two upper bounds. It does not verify the recursive arguments.
