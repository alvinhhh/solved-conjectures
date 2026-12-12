# Completing the Method of Equal Shares in temporal voting

[Problem, prior work and verification](README.md) · [Lean proof of the negative answer](../../lean/MES.lean)

**Answer.** No. A single profile with nonempty approvals defeats every completion of every chronological MES run. The last section gives a separate sharp bound in terms of menu size.

## Question and definitions

Nikhil Chandak, Shashwat Goel and Dominik Peters, [*Proportional Aggregation of Preferences for Sequential Decision Making*](https://doi.org/10.1613/jair.1.18660), JAIR 85, article 17 (24 February 2026), ask in §7, p. 17:27, “Open Problems”, second question (unnumbered), whether the Method of Equal Shares (MES) can always be completed to satisfy PJR given nonempty approval sets. See also §4.2, p. 17:13 between Remark 4.6 and Theorem 4.7, and [Figure 7, p. 17:14](https://dominik-peters.de/publications/perpetual-proportional-jair.pdf#page=14).

There are $n\ge1$ voters and $T\ge1$ rounds. Each round has a finite nonempty menu, each voter approves a nonempty subset, and the rule picks a single winner. For a nonempty group $S$, write $k(S)$ for the number of rounds in which all its voters approve some common alternative, and $h_D(S)$ for the number of rounds in which at least one member approves the winner of sequence $D$. These can be different rounds. Put
$$
 e(S)=\left\lfloor k(S)|S|/n\right\rfloor,\qquad
 \Delta(D)=\max_{S\ne\varnothing}\max\{0,e(S)-h_D(S)\}.
$$
PJR means $\Delta=0$. JR requires $h_D(S)\ge1$ whenever $e(S)\ge1$. All subsets count, including proper subsets of a larger agreeing group. These are Definitions 3.2 and 3.6, pp. 17:6–7.

In semi-online MES (§3.3.2, p. 17:8), each voter begins with budget 1. Each round costs $p=n/T$. An alternative's price cap is the least $\rho\ge0$ for which the sum of $\min(b_i,\rho)$ over its current approvers reaches $p$, where $b_i$ are remaining budgets. An infeasible cap is infinity. Choose a minimum finite cap, charge those approvers the indicated amounts, and stop before the first round with no finite cap. A completion keeps every decision already made and fills every remaining round, including the failed round. We allow the completion full knowledge of the future for all impossibility claims.

## The published example already forces failure

Use Figure 7 exactly. There are 100 voters, ten rounds and price 10. In rounds 1–7 the first 70 voters approve only $a$ and the last 30 only $b$. MES selects $a$ each time, since each of its supporters can still pay $1/7$, strictly less than the cap $1/3$ for $b$. At the end the 70 are exhausted. In each of rounds 8–10 those 70 approve only $c$, while each of the 30 approves a distinct private alternative. No option can raise 10, so MES stops.

Fix **any** completion. At most three of the last 30 voters see a winner they approve. The remaining group $S$ of at least 27 agrees on $b$ in seven rounds, hence $7|S|\ge189>100$, but $h_D(S)=0$. This violates JR and therefore PJR. The quantifiers are essential. For each completion we take the voters it missed. The same fixed coalition need not witness failure against all completions.

Offline MES may process rounds in a different order. The claim here fixes the chronological prefix and applies to all ways of filling its suffix.

The profile and a related counting device (Appendix B.1, Theorem B.1, pp. 17:36–37, for a strengthened axiom) are the authors' work. The observation here is the all-completions implication for ordinary JR, which their discussion explicitly leaves open.

## Sharp loss with bounded menus

**Theorem.** Suppose at most $m$ alternatives occur in each remaining round. If MES leaves $r>0$ rounds, then $1\le r<m$. For each such pair the exact worst case, over electorates, horizons and MES prefixes, is
$$
 \max_{\text{instances and prefixes}}\ \min_{D\text{ completing the prefix}}\Delta(D)
 =\left\lfloor r(1-1/m)^r\right\rfloor.
$$
For $r=0$ the loss is zero. The lower bound still holds if the menu bound applies to every round, every ballot is a singleton, and the prefix has no ties. When taking this worst case, the bound on $m$ applies to each unfinished round, including the failed round. The upper bound needs only the current round and past history, in addition to the known horizon.

**Upper bound.** At termination the total remaining budget is $W=rp$. Each alternative in the failed round has less than $p$ in supporting budget, since otherwise a cap of 1 would suffice. Since every voter approves something, summing these supporting budgets counts every remaining unit at least once, giving $rp<mp$.

For each remaining round pick an alternative with maximum sum $B$ of current balances among its approvers, with a fixed tie order. Debit a total of $\min(p,B)$ from those approvers, proportionally to their balances, taking zero if $B=0$. These debits are accounting for the completion only. After stopping, MES imposes no requirement to fund further decisions.

If the total before a step is $W$, then $B\ge W/m$ by nonemptiness, and $W/m\le rp/m<p$. Thus each step removes at least $W/m$. The final total satisfies $W_f\le rp(1-1/m)^r$. For any group, its initial budget was $|S|$, it lost funds only on rounds counted by $h_D(S)$, and no round cost it more than $p$. Consequently
$$
 e(S)\le\left\lfloor |S|/p\right\rfloor
 \le h_D(S)+\left\lfloor W_f/p\right\rfloor .
$$
This single completion works simultaneously for all groups. The same accounting gives the case $r=0$. In fact the completion can debit as above without knowing $m$ in advance.

**Matching construction.** Fix $1\le r<m$, let $x=r(1-1/m)^r$, and let $d=\lfloor x\rfloor$. We have $x>d$, since integrality would require $m^r\mid r$ by coprimality. Choose any integer
$$
 T\ge\max\{2r+1,\lceil rx/(x-d)\rceil\}.
$$
Thus $(T-r)x/T\ge d$. Set $p=m^r$, $n=Tp$. For each word in $\{1,\ldots,m\}^r$, create $T-r$ voters in block A and $r$ voters in block B. For the first $T-r$ rounds all of A approve only $a$, all of B only $b$. The cap for $a$ is $1/(T-r)<1/r$ throughout, so MES exhausts A and leaves B untouched. In remaining round $j$, each voter approves only the letter at position $j$ of their word. Each letter has supporting balance $rp/m<p$, forcing termination.

Every completion spells a word. The B voters whose words differ from it in **every** position number $r(m-1)^r=px$. They all approved $b$ during the prefix and approve no winner. Their entitlement is at least $\lfloor (T-r)x/T\rfloor=d$. This attains the upper bound for every pair. The same construction forces the same outcome under Offline MES (§3.3.2, p. 17:9). Before the prefix is exhausted each tail letter has only $Tp/m<(T-r)p$ approvers, so it cannot match the prefix cap. Ties among identical prefix rounds do not matter. The accounting upper bound also works when unfinished rounds need not form a suffix, provided all are unaffordable at termination.

**Consequences.** The expression $r(1-1/m)^r$ increases for integers $1\le r<m$, since the ratio at consecutive indices is $(r+1)(m-1)/(rm)>1$ for $r<m-1$. Thus the worst loss for menus of size at most $m\ge2$ is $\lfloor(m-1)(1-1/m)^{m-1}\rfloor$, asymptotic to $m/e$. A single alternative always gets funded. For two or three alternatives the worst loss is zero (respectively $1/2$ and $8/9$ before rounding). For four alternatives $r=2$ already gives $9/8$ before rounding. With unbounded menus there are unrepresented groups with arbitrarily high entitlement.

**Four-alternative example.** Take $T=18$, $p=8$, $n=144$, with 128 voters in A and 16 in B, so the two blocks have eight copies and one copy respectively of each ordered pair on four letters. This rescales the construction by one half. After 16 wins for $a$, each suffix letter has only four units available. Every pair of suffix winners misses exactly nine B voters. They agree for 16 rounds and $9\cdot16=144$. Even JR fails. The [exact check](verify.py) covers all 16 completions and all $31^3$ completions of Figure 7, using exact rational caps and explicit voter sets. The proof above is independent of the computation.
