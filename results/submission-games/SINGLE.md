# One voter under sequential Phragmén

[Question and scope](README.md) · [Two voters](PROOF.md)

**Theorem.** With one voter approving every project, positive binary integer costs and budget, and any fixed polynomial-time tie priority, pure equilibrium existence for sequential Phragmén is $\Delta_2^p=\mathrm P^{\mathrm{NP}}$-complete under polynomial-time many-one reductions. The upper bound allows any number of proposers. The lower bound needs only two. In the lower bound all costs are individually affordable, and the equivalence is independent of every tie.

Each proposer chooses a nonempty subset of its projects and receives the total cost of the projects funded from that subset. With just one common approving voter, the next threshold is the current reset time plus the least submitted cost remaining. Thus the order is by increasing cost with fixed priority for ties. The outcome is the longest feasible prefix of this order on submitted projects. After the first failure all later projects are at least as expensive. Fix the total order on the full project set before submissions. Each submitted list is ordered by restriction of this same order.

## Upper bound

Write $B$ for the budget. For fixed submissions by a player, adding any number of opponents' projects cannot improve this player's payoff. A submitted project is funded precisely if the sum of all submissions through its position is at most $B$. Consequently every player $i$ can guarantee the maximum payoff $v_i$ obtainable against all opponents submitting everything. Compute these numbers by binary search on $[0,B]$ with an NP oracle guessing the deviator's subset.

If every project costs more than $B$, every profile is an equilibrium. Otherwise at least one affordable project must be funded in equilibrium. Indeed, with zero spending, a player owning an affordable project could submit it alone against the unaffordable submissions of the others.

Try each project as the last funded position $c$ in the full price order, breaking ties by priority. Let $i$ be its owner. In equilibrium **every project of every other player before $c$ must be funded**. Any omitted such project could be inserted by its owner, preserving all previous purchases before $c$ because its cost is at most that of $c$. This would strictly improve the owner's payoff since all its purchases were before $c$. Further, every project after $c$ costs strictly more than the final residual budget, since otherwise it would be purchased if submitted, and profitable to add if omitted.

Thus we may submit all projects after $c$, with no change of payoffs or new profitable deviations by monotonicity. In particular the payoff of $i$ equals $v_i$. For an explicit decision test, let $s$ be the total cost of opponents' projects preceding $c$.

1. Require $s+v_i\le B$ and every price after $c$ to exceed $B-s-v_i$.
2. Ask the oracle whether a subset of $i$'s projects through $c$, including $c$, has total $v_i$. This player submits such a subset and everything after $c$. Each other player submits everything.
3. For each player $j\ne i$, its payoff is the cost of its projects before $c$. An improving deviation must fund a project after $c$. Ask the oracle if there is a position $d>c$ owned by $j$ and a subset of its projects through $d$, including $d$, of total strictly larger than the current payoff that fits with all submitted opponents through $d$. The latter cost is independent of the witness in step 2. Count $v_i$ for $i$'s projects through $c$, then count every later project of $i$ through $d$ and all projects through $d$ of the remaining opponents.

To see why step 3 is exact, take $d$ to be the deviator's last funded project, even if another owner has a later funded project. Discarding all the deviator's submissions after $d$ preserves its payoff. Conversely, if the indicated total fits, submitting just the guessed subset funds every project in it, since every prefix through $d$ also fits.

Accept if some choice passes the first two tests and every answer in step 3 is negative. The specified profile is then an equilibrium. Conversely the preceding argument shows why every equilibrium yields a passing position. These are polynomially many polynomial-size NP queries and binary searches.

## A comparison of two minimum codes

For the lower bound, take two satisfiable 3-CNFs $F,G$ with the same numbers of variables and clauses, with $r\ge1$ designated bits in each. Interpret those bits as a binary code, most significant first. Write $f,g$ for the minimum attainable codes of satisfying assignments. Comparing $f\le g$ is $\mathrm P^{\mathrm{NP}}$-hard, even for the satisfiable inputs just described.

To see this directly, take a polynomial-time deterministic oracle computation for an arbitrary language in $\mathrm P^{\mathrm{NP}}$. Pad it with ignored queries to a polynomial bound on the number of queries. A transcript gives one bit per answer, with 0 for yes and 1 for no. Require a valid NP witness for every claimed yes, recomputing the query from the preceding answers. Impose no condition on claimed no answers. The smallest possible transcript is the correct one. At each query with a correct prefix, a 0 can be extended exactly when the query is a yes instance, since all future answers may be set to 1. This check is polynomial time with witnesses included as input.

Append one last designated bit. For $F$ require it to be 0 on acceptance of the simulated computation and 1 on rejection. For $G$ require it to be 0 in either case. Both relations are satisfiable. Implement each by a polynomial-size circuit with gate variables, adding clauses of width at most three enforcing each truth table and requiring the output. Preserve the designated bits. Pad both formulas with unused variables and tautologies to equal positive dimensions. Then $f\le g$ exactly on acceptance.

## Construction

Put $R=2^r$ and $H=2R+2$. For each formula make one column per variable and one per clause. For each variable make a pair of decimal numbers, one per truth value. Each has 1 in its variable column, and the number of literal occurrences satisfied by that value in every clause column. For each clause add two further numbers having only a 1 or a 2 in that clause column. All unspecified digits are zero. The target $D$ is common to the two formulas, with variable digits 1 and clause digits 4. The sum of all available digits in a column is at most 6. Thus there is no carry. A subset sums to $D$ exactly by choosing one value for each variable and topping up every satisfied clause to 4. An unsatisfied clause cannot be topped up.

Use these numbers $a$ for the early projects, replacing each by a cost $Ha+u$. Alice has the numbers for $F$ and Bob those for $G$. Specify $u$ as follows.

- For Alice, add each designated bit's place value to its true option.
- For Bob, add each designated bit's place value to its false option. In addition put 1 on **both** options of one fixed variable.
- All other additions are zero.

Write $T=HD$. The sum of all additions on either side is at most $R+1<H$. Whenever the high digits hit $D$, the low part for Alice is the code, and for Bob it is $R$ minus the code. Every individual early number $a$ is strictly less than $D$, so all these costs are strictly below $T$. Let $S_A,S_B$ be the sums of the two complete early lists. Satisfiability implies each is at least $T$.

Give Alice one more project $x=T+R$ and Bob one more project $y=T+R+1$. Use budget

$$
 B=S_A+S_B+R.
$$

All costs fit individually, have polynomial bit length, and every early project precedes $x$, which precedes $y$. There is no prescribed order among early projects beyond the price order.

## Why the comparison is exact

Against all Bob projects, Alice can improve on $S_A$ only by funding $x$. If she omits early projects of total $s$, the purchase fits exactly when $s\ge T$. The least such subset total is $T+f$, by the digit construction and satisfiability. Thus Alice can guarantee
$$
 S_A+R-f>S_A .
$$
Bob independently guarantees $S_B$ by submitting his early projects.

At any equilibrium Alice must fund $x$. Bob cannot fund $y$ as well. Otherwise Alice could add any omitted early project while preserving $x$, since the cost added would be below $y$ and all purchases before $y$ would fit. With no early omission by Alice, her payoff $S_A+x$ plus Bob's guarantee $S_B$ exceeds the budget. Thus Bob receives all his early projects, and all of them must be submitted. Alice's payoff must equal $S_A+R-f$, since $y$ is after $x$. Every Alice submission is then funded and the residual budget is $f$.

Bob can improve only by funding $y$ in place of early projects of total $z$. Profit requires $z<y$, and the largest subset sum strictly below $y$ is $T+R-g$ by the complementary code construction. His smallest positive cost increase is therefore $1+g$. It fits exactly when $1+g\le f$. If this inequality holds, no equilibrium is possible. If $f\le g$, take Alice's minimizing omission and $x$, and let Bob submit everything. Neither player can improve, so this is an equilibrium. This proves the theorem. ∎

## Finite checks

[single.py](single.py) compares the test in the upper bound with enumeration of all legal profiles and unilateral deviations on small games. It also constructs pairs of formulas and checks the comparison using actual project prices.
