# Binary-utility equal shares on party lists

[Question and scope](README.md) · [One-voter prefix games](SINGLE.md)

The number of parties changes the complexity of deciding whether a pure equilibrium exists. A party here is a distinct nonempty set of supporters. The party-list assumption makes these sets pairwise disjoint. An owner can have projects in several parties.

| Allowed submissions by each owner | One party | Two parties | Arbitrary number of parties |
|---|---|---|---|
| Any nonempty subset | $\Delta_2^p$-complete | $\Delta_2^p$-complete | $\Delta_2^p$-complete |
| Exactly one project | Polynomial time | Weakly NP-complete | Strongly NP-complete |

With exactly one submission, every fixed number of parties admits a pseudopolynomial algorithm. With arbitrary subsets, the pseudopolynomial bound holds even for a variable number of parties. In the strong hardness construction each owner has two projects, every project has a single supporter and every voter approves seven projects. Counting pure equilibria in this family is $\#\mathrm P$-complete under parsimonious reductions.

These are consequences for the two action sets in [Faliszewski et al., Appendix C](https://arxiv.org/pdf/2508.09741v2#page=14). Their question there asks about **guaranteed existence**. The table concerns **deciding existence on a given input**. The arguments here are written proofs. They use the [one-voter theorem](SINGLE.md) for arbitrary submissions. The algorithms and reductions below are outside the Lean statements.

## From voter balances to prefixes

Use positive integer costs and budget $B$, encoded in binary, a fixed strict priority order restricted to the submitted projects, and the Method of Equal Shares (MES) without completion. The voters use binary utilities. The owners still receive the sum of the costs of their funded projects. Projects have unique owners and each owner has a nonempty menu.

Each of the $N$ voters starts with $B/N$. In a party $p$ of size $s_p$, balances remain equal after every purchase, since each supporter pays the same amount and purchases elsewhere leave those balances unchanged. For a project costing $c$ at a common balance $b$, the price equation is $s_p\min(b,\rho)=c$. The minimum price is $c/s_p$ if affordable. Thus, independently in each party, fund the longest submitted prefix in order of increasing cost and then priority that fits within

$$
C_p=\lfloor s_p B/N\rfloor .
$$

After the first failure no later project there can fit. Interleaving the parties has no effect. A submitted project wins precisely when the sum of **all submissions through it** in its party is at most $C_p$. Projects without supporters always lose and affect no prefix. We keep them as possible actions.

## Arbitrary nonempty subsets

First allow empty submissions. With this relaxation the action sets factor by party and the payoffs add. A profitable deviation must improve the payoff in some party, and a profitable local deviation can be made in that party alone. Thus existence is equivalent to existence in every local game.

The relaxation preserves existence. A globally empty deviation pays zero, so it cannot help in an equilibrium of the original game. Conversely, take a relaxed equilibrium. For each owner currently submitting nothing, add any one of its projects. It loses, since winning it would be an improvement. All earlier winners remain funded and all later submissions in the same party still lose. This owner's opponents are unchanged. For any deviation by a different owner the added bid can only increase or preserve each relevant prefix sum, so the deviator cannot gain a new winner. We can repeat until every owner has submitted something.

Within a party discard locally empty menus and projects costing more than its capacity. The discarded projects can neither win nor precede a potentially winning bid. A party with no feasible project is trivial. Apply the same empty-submission argument locally to the remaining menus. Each resulting game has exactly the ordered prefix rule of [one-voter sequential Phragmén](SINGLE.md). This proves the $\mathrm P^{\mathrm{NP}}=\Delta_2^p$ upper bound. All oracle queries there can also be answered by subset-sum dynamic programming up to $C_p$. In particular, for a best response try each last funded own project, reserve its cost and the preceding opponents' cost, and maximize the earlier selected own sum within the remainder.

The same one-voter theorem gives hardness with one approving voter. To require exactly $k$ parties for any fixed $k>1$, use $k$ singleton parties and multiply the original budget by $k$. Each extra voter approves just one unit project belonging to a new owner with no other option. The original game is unchanged.

## Exactly one project in one party

In this regime checking a profile is polynomial. Try every alternative of each owner separately. With no individually affordable supported project, every profile is an equilibrium. Otherwise an equilibrium has a winner, since an owner could submit an affordable project against a profile of only infeasible bids.

Try each possible last winner $w$ in the full price order. Construct one profile for this guess.

1. Give the owner of $w$ that project. For every other owner having a project through $w$, choose any maximum-cost project of that owner through $w$.
2. For every remaining owner choose its earliest supported project, or any unsupported project if it has no supported one.
3. Check the profile directly, including every unilateral replacement.

Accept if any check succeeds. To see completeness, start with an equilibrium ending at $w$. Any absent earlier project would win if its owner switched to it. Its cost is at most the cost of $w$, the payments preceding it plus $w$ already fit, and deleting the old choice only helps. Thus exactly the owners in step 1 win and they earn the indicated maxima. Replacing a choice by a tied maximum preserves the funded sum $S$ and all those payoffs.

Write $r=C_1-S$. Every supported option of a losing owner costs more than $r$. Otherwise that owner could switch to the option and win, since even the first rejected bid, if present, costs more than $r$ and would follow it. So the choices in step 2 still lose.

A winner earning $x$ can improve only via a later bid costing $y>x$. The preceding winning bids after its withdrawal cost $S-x$. If no old losing bid preceded the attempted bid, its original failure means $y>r+x$, which still prevents it. Otherwise at least one such loser's new earliest bid still precedes the attempt. Although this bid may be cheaper than before, it still costs more than $r$. Together with $y$ it exceeds $r+x$. Hence the attempted bid remains unsuccessful. This proves the polynomial algorithm.

## A fixed number of parties

For each party guess its last winner $w$, first rejected submission $f$ and total funded cost $S\in[0,C_p]$. Use a position before all projects for a missing $w$ and one after all projects for a missing $f$. Require $w<f$, force each real boundary bid to be submitted, and forbid submissions in the open gap. If $f$ is real require its cost to exceed $r=C_p-S$. Only bids through $w$ contribute to $S$. If $w$ is absent require $S=0$.

Consider a prospective action of an owner that is consistent with the forced boundaries. Let its payoff be $x$, equal to its cost if classified as a winner and zero otherwise. For every supported alternative of cost $y>x$, use the following test in the destination party. Let $z=x$ if the old action wins in that party, and $z=0$ otherwise.

* Before $w$ the bid wins by the preceding insertion argument.
* Between $w$ and $f$ it wins precisely when $y\le r+z$.
* After a surviving $f$ it loses, since $c(f)+y>r+z$. If the departing bid was $f$ itself, then $z=0$ and $y\ge c(f)>r$, so it still loses.

Distinct alternative bids cannot equal a real boundary because of unique ownership and the forced actions. Test **every** alternative, including bids forbidden in the proposed profile. Discard an action if an improving alternative wins. An unsupported action contributes zero and undergoes the same tests.

It remains to choose one surviving action per owner with the prescribed funded sums. Starting from the zero vector, process the owners in order. Add the cost in the winning coordinate of a chosen action, or add zero for a loser, keeping attainable vectors bounded by the target sums. Accept the guess if the target vector is reachable. Those sums ensure every classified winner fits. The boundary conditions enforce all failures, and the action tests are therefore exact. Every equilibrium also determines a passing guess.

For $m$ projects, $k$ parties and $D=\prod_p(C_p+1)$, there are at most $(m+1)^{2k}D$ guesses and at most $D$ states per step. The time bound is $(m+1)^{2k}D^2$ times a polynomial in the input length.

## Enforcing an exact load

In both reductions below a voter receives a load $L$ of small projects against a target $t$. Each small-project owner chooses between two voters at the same cost, and its choice is always funded. Write $C$ for the capacity of a voter. Add two local owners with the following menus, both supported only by that voter.

$$
X=\{a,h\},\qquad Y=\{b,d\},\qquad 0<a<b<h\le d.
$$

If $h=d$ give $X$ priority at that tie. We ensure that all small projects fit even alongside $a$ and precede $b,h,d$. Thus we can analyze the local choices against the residual $r=C-L$, even if the low bid $a$ precedes some small projects.

The parameters will satisfy $C-t=a+d-1$ and $C<b+h$. At a shortfall $L<t$ we have $a+d\le r<b+h$. Every local profile has a strict improvement.

| Bids of $X,Y$ | Payoffs | Improving switch |
|---|---|---|
| $a,b$ | $a,b$ | $Y$ raises to $d$ and both win |
| $a,d$ | $a,d$ | $X$ raises to $h$ and wins first |
| $h,d$ | $h,0$ | $Y$ lowers to $b$ and wins first |
| $h,b$ | $0,b$ | $X$ lowers to $a$ and wins |

At equality $L=t$ the two low bids fit together and neither upgrade wins. They form the unique local equilibrium. At $(a,d)$ owner $Y$ now wants to lower its bid, and the last two rows still apply. We always arrange for the total load to equal the sum of targets. Hence an overload somewhere forces a shortfall elsewhere. Equilibria correspond bijectively to choices of the small projects realizing all targets. Every submitted project wins in every equilibrium of these instances.

### Two voters

Take a [PARTITION instance](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) of positive integers $b_i$ and write $H=\sum_i b_i$. Each item has one owner choosing a project of cost $2b_i$ at either of two voters. At both voters take

$$
t=H,\qquad C=3H+4,\qquad (a,b,h,d)=(1,2H+2,2H+3,2H+4).
$$

Set the total budget to $2C$. The entire possible load $2H$ fits alongside $a$. We have $C-t=2H+4=a+d-1$ and $C<4H+5=b+h$. The two loads equal $H$ exactly when the original numbers split equally. Doubling the costs also handles odd $H$. This polynomial-size reduction is independent of priority. Together with the fixed-party algorithm it gives weak NP-completeness for two parties. One can pad to any larger fixed number of singleton parties by adding a forced bid of cost one in each extra party and keeping capacity $C$ per voter.

### Strong hardness with seven approvals per voter

First form signed triples that must each have exactly one true position. Write $R$ for that predicate. Here is a solution-preserving reduction from [3-SAT](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) with a **unique** extension of each satisfying assignment. Repeat a literal to obtain three positions if necessary. For each clause $(L_1\lor L_2\lor L_3)$ introduce fresh selectors $s_1,s_2,s_3$ and require

$$
R(s_1,s_2,s_3),\qquad R(s_j,\neg L_j,f_j)\quad(1\le j\le 3),
\qquad R(s_j,L_i,g_{ji})\quad(1\le i<j\le 3).
$$

All filler bits $f_j,g_{ji}$ are fresh. The second family requires $s_j\le L_j$, and the third requires $s_j+L_i\le1$ for each earlier position. Hence the selected position must be the first true one. Choosing it works and fixes every filler. This also handles repeated or complementary literals.

For a system of $m$ triples, represent each small-project owner by an edge of weight one or two between distinct voters. Its two projects have that cost, one per endpoint. Orient the edge toward the chosen voter. The sum of incoming weights is the load.

* For each variable occurrence $i$, make voters $P_i,M_i$ with target two. Join them by an edge of weight two. Order each variable's occurrences cyclically and join each $M_i$ to the next $P$ by a unit edge. For one occurrence the two voters have parallel edges with different owners.
* For each triple make voters $A,D$ of targets one and two. For each positive position $i$, add unit edges $P_i A$ and $M_i D$. For a negative position use $M_i A$ and $P_i D$.

There are $8m$ voters and $12m$ small-project owners. Their total load is $15m$, exactly the sum of the targets. Each occurrence voter has incident weights $2,1,1$ and each triple voter has $1,1,1$.

At exact loads the endpoint receiving the heavy edge must send out both unit edges. The other endpoint must receive both. A cyclic edge from $M_i$ to the next $P$ therefore has exactly one possible recipient if the two consecutive $P$ voters agree on receiving the heavy edge, and none if they disagree. Thus all occurrences of a variable agree. Declare it true when its $P$ voters receive the heavy edges. Voter $A$ receives exactly the true positions and $D$ receives the rest. Conversely, a satisfying assignment to the occurring variables fixes every edge with the required loads.

Use either of the following parameter rows at every voter, with $B=NC$.

| Capacity $C$ | $a$ | $b$ | $h$ | $d$ | Priority |
|---|---|---|---|---|---|
| 6 | $3-t$ | 3 | 4 | 4 | $X$ before $Y$ at four |
| 8 | $3-t$ | 4 | 5 | 6 | Arbitrary |

The incident load is at most four and $a\le2$, so all submitted small projects always win, even after a switch. Both rows satisfy $C-t=a+d-1$ and $C<b+h$. In the second row all local ties are among guaranteed winners. Consequently even the funded set at each profile is independent of the priority order in that row. Each voter approves three incident projects and four local projects, and all $28m$ owners have two distinct choices. All costs are bounded by six and the budget is linear. This proves strong NP-completeness.

### Counting

The entire correspondence is one-to-one, from satisfying assignments through the selectors, orientations and low bids to labelled pure equilibria. For completeness, an arbitrary $\#\mathrm P$ function counts polynomial-length bit strings accepted by a polynomial-time predicate. For a fixed input, unroll that predicate into a Boolean circuit of polynomial size and fan-in at most two. Give each gate an output variable and forbid every incorrect input-output row by a clause of at most three literals. Require the final output to be true and include a tautological clause for any unused witness bit. Each accepting string has a unique extension to all gate variables. Thus the reduction preserves the count exactly. Conversely one can guess the bits selecting one of the two projects of each owner and verify equilibrium in polynomial time. This proves $\#\mathrm P$-completeness for both rows.

## Finite checks

[parties.py](parties.py) compares direct voter-level elections and unilateral changes with the algorithms above. [balancing.py](balancing.py) checks signed triples, load assignments, the two capacity choices and the two-voter reduction. It checks local deviations and small full elections, avoiding enumeration of every global strategy profile of the large constructions. These tests are finite illustrations. The arguments above give the general bounds.

```sh
python3 -IB parties.py --quick
python3 -IB balancing.py
```
