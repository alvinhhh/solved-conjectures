# Equilibria in project submission games

[Catalogue](../../README.md) · [Two voters](PROOF.md) · [One voter](SINGLE.md) · [Binary party lists](PARTIES.md) · [Ordered elections](ORDERED.md) · [Unit costs](UNIT.md) · [Degree two](DEGREE.md)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

**Deciding whether a pure equilibrium exists is $\Sigma_2^p$-complete for each of BasicAV, sequential Phragmén and the cost-utility Method of Equal Shares (MES).** For Phragmén this already holds when one voter approves a single project and a second voter approves every other project. With just one voter approving everything, the Phragmén problem is $\Delta_2^p$-complete.

## Question and results

Piotr Faliszewski, Łukasz Janeczko, Andrzej Kaczmarczyk, Grzegorz Lisowski and Grzegorz Pierczyński introduce the game in [*Project Submission Games in Participatory Budgeting*, §§2–3](https://arxiv.org/pdf/2508.09741v2#page=2). In the [discussion following Theorem 4.2](https://arxiv.org/html/2508.09741v2#S4.p11) they ask whether Phragmén remains intractable on party lists. They also give the existential-universal upper bound and anticipate exact second-level complexity for the three rules. Their Theorem 4.3 treats equal costs. We give matching hardness results and several restrictions under which the complexity changes.

Every hardness result in the following table uses **two proposers**. Completeness is under polynomial-time many-one reductions. MES uses the original stopping rule, without a completion step.

| Rule and restrictions | Pure equilibrium existence | Proof |
|---|---|---|
| Phragmén, party lists, two voters, one approving only one project | $\Sigma_2^p$-complete | [A single competing project](PROOF.md) |
| Phragmén, one voter approving all projects | $\Delta_2^p=\mathrm P^{\mathrm{NP}}$-complete | [Comparison of minima](SINGLE.md) |
| BasicAV or cost-utility MES, one voter approving all projects | $\Sigma_2^p$-complete | [Five consecutive ownership blocks](ORDERED.md) |
| Phragmén or cost-utility MES, unit costs, two approvers per project, distinct pairs, maximum voter degree three | $\Sigma_2^p$-complete | [Unit-cost reductions](UNIT.md) |
| Phragmén, same unit model at degree at most two | NP-complete even on disjoint paths or on disjoint cycles, with budget half the voter count | [Degree two](DEGREE.md) |
| MES, same degree-two model, budget half the voter count | Always exists and constructible in linear time | [Degree two](DEGREE.md) |

The degree-two results assume two proposers. A voter's degree is the number of projects they approve. The unit-cost hardness examples have overlapping approvals. They do not contradict the positive result for unit costs **and** party lists in Theorem 4.4. The unit-cost proofs are independent of the proposed equilibrium in Theorem 4.3. The [source note](UNIT.md#source-note-on-theorem-43) and [exact calculation](profile.py) give a profitable deviation from that particular profile.

## Model

A positive integer budget and all positive project costs are encoded in binary. The proposers partition the projects. Each submits an arbitrary nonempty subset of their projects and receives the **total cost** of their funded projects. An equilibrium allows no strictly improving unilateral replacement of the entire submitted subset. A party-list profile means that any two projects have identical or disjoint supporter sets. Projects of a given proposer can have different supporters.

Fix one strict priority on the potential projects and restrict it to each submitted set. The ordered and unit-cost reductions specify an order, which can be supplied directly or realized with labels under fixed lexicographic priority. The one- and two-voter Phragmén reductions work under every fixed priority. These conventions assume priority comparisons take polynomial time.

## Why the second level suffices

A candidate profile can be written with one bit per project. Universally quantify over the deviator and a legal replacement subset. The remaining test computes two elections and compares the proposer's payoffs. Here are the details ensuring this test has polynomial bit complexity even with unequal costs.

* **BasicAV** processes projects by decreasing approval count, buying each that fits and skipping the rest.
* **Sequential Phragmén** starts every voter at zero and accrues one unit per voter per unit of time. For a project of cost $c$ with nonempty support $S$, let $t_i$ be the last reset time of voter $i$, initially zero. Its next threshold is $(c+\sum_{i\in S}t_i)/|S|$. Take the earliest threshold and use priority at equality. If the project fits the public budget, buy it and reset its supporters. Otherwise drop it and continue without a reset. Unsupported projects never trigger. After each decision the remaining thresholds cannot be earlier than the current time. The common denominator of all reset times can be multiplied by at most the number of voters per purchase. Each step increases time by at most the largest cost.
* **Cost-utility MES** starts each voter with $B/N$ for budget $B$ and $N$ voters. Given balances $b_i$, discard from consideration any project with total supporter balance less than its cost $c$. For the rest, find the least $\theta$ satisfying $\sum_{i\in S}\min(b_i,\theta)=c$ by sorting the balances. Buy a project minimizing $\theta/c$, breaking ties by priority, and charge each supporter $\min(b_i,\theta)$. Stop if none is affordable. At the least such threshold, subtract all balances strictly below the threshold from $c$ and divide by the positive number of remaining supporters. Thus the common denominator of balances increases by a factor of at most $N$ per purchase. Balances stay between zero and $B$.

With $m$ projects each rule takes at most $m$ decisions. All these numbers and comparisons use polynomially many bits. This proves the claimed upper bound on arbitrary explicit profiles. The more restrictive upper bounds use separate arguments in their respective proofs.

## Verification

[KeySubmission.lean](../../lean/KeySubmission.lean) proves the exact test and both directions of the two-voter game equivalence. `KeySubmission.equilibrium_totals` identifies all early totals that occur at equilibrium. `KeySubmission.equilibrium_iff` gives existence. The written step from the election to this game is as follows.

* Use the lists of attainable early totals, including zero, for `X` and `Y`. The lists describe a finite set mathematically. The reduction outputs project costs directly and never enumerates exponentially many sums. The bit choices include 0 and 4, all Bob items attain $S$, and divisibility excludes $x+y=T-1$. The list `incs` consists of $P$ and the $d_i$ in increasing order. Its length is $f$ and its sum is $M+P$. For every early choice, taking $P$ and the complementary bits gives the required sublist.
* Bits and items precede every large project and are always paid. Thus only their totals matter. Positive costs make total zero equivalent to the empty early selection. Plain copies are interchangeable, and all other large-project choices are sublists of the sorted increments. Every such legal action is realizable by a submission.
* The first voter pays the cumulative cost of the first row up to time $D-1$, or up to $D$ when a simultaneous purchase has priority over the key. All thresholds are integral. The project competing at time $D$, if any, is a large project. The plain copies have identical cost, and the positive increments are distinct since $P$ is odd. A plain copy cannot tie the key, since its cumulative time is divisible by four and $D$ is not. Thus the totals and sublist determine any relevant tie. The formal priority function may depend on both actions. `KeySubmission.staged_payA` proves that resuming purchases after the key decision gives the same payoff as the final prefix formula.

[OrderedSubmission.lean](../../lean/OrderedSubmission.lean) models every submission by individual project choices. `OrderedSubmission.payoff_eq_scan` proves agreement with the ordered budget scan. `OrderedSubmission.binary_equilibrium_iff` characterizes equilibrium existence by a binary total with no complementary attainable item sum, under the numerical assumptions of the construction.

[SingleSubmission.lean](../../lean/SingleSubmission.lean) treats the two early lists and two later projects in the one-voter lower bound. `SingleSubmission.exists_equilibrium_iff` proves the equivalence with $f\le g$ from the stated subset-sum extrema. The upper bound for arbitrary proposer counts and the construction of the extrema from formulas are written proofs.

The encodings of quantified formulas, complexity classifications, general election algorithms and unit-cost arguments are written proofs. The following exact finite checks require Python 3.10 or later and only the standard library. They do not establish asymptotic complexity.

| Script | Coverage |
|---|---|
| [verify.py](verify.py) | Six formulas, 48,694 strategy pairs for each ordering of the two voters at ties |
| [single.py](single.py) | 2,306 small one-voter games and 16 formula pairs |
| [ordered.py](ordered.py) | 58 formulas and 3,060,378 full profiles |
| [unit.py](unit.py) | Local gadgets and selected deviations in 1,555 exact elections |
| [degree.py](degree.py) | Paths, cycles, response comparisons and clause tests |
| [profile.py](profile.py) | The stated profile in the source and a one-project deviation under both rules |

```sh
for file in verify single ordered unit degree profile
do
    python3 -IB "$file.py"
    python3 -IBO "$file.py"
done
```

The [binary party-list classification](PARTIES.md) is a written extension. It concerns the complexity of deciding existence on a given input. The [counterexamples to guaranteed existence](../binary-shares/README.md) address Appendix C separately.
