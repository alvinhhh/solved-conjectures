# Two proposers at voter degree two

[Question and scope](README.md) · [Hardness at degree three](UNIT.md)

Assume a finite simple graph with $N$ voters of degree at most two, $m$ unit projects with two approving voters each, and a fixed strict priority on all projects. Each of two owners has at least one project and may submit any nonempty subset of its projects. Utility is the number funded. The conflict graph on projects, with adjacency for a shared voter, is a disjoint union of paths and cycles. Isolated projects are allowed. All orders below list earlier projects first.

The difference between the rules appears already with the same half-voter budget. MES always has a pure equilibrium, computable in linear time. For sequential Phragmén the decision problem is NP-complete, even on disjoint unions of paths or on disjoint unions of cycles. The reduction tests a truth assignment by the priority order of purchases at time $3/4$.

## MES at half the voter count always has a pure equilibrium

**Theorem.** For the full ordered greedy matching, a pure equilibrium exists and can be constructed in linear time given the priority list. This applies to MES with budget half the number of voters, since every accepted project exhausts exactly its two voters. There is no global truncation of the matching.

First allow an owner to submit nothing. Write a binary variable for each submission. Direct each conflict from earlier to later. A project is taken exactly if submitted and none of its in-neighbors is taken. These are acyclic equations. Call a project with no in-neighbors a source and one with no out-neighbors a sink. A vertex other than a source or sink has one incoming and one outgoing arc. In particular a sink with two incoming arcs is the only place branches from earlier projects can meet.

We may fix submission bits successively if the chosen bit is weakly better for its owner for **every** assignment of the remaining bits, including the owner's other bits. This elimination is valid even for joint deviations by one owner. At an equilibrium of the restricted game, take an arbitrary deviation in the original game and restore the deviator's fixed bits in their elimination order. At each restoration the earlier fixed bits already agree, so the deviator's payoff cannot decrease. This produces a deviation in the restricted game.

1. Process non-sources in reverse priority order. Sinks can always be submitted. For another non-source, if its predecessor is taken the bit does nothing. Otherwise changing the bit from zero to one flips acceptance there, and the change travels down its unique directed chain through already fixed submitted projects, alternating the acceptance bits. A fixed omission stops the change. Up to the terminal sink the changes are deterministic conditional on the initial project being free. A two-input sink has one other predecessor whose acceptance cannot be affected by the change, since this chain has no branch. Its contribution to the owner's payoff difference is either zero or a fixed signed unit. This also covers the case where the two arms originated at a common source. Thus, when free, the difference is an integer constant or one of two consecutive integers. It cannot have both strict signs. Fix a weakly better bit, using either choice if always indifferent.
2. The remaining source bits are independent inputs. Each nonsink downstream of a source depends on at most that one source. Each two-input sink depends on at most two sources, and only through its incoming chains. For a source, the change in its owner's count on switching it on is an integer constant plus at most one optional signed unit per *own* sink with a second, distinct free source feeding it. Indeed, all intermediate functions on a chain are constants, identities, or complements. A sink reached twice from the same source only gives a unary term. If the source has at most one such own sink, fix a weakly better bit by the same integer argument. This includes isolated projects. It suffices to perform this test once per source, with all sources still considered free, and then fix the chosen bits together. Each chosen bit was weakly better for every setting of the others.
3. Each remaining source now has both outgoing arms ending in sinks of its own owner. In particular a sink depending on two remaining sources can involve only sources of the same owner. Each payoff is a sum of constants, unary terms and pair terms, with no pair term mixing owners' free variables. Each owner can independently maximize the terms of its payoff involving its own free bits. A simultaneous choice of these maxima is a restricted equilibrium and hence an equilibrium of the original relaxed game.

**Running time.** In step 1 store a pair of two-owner count differences for each non-source $v$, conditional on its being free. One entry is for each possible bit $b$ of the other predecessor at the eventual two-input sink. This bit is merely a parameter, and unreachable values may be included. Let $\mathbf e_v$ denote the unit vector for the owner of $v$. At a non-sink $v$ with successor $w$, its difference between switching on and off is $\mathbf e_v$ minus the downstream difference, because taking $v$ blocks $w$. The downstream term is zero for a fixed omission, $(1-b)\mathbf e_w$ for a submitted two-input sink, $\mathbf e_w$ for a submitted one-input sink, and the stored difference for a submitted internal $w$. This gives both entries in constant time per project in reverse order. Sinks themselves are submitted directly.

A forward pass now records for each non-sink its dependence on its one source by a two-entry truth table. A sink needs at most four entries. Summing the corresponding count contributions into source terms and sink pair terms takes linear time. Step 2 uses at most two neighboring source inputs per marginal. The interaction multigraph in step 3 has degree at most two, counting parallel edges separately. Add parallel terms and optimize unary and neighboring pair terms by a two-state path dynamic program, fixing the first bit both ways on a cycle and closing its last edge. Retain maximizing choices. These operations take $O(N+m)$ time and space with word-sized indices and counts, including construction of the conflict graph from the ordered projects.

Finally, at most one owner can be empty at a relaxed equilibrium, since otherwise a singleton wins. An empty owner cannot win by submitting any singleton, so add an arbitrary singleton of that owner. It is blocked when reached and the outcome stays the same. The owner's alternatives have not changed. Its opponent already obtains its maximum matching size, since it could submit a maximum matching against no opposition. It cannot improve either. This restores the nonempty convention.

## Sequential Phragmén with an arbitrary integer budget

**Theorem.** Deciding pure equilibrium existence for two proposers is NP-complete on simple graphs of maximum voter degree two. This remains true with $B=N/2$ on linear forests, and separately on disjoint unions of cycles. There is a linear-size reduction with cycles and two-edge paths and a polynomial-size reduction using paths alone. After reading the budget and capping it at $m$, a best response to given submissions is computable in $O(N+m^3)$ word operations. If the maximum degree is at most one, both owners submitting all projects is an equilibrium, since the outcome is the budget prefix of submitted projects.

### Purchase times and membership in NP

For analysis run the election without its seat limit. The actual election takes the first $B$ purchases, or all purchases if fewer. The ordering key is purchase time followed by the fixed priority. Separate components can be run separately and merged by that key.

At time $1/2$ the purchased edges form the greedy matching on submissions. Every submitted edge left over is adjacent to a matching edge. In the conflict graph, the remaining submitted projects form singletons and adjacent pairs. A singleton touching one cleared voter is bought at time $3/4$, when the two balances sum to $(3/4-1/2)+3/4=1$. One touching two cleared voters is bought at time $1$. In a remaining pair, the common voter is free and the two outer voters have been cleared at time $1/2$. Both projects become affordable at $3/4$. The earlier one in the fixed priority wins, and the other is purchased at time $9/8$, solving $(t-3/4)+(t-1/2)=1$. These are all possibilities, including the case of a three-cycle.

Here is a direct best-response algorithm. Enumerate a cutoff key among the four times crossed with the project priorities, allowing also the full schedule. Label each project by absence or one of the four times. Fix the opponent's submission indicators and permit the responder to choose its own. Validity is local on three consecutive projects. A submitted project is in the first round exactly when it has no earlier-priority first-round neighbor. For all others the singleton and pair rules above determine its label from its neighbors' labels and priorities. These tests characterize the actual schedule, by induction over priority for the first round and then by the remaining component types.

For a given cutoff, use a path dynamic program remembering the last two labels and testing the middle project when its right neighbor is appended. Use absent boundary symbols on a path. On a cycle guess the first two labels and check the two closing triples. In addition to these constant-size data, store the total count through the cutoff and the responder's nonempty submission flag. For each state retain the maximum responder count through the cutoff, adding a project's contribution once when it is labeled. Traverse components consecutively, carrying the count, flag and maximum across component boundaries after checking all local constraints. Future possibilities depend only on the retained state, so smaller values for that state can be discarded.

Accept outcomes with exactly $B$ purchases through the cutoff, or the full schedule with at most $B$ purchases. Require nonempty response. One may cap $B$ at $m$ after reading it. If $B=0$ any legal response works. Otherwise the actual last purchase or the full schedule always furnishes such a cutoff. There are $O(m)$ cutoffs and $O(m)$ states per project with constant branching. This takes $O(N+m^3)$ time including preprocessing, with a maximizing response recovered by backtracking at the best cutoff. Thus one can verify both best-response inequalities for a guessed equilibrium in polynomial time.

### Reduction from 3-SAT

Take $q\ge1$ clauses, each with three literal positions, allowing repeated variables or literals. Ignore unused variables. Write $M=3q$ and $W=2M$. Call the owners $D$ and $A$. The desired equilibrium counts and the budget are
$$
K=5M+2,\qquad L=5W,\qquad B=K+L.
$$
We work entirely with prefixes at time $3/4$, after all first-round purchases. Equivalently, a cut in the priority list counts every first-round purchase and just the second-round purchases through that position. Statements about counts at a cut always refer to the untruncated schedule.

#### Variable cycles owned by D

For a variable occurring $n$ times, make a cycle of $7n$ projects, in consecutive blocks of seven, one per occurrence. Number the positions in each block $0,\ldots,6$ in cyclic order. Positions $0,2$ are earlier in priority than $1,3,6$, which are earlier than $4,5$, globally across blocks. Thus the only local priority minima are $0,2$.

**Capacity and equality.** At most $5n$ projects of this cycle can be bought by the end of time $3/4$, for any submission. Equality forces exactly one of the following two funded patterns on the entire cycle.

| Value | First round in each block | Second round in each block | Unfunded through the second round |
|---|---|---|---|
| True | $0,3$ | $1,6,4$ | $2,5$ |
| False | $2,6$ | $1,3,5$ | $0,4$ |

To prove this, consider runs of consecutive projects funded by that time. Projects bought in the same round are nonadjacent. A second-round project has exactly one first-round neighbor, since it needs exactly one voter cleared earlier. Each run therefore contains exactly one first-round project, with at most one second-round project on each side. In particular the whole cycle cannot be funded. A run of three needs a center earlier than both neighbors, since each neighbor was submitted and has no other first-round neighbor that could have blocked it. Thus its center must be in position $0$ or $2$. Those two positions in one block cannot both center triples. If $f$ projects are funded in $r$ runs, then
$$
f\le 2r+n,\qquad r\le 7n-f,\qquad f\le 5n.
$$
Equality requires $2n$ runs, exactly $n$ triples and $n$ pairs, separated by exactly one missing project each. There is one triple center in every block. Consecutive triple centers around the cycle are at distance $4+3h$ with $h$ intervening pairs. Possible distances from the block positions are $5,7,9$, so only $7$ works. The centers are all at $0$ or all at $2$, with one pair between consecutive triples. The priority of $3$ before $4$ and $6$ before $5$ gives the pair winners in the table. No other submitted but unfunded project changes this reasoning. Conversely submitting exactly either pattern's five projects per block realizes the indicated purchases.

For a positive occurrence the project in position $6$ goes immediately before its clause test and the project in position $3$ goes after. For a negative occurrence reverse these roles. Thus of the two projects only one is a second-round purchase in the table, and that purchase is before the test precisely when the literal is true. The other project is a first-round purchase, already included in the first-round total.

#### Eight-cycle components with both owners

Make $W$ copies of an eight-cycle. Number its projects $0,\ldots,7$ in cyclic order. Owner $D$ has $0,3$ and $A$ has the rest. Within a copy use priority
$$
6,\ 2,\ 4,\ 7,\ 3\quad\mid\quad 1,\ 0,\ 5.
$$
The first five entries of this local order precede all tests and the last three follow them. Consider a cut between the two groups.

* If $D$ submits both its projects, any response gives $A$ at most four at the cut, and four implies at least one purchase for $D$. Indeed, at most one of $1,2$ and at most one of $4,5$ can count, since $1,5$ can count only in the first round and lose then to $2,4$ respectively if present. Four requires both $6,7$, hence $6$ wins in the first round and $7$ in the second. Project $5$ cannot count, so $4$ wins. If $2$ were submitted, it would block $1$, and $0$ would win in the first round, preventing $7$ in the second. Thus $2$ is absent and $1$ wins. Project $3$ is then bought at $3/4$ because $4$ won and $2$ is absent.
* Against any subset of $D$'s two projects, the low choice $\{2,4,7\}$ gives $A$ exactly three and $D$ zero at the cut. All three are first-round winners. Project $3$ has two cleared voters, and $0$ is behind the cut in the second round.
* Against any subset of $D$'s projects, the high choice $\{1,4,6,7\}$ gives $A$ exactly four and $D$ at most one. Projects $1,4,6$ win first and $7$ wins at $3/4$ ahead of $0$. Only $3$ can count for $D$ by the cut.

These statements concern the same fixed priority, with no dependence on which projects were submitted.

#### Two-edge paths and global priority

Add $W$ disjoint two-edge paths owned by $A$ and one by $D$. In any such path at most one project counts before its later edge's second-round position. Both count from that position on if both are submitted. When only the later edge is submitted, it wins in the first round and the same upper bound still holds.

The complete priority is the following concatenation, ordered arbitrarily within groups subject to the indicated internal constraints.

1. Place variable positions $0,2$ and the first edge of each two-edge path. Place the early group of every eight-cycle in its displayed internal order. Place all variable positions $1$.
2. For $j=1,\ldots,q$ in order, place the three before-test projects of clause $j$, then a batch of later edges of $A$'s paths, then the three after-test projects. The batch has size one for the first clause and three thereafter. The **clause cut** is just after the batch, before the after-test projects.
3. Place all variable positions $4,5$. Then place all remaining later edges of $A$'s paths. The **final cut** is here.
4. Place the later edge of $D$'s path and then the late group of every eight-cycle in its displayed order.

All groups respect the variable and eight-cycle priorities. The cumulative number of later $A$-path edges at cut $j$ is $h_j=1+3(j-1)\le W$. Put
$$
R_j=W-h_j+1=2M-3(j-1).
$$
These are distinct integers in $[1,W]$. The construction has $7M+8W+2W+2=27M+2$ projects and linearly many voters. Every component is simple, and the priority is a single ordinary order used in every round.

#### What each player can obtain

At a prefix with at least $L+1$ purchases for $A$ and at most $K-1$ for $D$, the actual outcome gives $A$ at least $L+1$. This follows by looking at the $(L+1)$st such purchase. Conversely, if $D$ reaches $K$ before $A$ can reach $L+1$, the budget funds at least $K$ for $D$.

**Owner A always has a strategy guaranteeing at least $L$.** Submit all its paths and the low choice in every eight-cycle. By the final cut $A$ has $2W+3W=L$, while $D$ has at most $5M+1=K-1$ from its variable cycles and path together, and zero from the eight-cycles. This holds for arbitrary $D$ submissions.

**For every fixed A submission there is a D reply attaining at least $K$.** Let $D$ submit its path and both of its projects in every eight-cycle. Let $d$ count the eight-cycles giving $A$ four at the cuts. This depends on the fixed $A$ submission and the fixed $D$ submissions in those components only. All eight-cycles together give $A$ at most $3W+d$ and $D$ at least $d$ throughout the tests.

Choose an assignment and submit the indicated variable patterns. Write $s_j$ for the number of true positions of clause $j$. From just before its batch through cut $j$ the variable cycles contribute
$$
V_j=3M+3(j-1)+s_j.
$$
Indeed there are $2M$ first-round winners, $M$ shared second-round projects at position $1$, one second-round project per prior occurrence, and one per true position of the current clause. Before the first batch $A$ has at most $W+4W=L$, even including every possible early eight-cycle purchase. Through cut $j$, its count is at most
$$
W+h_j+3W+d=L+1+d-R_j.
$$
Thus the batch can take $A$ past $L$ only if $d\ge R_j$. Already **before** that batch $D$ has at least
$$
1+V_j+d=K-1+s_j+d-R_j.
$$
This is at least $K$ whenever $d>R_j$, or when $d=R_j$ and $s_j\ge1$. There is at most one equality $d=R_j$, so for this fixed reply problem choose any assignment satisfying that single clause if it occurs. No purchases for $A$ intervene between batches, apart from the final batch of remaining path edges. Before the latter batch $D$ has at least $5M+1+d=K-1+d$. If $d=0$, $A$ cannot exceed $L$ through the final cut. Otherwise $D$ has reached $K$ already. The next priority position after the final cut, the second edge of $D$'s path, ensures $K$ even when $d=0$. This proves the reply bound for arbitrary $A$, including submissions that omit some path edges.

If the formula is satisfiable, the very same proof works against every $A$ with one fixed satisfying assignment. That $D$ strategy guarantees $K$. Pair it with the $A$ strategy guaranteeing $L$. Their counts exhaust the budget. Neither can profitably deviate because the opponent's guarantee continues to hold.

**If the formula is unsatisfiable, no D strategy can keep A at or below $L$.** Fix any $D$ submission. Have $A$ submit all its paths and use the high choice in precisely $d$ eight-cycles and the low choice in all others. Their combined contribution is exactly $3W+d$ for $A$ and at most $d$ for $D$ at every test.

* If the variable cycles give fewer than $5M$ by the final cut, choose $d=1$. At that cut $A$ has $L+1$ and $D$ has at most $(5M-1)+1+1=K-1$.
* Otherwise all variable cycles attain capacity, since every variable second-round priority is before the final cut. The equality characterization gives one assignment. Some clause $j$ has $s_j=0$. Choose $d=R_j$. At cut $j$ the $A$ count is exactly $W+h_j+3W+R_j=L+1$, while the $D$ count is at most $1+3M+3(j-1)+R_j=K-1$.

In either case the budget funds at least $L+1$ projects of $A$. At any equilibrium the two reply bounds force counts at least $K,L$, hence exactly $K,L$. The last deviation rules this out when the formula is unsatisfiable. All exhibited strategies are globally nonempty. This proves the equivalence and NP-completeness.

### A small failure of universal existence

A separate example already fails within the initial matching round for the decisive deviations. On a six-cycle number the projects $0,\ldots,5$ in cyclic order and add an isolated project $6$. Give $D$ projects $\{0,1,2,5\}$, $A$ the rest, priority $0,3,2,4,1,5,6$, and budget three.

Against a fixed $A$, if $3$ is submitted then $D$ can submit $\{1,5\}$ to win two, since $3$ blocks $4$. If $3$ is absent then $D$ can submit $\{0,2\}$ to win two. Against a fixed $D$, if $0$ is submitted then $A$ submits $\{3,6\}$ to win two, since $0,3$ block the other cycle projects. If $0$ is absent, $A$ submits $\{4,6\}$. Then $4$ blocks $5$ and at most one of $1,2$ can win at time $1/2$. Both $A$ projects fit. Equilibrium would require at least four purchases with a budget of three.

## Strengthening for Phragmén on a disjoint union of paths

The preceding reduction has linear size. The following variant gives **NP-completeness even for a linear forest**, with polynomial growth in size. It uses the same two owners, budget convention, and priority rule.

First, delete project $5$ from every eight-cycle, leaving a seven-project path in order $6,7,0,1,2,3,4$. Retain the priority restricted to that path. The low and high choices do not use $5$. The upper bound for $A$ also holds because deleting $5$ merely restricts $A$'s earlier strategy set.

Replace a variable cycle by a path of $n$ consecutive blocks in the spatial order
$$
(5,6,0,1,2,3,4).
$$
The position numbers still indicate exactly the same priority groups as above. In particular $5$ and $6$ now belong to the block of the $0$ that follows them. Each of the two rows of the table, used uniformly, is achievable with that same timing. In the true row the runs inside a block are $(6,0,1)$ and $(3,4)$. In the false row they are $(5,6)$ and $(1,2,3)$. Neither uniform choice joins runs across a block boundary.

**Bounded exceptions.** At most $5n$ purchases are possible through the second round. At equality, at most 16 blocks can be marked so that every remaining contiguous stretch has the exact funded projects and round labels of one uniform row.

Indeed, with $r$ funded runs and $f$ purchases the old bound $f\le2r+n$ still applies, and $r\le7n-f+1$. Hence $3f\le15n+2$ and $f\le5n$. At equality let $t$ be the number of triples and $u$ the number of singletons. Then
$$
2n\le r\le2n+1,\qquad (n-t)+u=2r-4n\le2.
$$
There is at most one missing project beyond the mandatory one between every two consecutive runs, since $2n-(r-1)\le1$. Call a link between consecutive blocks good if both have triple centers, no singleton lies between those centers, and there is no extra gap there. At most four links touch a block without a center, at most two more contain a singleton between consecutive centers, and at most one more contains an extra gap. A good link forces distance seven and one intervening pair by the same $4+3h$ calculation. It forces identical center positions and the prescribed timing on the segment between the centers. Mark the first and last blocks and the endpoints of every link that is not good. At most $2+2\cdot7=16$ blocks are marked. A block with both links good is fully covered by their two center-to-center segments, proving the assertion. Small paths with no unmarked blocks satisfy this bound as well.

Let $p$ be the number of occurring variables of the original formula. Use
$$
E=112p,\qquad T=E+1,\qquad P=16p+1.
$$
Make $P$ consecutive passes through the original list of clauses. Each clause test now has $T$ copies of each of its three literal positions, for $3T$ blocks per test. Put the blocks along each variable path in pass order, then test order. Set $Q=Pq$, $M=3TQ$ and as before $W=2M$, $K=5M+2$, $L=5W$, $B=K+L$. The order within each test places all $3T$ before-test positions, then a batch of $A$-path edges, then all $3T$ after-test positions. Change the cumulative batch counts and thresholds to
$$
h_j=1+3T(j-1)+E,\qquad R_j=W-h_j+1=2M-3T(j-1)-E,\qquad 1\le j\le Q.
$$
These cumulative counts increase and stay within $W$, since $h_Q=1+M-3T+E\le W$. All remaining $A$-path edges still go in the final batch.

For a uniform assignment, $V_j=3M+3T(j-1)+Ts_j$, with $s_j$ counting true positions in the original clause. The bound on $A$ at test $j$ is unchanged in form, $L+1+d-R_j$. Before the batch, $D$ has at least
$$
K-1-E+Ts_j+d-R_j.
$$
For $d\ge R_j$ this reaches $K$ if the clause is satisfied or if $d\ge R_j+E+1$. For a fixed $A$ the intervals $[R_j,R_j+E]$ are disjoint, since successive thresholds differ by $3T$. Thus at most one clause needs to be satisfied for the reply bound. One satisfying assignment still works uniformly in the yes case. The first and final batch arguments are unchanged.

For an arbitrary $D$ submission falling short of variable capacity at the final cut, the earlier $d=1$ response still works. At capacity, mark the exceptional blocks as above, at most $16p$ in total. At least one whole pass contains no marked block. For each variable its blocks in that pass are contiguous and use one row, yielding a single assignment for the pass. If the formula is unsatisfiable, some test $j$ in that pass has no true literal. Compare the actual variable counts to those obtained using the row of each unmarked stretch and an arbitrary row on each marked block, summing the table contributions block by block. The latter is just an accounting bound and need not be a realizable submission. Each marked block can affect the count by at most seven. Every earlier test contributes one extra second-round purchase per occurrence in the table, regardless of its row, and every future occurrence contributes just its baseline three. Thus the actual variable count at cut $j$ is at most
$$
3M+3T(j-1)+7\cdot 16p=3M+3T(j-1)+E.
$$
Selecting $d=R_j$ high choices gives $A$ exactly $L+1$ and $D$ at most $K-1$ through that cut. This completes the path-only reduction. Its number of projects is $O(p^2q)$.

## Matching the half-voter budget without isolated voters

The Phragmén hardness also holds at exactly the MES budget $B=N/2$. In the cycle construction there are $N=7M+8W+3W+3=29M+3$ voters and $2B=30M+4$. The path construction has $p$ more voters from opening the variable cycles. Replacing an eight-cycle by a seven-edge path keeps its eight voters.

Add $M+1$ further two-edge paths owned by $D$ in the cycle version, or $M+1-p$ in the path version. For every added path put the first project in the initial priority group and the second after all existing priorities. Increase both $K$ and $B$ by one per added path and leave $L$ unchanged. Through every tested cut, including the original path's second purchase immediately after the final cut, each added path gives at most one purchase and exactly one if $D$ submits both projects, as it does in its prescribed replies. This shifts the bounds for $D$ by precisely the allowed amount. Each addition raises $N$ by three and $2B$ by two, giving $2B=N$ with no isolated voter.

The cycle version can additionally make **every voter have degree exactly two**. Close each two-edge path, including the added ones, to a triangle by an edge of the same owner placed last, after all preexisting priorities. Prescribed submissions omit the new edge. An arbitrary submission in a triangle still buys at most one project by the first round and at most two through the second round. Its second purchase cannot precede the second original edge's position at time $3/4$, since buying twice requires two submitted projects and the first-round winner is the earliest one. Thus every path bound used above remains valid. There are no new voters, so the half-voter budget is preserved.

## Finite checks

The accompanying [degree.py](degree.py) runs directly with Python 3.10 or newer and no packages. It simulates purchases by solving for the next affordable project from the two voter balances at each step. Its small checks cover the following.

* Weak elimination and the resulting MES equilibrium on 2,396 color and priority choices for connected paths and cycles with two to five projects, identifying color swaps and cycle rotations.
* Simultaneous maximization of own count and minimization of opponent count in the first round for 27,520 fixed submissions in the same small instances, and joint attainment on paths.
* All 105 legal profiles of the seven-project counterexample and all 384 submission subsets of the mixed eight-cycle and seven-edge path combined.
* All 33,024 submission subsets of the one- and two-block variable cycles and paths, using one permitted priority per component. The check tests capacity, the cycle equality claim, and attainability of both uniform rows.
* The actual global priority, clause cuts, final cut and budget outcome in 104 canonical profiles for two formulas with two clauses each, one satisfiable and one unsatisfiable, in both the original and padded all-cycle constructions. This last check ranges over both uniform truth values and all numbers of high choices. It does not enumerate arbitrary global deviations.

The proofs above handle all submission profiles and all formula sizes. The finite checks serve only to catch small mistakes in the constructions.
