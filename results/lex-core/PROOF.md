# Verifying the lexicographic core on strict rankings

[Question and verification](README.md) · [Lean results](../../lean/LexCore.lean)

## 1. Problem and results

We use [Pierczyński and Skowron, Definition 1 and equation (1)](https://arxiv.org/pdf/2108.01987#page=4) for discrete committees. There are $n\ge1$ voters, $m$ candidates, explicit strict rankings and a supplied committee $W$ with $1\le k=|W|\le m$. A voter prefers $T$ to $W$ if the first candidate at which their membership vectors differ belongs to $T$. A **block** consists of a nonempty coalition $S$ and a set $T$ satisfying

$$
n|T|\le k|S|,\qquad T\succ_i W\quad(i\in S).
$$

The committee belongs to the core if there is no block. As usual the deviating coalition must be nonempty. Allowing the pair $S=T=\varnothing$ would make the definition vacuous against every committee.

**Theorem.** On strict rankings verification is $\mathrm{coNP}$-complete even with a common favorite. On recursively single-top-crossing profiles it takes polynomial time, without requiring any order certificates. In particular it is polynomial on ordinary single-peaked and single-crossing profiles.

These are strict-ranking cases of [Question 2, p. 19](https://arxiv.org/pdf/2108.01987#page=19). A common favorite guarantees single-top-peakedness, single-top-crossingness and top monotonicity on the original profile by [Definitions 8–10 and Propositions 1–2](https://arxiv.org/pdf/2108.01987#page=7). The recursive condition of [Definition 11](https://arxiv.org/pdf/2108.01987#page=9) requires single-top-crossingness after every deletion of candidates, allowing a different voter order each time. The two ordinary domains in the theorem are closed under deletions and meet this condition.

Allowing ties already gives hardness through approval elections by [Brill, Gölz, Peters, Schmidt-Kraepelin and Wilker, Theorem 5.3](https://arxiv.org/pdf/1911.08365#page=13). See also [Munagala, Shen and Wang, Theorem 3.1](https://arxiv.org/pdf/2209.14468#page=6) for bounded approvals. The strict-ranking question differs from [Aziz et al., Theorem 5](https://arxiv.org/pdf/1701.08023#page=16), which uses a coordinatewise improvement and a different quota. [Two small examples](https://github.com/alvinhhh/solved-conjectures/blob/8c733b0a6dabe9d143a706511ed4c209f0d97702/results/full-local-stability/PROOF.md#6-a-distinction-between-two-definitions) separate the tests.

## 2. The common prefix forces unanimous support

A proposal is a polynomial certificate of nonmembership. Compare it with $W$ on every ballot and use the entire set of its supporters as the coalition.

We adapt the edge-voter construction of [Aziz, Lang and Monnot, Theorem 2](https://arxiv.org/pdf/1803.06644#page=8) for Pareto optimality. The extra common prefix makes it impossible for a proper subset of the voters to afford a proposal anyone prefers.

Take a Vertex Cover instance with $n\ge1$ edges and bound $1\le b\le |V|$. Trivial cases can be decided directly. Put $k=nb+1$. Introduce disjoint ordered lists $A$ of $k-b$ names and $D$ of $b$ names, all separate from the vertex candidates. Supply the committee $W=A\cup D$. Each edge gives one ballot, in this order.

1. All of $A$ in the fixed order.
2. The two endpoints of the edge in increasing vertex order.
3. All of $D$ in the fixed order.
4. The remaining vertices in increasing order.

A preferred proposal must keep every member of $A$. An omission would be the first difference and would favor $W$. Consequently any block needs at least

$$
\frac{n(k-b)}{k}=n-\frac{nb}{k}>n-1
$$

supporters, so it needs everyone. It uses at most $b$ vertices since $|T|\le k$. An edge voter prefers such a proposal exactly when at least one endpoint is included. If neither is included and a member of $D$ is absent, that omission favors $W$. Keeping all of $D$ as well as $A$ instead forces $T=W$. Thus the vertices in any block form a cover. Conversely, adding any cover of size at most $b$ to $A$ gives an affordable unanimous improvement.

All lists have polynomial length. Copying every voter $k$ times multiplies the maximum supporting coalition and the electorate by the same factor for every proposal. This yields hardness also with at least as many voters as seats and an integral number of voters per seat.

## 3. The price of an active set

Write $B=T\mathbin{\triangle}W$ for the symmetric difference. For nonempty $B$ let $g(B)$ be the number of voters whose favorite in $B$ lies outside $W$. These are exactly the supporters. Each selected member of $W$ in $B$ subtracts one from $|T|$, while each selected outsider adds one. Equivalently, a block exists precisely when some $B$ with $g(B)>0$ satisfies

$$
kg(B)+n|B\cap W|-n|B\setminus W|\ge nk. \tag{1}
$$

For the recursive case it is useful to retain only the **active** names $A$, those that are first in $B$ on at least one ballot. Every voter has the same favorite in $A$ as in $B$. Define

$$
U(A)=\{d\in W\setminus A:\text{ some voter ranks }d\text{ above all of }A\}.
$$

Every name in $U(A)$ must be kept in $T$, since it cannot occur in $B$. All active outsiders must also be paid for. Conversely, for any nonempty $A$ in which every name is active, take

$$
T=(A\setminus W)\cup U(A).
$$

Then $T\mathbin{\triangle} W$ consists of $A$ and exactly those additional winners that never beat the best of $A$. All favorites remain unchanged. Thus this is the cheapest proposal for the prescribed active set. There is a block if and only if some such $A$ contains an outsider and

$$
kg(A)-n|A\setminus W|-n|U(A)|\ge0. \tag{2}
$$

The existence of an active outsider ensures positive support.

## 4. Paths of active names

Write $P(x,y)=\{v:x\succ_v y\}$, and $N$ for the voters. Consider a sequence $x_1,\ldots,x_t$ satisfying

$$
\varnothing=P_0\subsetneq P_1\subsetneq\cdots\subsetneq P_t=N,
\qquad P_i=P(x_i,x_{i+1})\quad(1\le i<t).
$$

This includes the one-name path. Let $I_i=P_i\setminus P_{i-1}$. On **any** strict profile these nonempty blocks give the exact favorites among the listed names. A voter in $I_i$ ranks

$$
x_i\succ x_{i+1}\succ\cdots\succ x_t,\qquad
x_i\succ x_{i-1}\succ\cdots\succ x_1.
$$

Both chains follow from membership in all $P_j$ for $j\ge i$ and none for $j<i$. In particular the path cannot repeat a name, and all its names are active.

Conversely, restrict a recursive profile to an active set $A$. Choose a single-top-crossing voter order for this restriction. Voters with a common top form an interval. If two such voters surrounded a voter with a different top, both would prefer their shared top to that middle voter's top, contrary to single-top-crossingness. List the successive top names as $x_1,\ldots,x_t$. For $i<j<l$, every voter of block $i$ must rank $x_j$ above $x_l$, or that voter and one from block $l$ contradict the condition at a voter of block $j$. The reverse direction follows by the same reasoning. Together with the top of each block, these comparisons give both displayed chains. Hence $P(x_i,x_{i+1})$ consists exactly of the first $i$ blocks. Every required $A$ occurs on a path, even though the witnessing voter order need not be known.

## 5. A bounded gap

For a winner $d$ let $u_i(d)$ equal one if at least one voter of $I_i$ puts $d$ above $x_i$, and zero otherwise. Members of $A$ give only zeros. The other winners with at least one occurrence of one are exactly $U(A)$.

**Lemma.** On a recursive profile, for a path as in Section 4 and a winner $d$ outside the path, there are at most two zeros between any two ones for $d$.

**Proof.** Suppose there are three such zeros, and denote their active names in path order by $x,y,z$. Take a witnessing voter at each of the two ones. On restriction to $\{d,x,y,z\}$ their orders are respectively

$$
d\succ x\succ y\succ z,\qquad d\succ z\succ y\succ x,
$$

by the chains in Section 4. Each of $x,y,z$ is also a top name in this restriction. Its own block is nonempty, it wins there against the other two, and its zero entry means it wins there against $d$.

By recursiveness this four-name restriction is single-top-crossing. It is therefore single-top-peaked by [Proposition 2](https://arxiv.org/pdf/2108.01987#page=8). Every name is top for someone, so Definition 9 imposes the ordinary single-peaked condition on the axis. At least two of $x,y,z$ are on the same side of $d$. Both voters with favorite $d$ must prefer the nearer of these two, contradicting the opposite rankings. $\square$

The lemma permits gaps. For example, take the four rankings

$$
d\,a\,b\,e\,c,\quad b\,d\,a\,e\,c,\quad e\,d\,c\,b\,a,\quad d\,c\,e\,b\,a.
$$

For $W=\{d\}$ and the active path $(a,b,e,c)$ the pattern for $d$ is $1,0,0,1$. The profile is recursive. On any restriction containing $d$, the induced axis from $b,a,d,c,e$ is single-top-peaked. Only $b,d,e$ can be top. Of these only $d$ can be internal, and the voters with peak $b$ or $e$ rank $d$ second. Without $d$ the axis $a,b,e,c$ is single-peaked and remains so under deletion. Every restriction is therefore single-top-crossing by Proposition 2. Thus resetting the count after just two zeros could count the same winner twice.

## 6. The recursive algorithm

Use zeros before the beginning of the path. Charge $d$ at position $i$ precisely if

$$
u_i(d)=1,\qquad u_{i-1}(d)=u_{i-2}(d)=u_{i-3}(d)=0.
$$

The first one is charged. By the lemma every later one has another one in the preceding three positions, so it is never charged. Let $c_i$ be the number of winners charged at $i$. Equation (2) becomes the additive path score

$$
\sum_{i=1}^t\left(
\mathbf 1_{x_i\notin W}\big(k(|P_i|-|P_{i-1}|)-n\big)-nc_i
\right).
$$

For every pair of names precompute $P(x,y)$ and its size. For every triple of consecutive names precompute the block $I_i$ and all $k$ bits $u_i(d)$. Mark triples with non-nested or equal consecutive sets invalid. A left boundary supplies $\varnothing$ and a right boundary supplies $N$, so a single name is also covered. Precomputation takes $O(m^3kn)$ operations after tabulating ranks.

Use a longest-path dynamic program. A state stores the last five names, padded on the left, and whether an outsider has appeared. Start with any first name at score zero and set the bit according to whether that name is an outsider. When appending $x_{i+1}$, require $P_{i-1}\subsetneq P_i$ and $P_i\ne N$ and collect the summand for $i$. Alternatively terminate with the boundary $P_i=N$ and collect that last summand, again requiring strict inclusion. The six available names $x_{i-4},\ldots,x_{i+1}$ give all four triples needed for the charge. The size of the latest comparison set strictly increases, so there can be no cycle. Keep the greatest score at each state. Chains of strict inclusions prevent repetitions without storing any earlier names.

This takes $O(m^5)$ states and $O(m^6)$ transitions at $O(k)$ operations each. Including precomputation, the total is $O(m^3kn+m^6k)$. Accept a block exactly when the greatest terminal score with an outsider is nonnegative. The active-set equivalence, path characterization and charge calculation prove correctness. Backtracking gives the set in Section 3 and its supporting voters. All calculated scores use polynomially many bits. This is an algorithm on the promised domain and makes no recognition assumption.

## 7. Shorter algorithms on two ordinary domains

These variants use equation (1) directly. Credit each selected name of $B$ with $n$ if in $W$ and $-n$ otherwise. Add $k$ for each voter whose favorite in $B$ is outside $W$. Require an outsider and a score at least $nk$. Since the resulting proposal has positive size, a passing score implies positive support.

**Single-peaked.** Given a candidate axis, take increasing paths of selected names. Peaks strictly left of the first name choose it, and peaks at or right of the last choose that last name. On each arc $x<y$, voters with peaks in $[x,y)$ choose between $x$ and $y$ by their ballot. No selected name farther out can do better. These disjoint classes count every voter once, so ordinary longest path with an outsider bit suffices in $O(nm^2)$ time.

An axis can be found by fixing one ballot. Put its favorite at the center, assign a side to each other name, and put the names on each side in decreasing preference moving away from the center. This parametrizes all axes on which the chosen ballot is single-peaked. For a triple $a,b,c$ in that ballot's preference order, the middle on the axis is $b$ if $b,c$ have the same side and $a$ otherwise. Whenever a voter puts $b$ last among the three, require opposite sides for $b,c$. Whenever a voter puts $a$ last, require equal sides for $b,c$. Solve the resulting equality and inequality constraints by graph traversal. They are sufficient since no ballot can rank the middle of an axis triple last, exactly the no-valley condition. The construction takes $O(nm^3)$ time.

**Single-crossing.** Given a witnessing voter order, order the names by the first voter's preference and write $x<y$ in this order. Then $P(x,y)$ is a prefix of size $h(x,y)$. The active path is increasing in candidate order and its switch times are strictly increasing integers between $0$ and $n$. This follows by ordering the consecutive favorite blocks along the voter order, or directly from the chains in Section 4. Conversely the switch condition suffices.

Including any inactive member of $W$ that stays below the active favorite on every ballot adds $n$ at no cost. No inactive outsider is needed. No earlier name than the first active one can be inactive in $B$, by voter one's order. Between consecutive active $x<y$, a winner $d$ with $x<d<y$ can be included exactly when $x$ beats $d$ at voter $h(x,y)$ and $y$ beats $d$ at voter $h(x,y)+1$. These comparisons are necessary and suffice by the prefix and suffix properties. For a winner after the last active name, test that last name against it at voter $n$. All qualifying winners can be included together.

Use states consisting of the last active name, the preceding switch time (initially zero) and an active-outsider bit. Appending the next active name credits the intervening inactive winners and the voters newly assigned to the previous name. Close the last block at $n$ and account for the final tail. Precomputing switch times and gap counts gives $O(nm^2+m^3)$ operations including the path search. To recover a voter order if needed, try every first ballot. Relative to that ballot, the sets of reversed candidate pairs must form an inclusion chain. When they do, sorting them by size yields a witnessing order since each pair reverses at most once. With a counting sort by the number of reversed pairs, this recognition step takes $O(n^2m^2)$ time.

These last two algorithms serve as alternatives to the recursive test and allow separate checks on the same profiles.
