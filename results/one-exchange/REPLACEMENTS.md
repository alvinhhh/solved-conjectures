# Why one exchange cannot suffice for replacements

[Question and verification](README.md) · [Lean](../../lean/ReplacementBound.lean) · [Finite checks](replacement.py)

## 1. The statement

Take a fixed finite metric $X$, allow **every point** as a center, and maintain $k$ distinct centers $C$. There are always $2k$ distinct agents. Each update removes one agent and adds another, after which the algorithm may replace at most one center. With the [eligibility convention of Micha, Panda and Varsamis](https://arxiv.org/pdf/2612.10239v1#page=5), the quota is two. A violation at factor $A$ therefore occurs as soon as there are distinct agents $u,v$ and one site $y$ such that

$$
d(u,C)>A\,d(u,y),\qquad d(v,C)>A\,d(v,y).
$$

**Theorem.** For every finite $A\ge1$ there is such a metric and an adaptive sequence of at most $2k$ replacements on which any online policy with recourse at most one fails $A$-PF. This includes policies that act proactively and choose any initial committee. For every sufficiently large $k$ the required factor is $\Omega(\log^* k)$.

There are two parts. Remote pairs force the algorithm to spend its only exchange away from a chosen target region. Nested graphs then let the adversary repeatedly shrink the target population so that the remaining agents get farther from all available centers.

## 2. Spending the exchange

Fix an integer $R>A$ and $L=R+2$. The target will have an even number $N$ of vertices, pairwise distances at most $L$, and one agent at every vertex. Its sites remain feasible after their agents leave.

Add $H=2N$ remote regions, each with two base sites at distance one. Set all distances between base sites in different regions to $L$, also using $L$ between a remote base and any target vertex. Attach to each remote base $s$ a private leaf at distance $\epsilon$ with $0<A\epsilon<1$. Distances involving leaves go through their bases. These distances define a metric. Put one agent at every remote base and none initially on leaves. There are

$$
n=N+2H,\qquad k=H+N/2.
$$

A side of a remote region consists of a base and its leaf. Call the side occupied if it has at least one center, and activated if the leaf has received an agent.

* Every remote region must have a center, since its original pair could otherwise use either base as a strict factor-$A$ improvement for both.
* Each activated side must be occupied. Otherwise the base agent and leaf agent could use their common base, at costs zero and $\epsilon$.

We may delete any chosen target agent and insert a voter on an unoccupied side's leaf. An unoccupied side is unactivated as long as fairness has held. To succeed, the policy has to open one of that side's two sites, using its entire exchange. In particular the set of target centers can only shrink.

Use the following order of activation. When a singly activated region has its other side unoccupied, activate that side first. If there is no such region, use an untouched region having an unoccupied side. There is always a choice before $N$ activations. Fewer than $N$ regions have been touched, and at most $N/2$ regions can have more than one center, because every region needs one. Since $H=2N$ there is even an untouched region with just one center.

At most one singly activated region has an unoccupied other side. This holds initially. An existing vacancy of this kind is filled first, and the one center removal can create at most one new vacancy. If the adversary starts a fresh region, its other side was occupied and can become vacant only via that same removal.

After $t$ activations let $c$ count doubly activated regions. Let $a$ count singly activated regions with the other side occupied and $b$ those with it vacant. Then

$$
t=2c+a+b,\qquad b\le1.
$$

The remote regions require at least $H+c+a$ centers. For even $t$, parity gives $a\ge b$, so the target retains at most

$$
N/2-c-a\ \le\ (N-t)/2
$$

centers. This counts even centers at vertices whose agents have left. We can thus restrict the target agents to **any** chosen nonempty even subset. Every successful response through that block of replacements leaves at most half as many target centers as target agents, without opening a new target center.

## 3. Sparse hypergraphs

We need a $q$-uniform hypergraph, $q\ge2$, in which every half of the vertices contains an edge and there is no Berge cycle of length $2$ through $g$, for any integer $g\ge2$. Such a cycle of length $j$ uses distinct vertices $v_1,\ldots,v_j$ and distinct edges $E_1,\ldots,E_j$, with $v_i,v_{i+1}\in E_i$ cyclically. Excluding length two makes any two edges intersect in at most one vertex.

Take the even integer $m=(8q)^{2gq}>q$ and choose each $q$-set independently with probability $p=m^{1-q+1/(2g)}$. In any fixed half of the vertices the edge count $Z$ has mean

$$
\mu=\binom{m/2}{q}p\ \ge\ (m/(2q))^q p=4^q m\ge16m.
$$

The binomial coefficient bound follows by comparing each factor $(m/2-i)/(q-i)$ with $m/(2q)$. Independence gives $\mathbb E[2^{-Z}]\le e^{-\mu/2}$. Thus the probability some half has at most $m$ edges is at most $2^m\,2^m e^{-8m}<1/2$.

For each $2\le j\le g$, count ordered choices of the cycle vertices and then distinct edges through the consecutive pairs. The expected number of cycles is at most

$$
m^j (m^{q-2})^j p^j=m^{j/(2g)}.
$$

The expected total is at most $g\sqrt m$, so the probability of at least $m$ short cycles is at most $g/\sqrt m<1/2$. Some realization has more than $m$ edges in every half and fewer than $m$ short cycles. Remove one edge per such cycle. This preserves an edge in every half, and deleting edges cannot create cycles.

## 4. The target metric

Use $g=2R+4$. Let $G_0$ be one edge. Given $G_{j-1}$, take the hypergraph above with $q=|V(G_{j-1})|$. Use its vertices as $V(G_j)$. Place a copy of $G_{j-1}$ on each hyperedge and use the union of their ordinary edges. Call these copies children. Each is induced since distinct hyperedges share at most one vertex. Every subset of at least half the vertices contains a whole child.

Use $G_R$ as the target. Give ordinary edges length one and truncate graph distances at $L$, assigning $L$ also to disconnected pairs. Truncation preserves the triangle inequality. A distance at most $R$ still comes from a graph path of that length.

**Short paths stay inside copies.** In $G_j$ consider a child on a hyperedge $E$. Suppose a simple path of length at most $2R$ joins distinct vertices of $E$ with at least one internal vertex and all internal vertices outside $E$. Each path edge lies in a hyperedge other than $E$. Replacing each edge by the two incidences through that hyperedge produces a walk of length at most $4R$ in the incidence graph with node $E$ deleted. Erase loops to obtain a simple path. Adding the two incidences through $E$ closes a simple cycle of length at most $4R+2$, hence a forbidden Berge cycle of length at most $2R+1$.

Any departure and return along a simple path would contain just such an excursion. Applying this observation first to the parent and then inside it proves that every simple path of length at most $2R$ with both ends in any nested copy stays inside that copy.

**Unique minimum.** For a vertex $x$ outside a nested copy $Q$, two paths of length at most $R$ from $x$ cannot first enter $Q$ at different vertices. Otherwise the two prefixes would give a walk of length at most $2R$ between those vertices with all internal vertices outside $Q$. Erasing loops leaves an excursion, since the walk uses no edge with both endpoints in $Q$. In particular if $d(x,Q)\le R$ there is a unique nearest vertex of $Q$. This also holds for $x\in Q$.

## 5. The descent

At level $i$ the remaining target agents are precisely a nested copy $Q$ of $G_{R-i}$. At most $|Q|/2$ target centers remain, each at distance at least $i$ from $Q$. Initially take $i=0$ and the entire target.

If $i<R$, mark in $Q$ every vertex at distance at most $i$ from some target center. Any such distance equals $i$, the minimum possible. By uniqueness each center marks at most one vertex. The unmarked half therefore contains an entire child $Q'$. Every currently selected target site is at integer distance at least $i+1$ from $Q'$.

Use Section 2 to delete the agents outside $Q'$ from the remaining target, one at a time. Either fairness has already failed, or the target center set only shrinks and is reduced to at most $|Q'|/2$ sites. The cumulative number of deletions is even because both sizes are even. This proves the invariant for the next level.

At level $R$ there are two adjacent vertices $u,v$ left. All target centers are at least $R$ away, and all remote centers are farther. Taking $y=u$ gives comparison distances zero and one, so both voters strictly improve by a factor greater than $A$. Only $N-2$ replacements were used.

If fairness is first tested only after an update, precede the construction by moving one target agent to an unused leaf and immediately reversing this move. The restored instance now has a tested output. No choice of centers at this point was assumed. Including these two moves gives at most $N\le n$ replacements.

## 6. Dependence on the budget

Use binary iterated logarithms. For each $R\ge2$ set $A=R-1$, $g=2R+4$, $q_0=2$ and $q_{j+1}=(8q_j)^{2gq_j}$. The required budget is $k_R=5q_R/2$. With $x=\max(16,g,q_j)$,

$$
\log_2 q_{j+1}\le 2x^2(3+\log_2 x)\le 2x^3\le 2^x.
$$

The last inequality holds at 16 and persists since $(1+1/x)^3<2$. Each step increases the iterated logarithm of the running maximum by at most two. Thus $\log^* k_R=O(R)$. For every $k\ge k_2$ take the largest $R$ with $k_R\le k$. Then $\log^* k\le\log^* k_{R+1}=O(R)$. Add $k-k_R$ remote pairs at unit distance without leaves. They each permanently require one site, do not increase the available budget in Section 2, and preserve quota two. Failure at $R-1$ proves the lower bound.

## 7. Fixed sequences for randomized policies

Fix a policy and $0<\delta<1$. A single trial chooses uniformly an ordered tuple of $N-2$ distinct target agents to remove and an ordered tuple of $N-2$ distinct remote leaves to receive them. It executes those moves and then reverses them, restoring the original population. Let $B$ be the finite number of possible forward tuples. Include the initial two-move convention from Section 5 once if needed.

Freeze the policy's entire random tape. From any state at a trial boundary, either failure has occurred or at least one forward tuple forces failure. Indeed the adaptive attack against those fixed choices gives such a tuple, extending any early failure prefix arbitrarily to full length. Thus the conditional probability of a trial witnessing a failure is at least $1/B$. After $T$ independent trials the probability of no failure is at most $(1-1/B)^T$. The bound is uniform in the tape. Averaging gives one fixed concatenated sequence on which the policy violates the guarantee at some point with probability at least $1-\delta$ for sufficiently large $T$. This is a trajectory statement. It gives no lower bound on expected distortion at a specified time.
