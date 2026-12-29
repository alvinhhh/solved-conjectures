# Maximum degrees on both sides of online matching

[The one-sided question](README.md) · [Model](PROOF.md) · [Lean proof](../../lean/DegreeCaps.lean) · [Exact checks](caps_check.py)

A different guarantee is possible when an offline vertex has only a few chances to be matched. Suppose every offline vertex belongs to at most $k$ neighborhoods and every arriving vertex has at most $d$ neighbors. Here **both bounds are maxima**. An algorithm sees only the ordinary sequence of neighborhoods. It may know the bounds and the horizon, but it receives no list of individual degrees and no indication that a particular appearance is the last.

Let $F(k,d)$ be the optimal fractional competitive ratio and $I(k,d)$ the optimal randomized integral ratio for unweighted matching, against inputs fixed independently of the policy's random choices. Use the [prefix model](PROOF.md) with the two additional degree bounds. Write $r=\min(k,d)$.

**Theorem.** For positive integer caps,
$$
 F(k,d)=1-(1-1/r)^r,\qquad
 I(k,d)<F(k,d)\ \Longleftrightarrow\ k\ge3\text{ and }d\ge2.
$$
At $k=2$ a single random choice among three deterministic policies, with probabilities $1/2,1/4,1/4$, attains $3/4$ for every $d\ge2$. When $d\ge3$ this support size is optimal. Neither the fractional algorithm for the offline cap nor this lottery needs any bound on the arriving degrees.

The theorem extends the comparison in [Bhangale, Chakraborty and Harsha, §6](https://arxiv.org/pdf/2511.16025#page=16) to independent maximum degree restrictions. Their $d=2$ result concerns unrestricted offline appearances. A maximum offline degree of two changes the answer even when $d=2$. Every upper-bound example below has a perfect matching and equally many vertices on the two sides. For $d=2$ see [the exact ratios](DUEL.md). The remaining strict cases are open here.

The direction of the offline inequality matters. [Naor and Wajc](https://arxiv.org/abs/1409.8670) and [Cohen and Peng, Definition 1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2023.35) study an offline **minimum** with an online maximum. Here an offline vertex may disappear after its first visit.

The fractional value for $d\le k$ follows from the arriving-degree algorithm and the existing upper construction cited below. The additional guarantee is for $k<d$. On the integral side, the two-visit policy is designed for the competitive ratio. Equality of the two optima does not imply lossless rounding of each fractional policy, as illustrated by the two pairs and cross-pair in [Buchbinder, Naor and Wajc, Appendix A](https://arxiv.org/html/2106.04863v2#A1). Both degrees in that example are at most two.

## A fractional policy for an offline cap

Assume $k\ge2$ and set $a=1-1/k$ and $q=a^k$. Start an auxiliary price $p_i=q$ on each offline vertex. On arrival of $U$, take the largest $v\in[0,1]$ with
$$
 \sum_{i\in U}(v-p_i)_+\le v.
$$
This threshold is positive. Indeed it is the minimum of $1$ and the finitely many numbers
$$
 \frac{\sum_{i\in B}p_i}{|B|-1}
 \qquad (B\subseteq U,\ |B|\ge2).
$$
The inequalities over all subsets are equivalent to the inequality for positive parts by taking $B$ to be the set with $p_i<v$. If $v<1$ equality holds by the minimizing subset. Sorting the prices suffices, since at each size only the cheapest subset is needed.

For $i\in U$ raise $p_i$ to $p'_i=\max(p_i,v)$ and give it the fraction $z_i=(p'_i-p_i)/v$ of this arrival. All other prices and loads stay unchanged. The budget inequality gives $\sum_{i\in U}z_i\le1$, with equality when $v<1$.

For each incident edge, $1-z_i=p_i/p'_i$, including when its allocation is zero. Over any prefix at a vertex the product of these factors is therefore $q/p_i^{\rm current}\ge q$. There are at most $k$ factors. Pad with ones and apply the arithmetic-geometric mean inequality,
$$
  1-\frac{\sum z_i}{k}\ \ge\ q^{1/k}=1-\frac1k .
$$
Here the sum runs over the successive allocations to that vertex, proving capacity feasibility.

Credit offline vertex $i$ with $p_i-q$, and this arrival with $1-v$. The increase in total credits is exactly the assigned mass, since the price increases sum to $v\sum_{i\in U}z_i$ and either $v=1$ or the assigned mass is one. For every edge the two credits at its endpoints sum to at least $1-q$, since the final price of its offline endpoint is at least $v$. Summing on an offline matching proves a ratio of $1-q$.

When $d<k$ use the known arriving-degree guarantee of [Buchbinder, Jain and Naor, Theorem 5.1](https://theory.stanford.edu/~tim/f07/bjn.pdf#page=9), also [proved here](PROOF.md). This establishes the fractional lower bound with $r$.

## A lottery for at most two appearances

Call a neighbor old if it has appeared earlier, even if it was not matched. Each policy takes a free old neighbor whenever there is one, breaking ties in fixed label order. Otherwise list the fresh neighbors in that order. If there are none, skip. Put $f$ equal to their number and use this table, drawing a column **once for the whole sequence**.

| $f$ | first policy, probability $1/2$ | second policy, probability $1/4$ | third policy, probability $1/4$ |
| --- | --- | --- | --- |
| 1 | first | first | first |
| 2 | first | second | second |
| at least 3 | first | second | third |

Fix an input. Write $x_i$ for the probability of matching $i$ on its first appearance. Give it the permanent credit $a_i=(x_i-1/4)_+$ at that time. At an arrival let $P$ be the probability of a match, $D$ the sum of credits given to its fresh vertices, and assign the arrival credit $\beta=P-D$. Since $D$ is at most the probability of a match to a fresh vertex, $\beta$ is nonnegative and at least the probability of a match to an old vertex.

For an old neighbor $i$ this must be its second appearance, so the chance it is free is $1-x_i$. On that event some old neighbor is taken. Thus $\beta+a_i\ge1-x_i+(x_i-1/4)_+\ge3/4$. This argument uses no independence between decisions.

For a fresh neighbor $i$ one has $P=1$. The credits on all **other** fresh vertices sum to at most $1/4$. For $f=1$ there are none. For $f=2$ each $x_j$ is at most $1/2$. For $f\ge3$ only the first vertex can get positive credit and it is at most $1/4$. Hence $\beta+a_i\ge3/4$ here too. Total credit equals expected matching size, proving the claim by summing on any offline matching.

When $d=2$ the second and third policies coincide. One fair bit suffices. To see what is necessary on the first pair, follow it by either singleton. If label $i$ is omitted from the singleton, the expected total is at most one plus its first-match probability. Thus each of the two labels needs probability at least $1/2$, forcing a uniform choice. When $d\ge3$, start with a triple and then give two distinct singletons from that triple. Against a lottery over two deterministic policies the adversary can name two vertices covering both possible first choices. There are at most two matches instead of three. More precisely each member of the triple must be chosen first with probability at least $1/4$, since omitting it from the two singletons bounds expected size by two plus that probability. This also handles first-round skips. These lower bounds allow the horizon to be known.

## Upper bounds with controlled appearances

For $r\ge2$ use the [retirement construction](PROOF.md), with row size $r$ and $N=4r^r$ labels. The layered fractional obstruction is due to [Azar, Cohen and Roytman, Theorem 2](https://arxiv.org/pdf/1604.01697#page=10). Each layer partitions the active labels, presents one arrival per row, then retires a label of least updated marginal in each row. Every survivor receives one singleton at the end. With $0\le t\le r$ layers the maximum offline degree is at most $t+1$. The expected-size bound starting from zero load is
$$
  N\left(1-(1-1/r)^t\frac tr\right).
$$
Here $t=r-1$ yields exactly $NF(k,d)$, since $(r-1)/r=1-1/r$. It uses at most $r$ visits. Thus the earlier construction also proves the fractional upper bound when the offline cap is the smaller one.

When $r\ge3$ these $r-1$ layers include a second one. The [second-layer collision argument](PROOF.md) therefore makes the bound strictly smaller for integral policies. When $r=2$ and $k\ge3$ take $t=2$ instead. This has the same fractional bound and still respects both caps. In either case the deduction in expected size is at least
$$
 \frac1{r(N+1)2^N}.
$$
Indeed a first-layer shortfall of at least one already suffices. Otherwise enough matched survivors remain in expectation to start layer two with a row that is entirely matched with probability at least $1/((N+1)2^N)$. The coefficient of the lost match is at least $1/r$ when even one layer remains, counting the layer of that row. The deduction after division by $N$ is independent of the policy, so the supremum remains strictly below the fractional ratio. All choices use probabilities under the fixed policy. They can be simulated before the actual run, without observing its random seed.

If $d=1$ each arrival has at most one possible match. If $k=1$ all neighborhoods are disjoint. In either case matching greedily is optimal, and a single edge gives the upper bound one.

## Verification

The [Lean module](../../lean/DegreeCaps.lean) uses the original prefix and joint-law definitions. In the namespace `DegreeGap.Caps`, `maximum_degrees` proves both directions of the comparison and the formula for the fractional optimum for every positive pair of caps. `pair_integral_obstruction` supplies the uniform strict witness on perfect inputs and bounds the appearance count. `lottery_guarantee` proves the three-column rule for every horizon, `pair_coin` reduces it to two plans when $d=2$, and `fair_pair` and `three_required` give the support obstructions. The latter excludes even a mixture representing just the first-move marginals on the triple. The algorithms require no last-appearance signal.

Run `python3 caps_check.py --details` with Python 3.10 or later for finite threshold checks, comparisons with offline optima and small examples of failed variants.
