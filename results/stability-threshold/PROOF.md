# Repeated rounds give the sharp stability region

[Question](README.md) · [Formal proof](../../lean/StableThreshold.lean)

## 1. The criterion

Use strict rankings of $m$ candidates by $n$ voters. Fix $1\le k\le m$ and $0<p,r\le1$. Write

$$
a=\lceil np\rceil,\qquad b=\lceil kr\rceil,\qquad h=\lfloor n/a\rfloor.
$$

**Theorem.** Fix the numbers of voters, candidates and seats. On each of the single-peaked domain, the single-crossing domain and their intersection, every profile admits a $(p,r)$-stable committee if and only if

$$
k=m\quad\text{or}\quad bh\le k.
$$

The same construction is sufficient even if each profile is only known to belong to the union of the two domains, given an appropriate order. The same counterexample works in their intersection.

[Definition 10 of Scriven and Kohli](https://arxiv.org/pdf/2611.02325v2#page=11) tests each outside candidate $c$, voter group $S$ of size at least $a$ and committee subset $D$ of size strictly greater than $k(1-r)$. Some voter in $S$ must rank some member of $D$ above $c$. For integral sizes this strict threshold is exactly $|D|+b>k$. Thus it suffices, and is necessary, to have at least $b$ **distinct** winners each ranked above $c$ by some voter in $S$. Indeed, if there are fewer, all the remaining winners form a violating $D$. Conversely, every tested $D$ meets every set of $b$ winners. The defending voters may differ or coincide.

## 2. Sufficiency

If $k=m$, there is no outside candidate. Otherwise assume $bh\le k$.

In a single round, on any nonempty set of remaining candidates, we can select at most $h$ names so that every group of at least $a$ voters has at least one defender against every remaining unselected name. This is the uniform-committee idea of Aziz, Elkind, Faliszewski, Lackner and Skowron, [Proposition 5](https://arxiv.org/pdf/1701.08023#page=11) and [Proposition 7](https://arxiv.org/pdf/1701.08023#page=12), here with the supplied quota $a$.

**Single-peaked.** Order the voters by their favorite remaining candidate along the axis, breaking equalities arbitrarily. Mark voters in positions $a,2a,\ldots,ha$. Choose their favorites, with duplicates counted once. A group $S$ of at least $a$ voters spans a marked position between its first and last members. For an unselected challenger $c$, take the union over $i\in S$ of remaining names ranked at least as high as $c$. These top sets are intervals in the restricted axis and share $c$, so the union is an interval. It contains the extreme favorites of $S$, hence the marked favorite between them. This name differs from $c$, giving a strict defense.

**Single-crossing.** In the voter order, the voters preferring one given name to another form a prefix or a suffix. Again choose the favorites of the marked voters, now using this voter order. If the group had no defender against $c$, everyone in it would prefer $c$ to the favorite of a marked voter it spans. This comparison would also hold at that marked voter, an impossibility.

Single-peakedness survives deletion by restricting the axis. Single-crossing survives because each surviving pair has unchanged comparisons. Perform $b$ rounds, removing every chosen name after each round and stopping if none remain. If $c$ is still outside at the end, it was available and unchosen in every round. Each round contributes a distinct defender for each fixed $(S,c)$. There are at most $bh$ winners. Fill any unoccupied seats arbitrarily, which preserves all defenses for challengers still outside.

With an order supplied, the algorithm takes polynomial time. For instance, each round can scan the ballots and sort the remaining favorites in $O(nm+n\log n)$ time.

## 3. One obstruction for both orders

Assume $k<m$ and $bh>k$. Number voters and candidates starting at zero. Voter $i$ uses the cut

$$
L_i=b\lfloor i/a\rfloor.
$$

First list all candidates with number at least $L_i$ in increasing order, then all smaller candidates in decreasing order. A cut beyond the last candidate gives the decreasing order.

Every top set is an interval. For $x<y$ a voter ranks $x$ above $y$ exactly when $L_i\le x$. The cuts never decrease with $i$, proving single-crossing in voter order too.

Some $c\in\{0,\ldots,k\}$ is missing from the committee. Put $j=\lfloor c/b\rfloor$. Then $j<h$, so all $a$ voters numbered $ja,\ldots,(j+1)a-1$ exist. They have identical rankings and put exactly the $c-jb<b$ names numbered $jb,\ldots,c-1$ above $c$. There cannot be $b$ distinct defenders. This rules out every size-$k$ committee.

This is a version of the disjoint top-block obstruction behind [Scriven and Kohli, Theorem 1](https://arxiv.org/pdf/2611.02325v2#page=8) and their [Corollary 6](https://arxiv.org/pdf/2611.02325v2#page=13). It works already at $m=k+1$ and respects both order restrictions.

## 4. All electorate sizes

In the [universal sense of Definition 1](https://arxiv.org/pdf/2611.02325v2#page=5), allow $n$ and $m\ge k$ to vary. For all $n$,

$$
\left\lfloor\frac n{\lceil np\rceil}\right\rfloor\le \lfloor1/p\rfloor.
$$

Equality is attained by taking $n=2\lfloor1/p\rfloor$, since then $\lceil np\rceil\le2$. Taking $m=k+1$ for the obstruction gives exactly $\lceil kr\rceil\lfloor1/p\rfloor\le k$. Thus the necessary condition of Corollary 6 becomes sufficient on these domains.

## 5. Formal scope

[StableThreshold.lean](../../lean/StableThreshold.lean) represents a strict ballot by an injective natural-valued rank function with smaller values preferred. Candidates and voters are numbered in the witnessing orders, which is without loss of generality by relabeling. `Stable` uses the two subset quantifiers directly. `Crossing` expresses that if a comparison holds at two voters it holds in between. Applying this to both orientations is equivalent to at most one switch.

`pivots` handles tied keys by selecting a key with at least $a$ remaining voters at or below it, as small as possible, then discarding all voters at or below that key. Repeated marks at the same favorite are unnecessary. `one_round` and `repeat_rounds` establish the defenses, `fill` proves the original subset test, and `obstruction` uses the displayed ballots. The three threshold theorems cover all finite sizes for the integer inputs $a,b$. The real-parameter translations in Sections 1 and 4, the runtime observation and the small-instance program are outside the Lean statements.
