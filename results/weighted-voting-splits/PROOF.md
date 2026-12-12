# Splitting votes preserves at least half the aggregate Shapley–Shubik power

[Question and verification](README.md) · [Theorem in Lean](../../lean/PivotUniform.lean)

## Statement

Take a list $A$ of positive integer weights, called marked voters, and $m$ other voters of weight one, called units. All labels are distinct, even when the weights are equal. Put $B=\sum A$ and $W=m+B$. The integer quota satisfies $1\le T\le W$. The pivot in a uniform random order is the first label whose arrival takes the cumulative weight to at least $T$. Write $\Phi(A,m,T)$ for the probability that the pivot is marked. Equivalently, it is the sum of the Shapley–Shubik indices of the marked voters.

Each voter in $A$ may partition its weight independently of the choices available to the other voters. Write $F$ for the resulting list of all fragments. Each fragment retains a marked label, including fragments of weight one. The outside units and the quota stay fixed. We prove [Conjecture 6.1 of Gafni, Lavi and Tennenholtz](https://arxiv.org/pdf/2108.09216#page=15),

$$
\Phi(A,m,T)\le 2\Phi(F,m,T).
$$

The claim is pointwise in the choice of partitions. It imposes no probability distribution on those choices. A zero-weight fragment, if permitted, may be deleted because it cannot pivot and the remaining relative order is uniform.

We first give the reduction that handles all quotas. Its input is the following stronger answer to the [question in §7](https://arxiv.org/pdf/2108.09216#page=18), proved in the [second part](BOUNDARY.md).

**Boundary estimate.** For every positive integer marked list $C$ of total $X$, when $m<T\le X$,

$$
\Phi(C,m,T)\ge\frac{m+X+1}{2(m+X)}.
$$

In particular this estimate covers $T=X$. That endpoint is needed below.

## 1. Stop at a specified unit

For $q\ge1$ write $H(C,q)=\Phi(C,q-1,q)$ when $C$ is nonempty and set $H(\varnothing,q)=0$. The convention records the fact that $q-1$ units alone fail to reach $q$.

Suppose $1\le q\le m$. Let $C$ be the marked labels before the $q$-th unit in a uniform ordering. Conditional on $C$, the part before that unit is a uniform ordering of $C$ and $q-1$ units. Indeed, we may also condition on the unit labels in this part. Every order of those labels and $C$ then has the same number of completions. When $C$ is nonempty its positive weight makes the quota reachable in this part. When $C$ is empty the next unit pivots. Thus

$$
\Phi(A,m,q)=\mathbb E H(C,q).
$$

Each marked voter enters $C$ with probability $q/(m+1)$, by its rank relative to the units alone.

## 2. Truncate the active weight

For every list $C$ of weight $X$,

$$
\frac12\min(1,X/q)\le H(C,q)\le \min(1,X/q).
$$

Induct on $q$. The empty case is immediate. For $X\ge q$ use the boundary estimate with $m=q-1$ and the upper bound one. This settles $q=1$.

Suppose $0<X<q$. Reversing a permutation and replacing a quota $T$ by $W+1-T$ preserves the pivotal label. Indeed, if the weights immediately before and after it were $r<T\le s$, the reversed weights are $W-s<W+1-T\le W-r$. Here $W=q-1+X$, so reversal sends $q$ to $X$.

Apply the stopping identity at the $X$-th unit of this reversed game. If $Y$ is the total of the resulting marked subset $D$, then $Y\le X$ and $\mathbb E Y=X^2/q$. The induction hypothesis gives

$$
Y/(2X)\le H(D,X)\le Y/X.
$$

Taking expectations proves both inequalities.

## 3. Compare the two games

For $T\le m$, start with a uniform order of the split labels and the units. Independently for each original voter of weight $a_i$, select one of its fragments as representative, giving a fragment of weight $b_{ij}$ probability $b_{ij}/a_i$. Delete its siblings and restore the representative's weight to $a_i$. Each fixed choice of representatives leaves a uniform relative order, so this produces the original game with the correct law.

Let $X_A,X_F$ be the marked weights before the $T$-th unit in the restored and split games. All units survive. Conditional on the split order $\pi$, a representative is before that unit precisely when its fragment was. Therefore

$$
\mathbb E[X_A\mid\pi]
 =\sum_i a_i\sum_{j\text{ before the }T\text{-th unit}}\frac{b_{ij}}{a_i}
 =X_F.
$$

For $f(x)=\min(1,x/T)$ we have $\mathbb E[f(X_A)\mid\pi]\le f(X_F)$, since the conditional expectation is at most both one and $X_F/T$. Combining the estimates gives

$$
\Phi(A,m,T)\le\mathbb E f(X_A)\le\mathbb E f(X_F)\le 2\Phi(F,m,T).
$$

For $m<T\le B$ apply the boundary estimate directly to $F$, using $\Phi(A,m,T)\le1$. For $T>m$ and $T>B$, reverse both games. The new common quota $m+B+1-T$ lies in $[1,m]$. These cases also cover $m=0$ and an empty original list whenever the quota is legal.

## 4. Sharpness

Use the authors' [Example 3.1](https://arxiv.org/pdf/2108.09216#page=7) and the full split from [Remark 6.1](https://arxiv.org/pdf/2108.09216#page=15). A single marked voter of weight $k\ge2$, with $k-1$ other units and quota $k$, always pivots. After a split into $k$ marked units the pivot is the label at rank $k$ among $2k-1$ labels. The marked probability is $k/(2k-1)$. The ratio of the original power to the new power is $2-1/k$, tending to two.

## 5. Finite sums in the formal proof

[The order count](../../lean/PivotOrders.lean) splits an actual permutation at a designated label. A prescribed set of $s$ predecessors has $s!(n-1-s)!$ completions among $n!$ orders. [Grouping the units](../../lean/PivotCoalitions.lean) gives exactly the pivotal sums used in the proof.

For the low-quota argument [the formal proof](../../lean/PivotSandwich.lean) averages $\min(q,X)$ over the marked subsets before the $q$-th unit. It proves the two inequalities by conditioning on the last label until only $q-1$ units remain. Each deletion shortens the order. At the boundary the reversal in part 2 lowers the quota. This is the same stopping calculation with the conditioning performed from the other end.

[Splitting a parent](../../lean/PivotPartition.lean) can also be checked two parts at a time. For a fixed subset of other active labels of weight $x$, write $g(x)=\min(q,x)$. The difference between the new and old expected truncated weights is a sum with nonnegative coefficients multiplying

$$
g(x+a)+g(x+b)-g(x)-g(x+a+b)\ge0.
$$

Indeed the two singleton choices among the split labels have equal probabilities. Deleting one of the two labels recovers the parent probabilities for the active and inactive cases. Iterating the inequality gives the same comparison as the representative argument.
