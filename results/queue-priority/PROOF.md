# A four-inequality test for clearing queues in priority order

[When can one queue always go first?](https://doi.org/10.5281/zenodo.25107988) (11 December 2026, v0.1.0-candidate, unrefereed) asks in [§13, second question](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L961-L964) for a simple strengthening of its two necessary pair tests sufficient for at least three classes beyond Theorems 6–12. We give a sufficient test taking a constant number of arithmetic operations per ordered pair. It covers examples outside those theorems. The full test is sufficient and can fail for an optimal order.

## Statement

Use the source's [finite clearing model](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L157-L190). There are no arrivals. An available server must immediately take a waiting job if one exists. Job $i$ earns $w_i>0$ at service start, abandons only while waiting at exponential rate $\gamma_i>0$, and receives nonpreemptive service at exponential rate $\mu_i>0$. All clocks are independent. Policies use observed history and independent randomness, with no advance knowledge of the clocks.

**Theorem.** Fix a priority order of any finite number of classes. For each earlier–later pair write $(m,a,w),(n,b,v)$ for the respective service rates, abandonment rates and rewards. Set
$$
\Delta=wa(m+b)-vb(n+a),\qquad
P(s)=mb(s+n+a)-na(s+m+b),\qquad
\alpha=mb-na,\quad \beta=P(-\min(m,n)).
$$
If every such pair satisfies
$$
\boxed{\quad\Delta\ge0,\qquad mw\ge nv,\qquad
\Delta+w\alpha\ge0,\qquad n\Delta+w\beta\ge0,\quad}
$$
always serving the first nonempty class maximizes expected total reward from every finite initial backlog.

The first two comparisons are necessary by [Lemma 4](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L262-L272) restricted to this pair. The polynomial $P$ comes from the [§4 interchange](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L285-L313). The two added tests bound that interchange using the joint constraints on two losses.

## Finite first-event equations

Label copies by class and a serial number, ordered lexicographically. Identical copies have all four margins zero. On finite sets $S$ write $S+i$ for insertion of an absent label, and put
$$
Gf(S)=\sum_{k\in S}\gamma_k\big(f(S)-f(S\setminus\{k\})\big).
$$
Write $V(S)$ for the **optimal** free value, and $Q_i(S)$ for the value with job $i$ committed, its reward included once and $S$ waiting. The equations are
$$
V(\varnothing)=0,\qquad V(S)=\max_{j\in S}Q_j(S\setminus\{j\})\quad(S\ne\varnothing),
\qquad(\mu_i+G)Q_i=\mu_i(w_i+V).
$$
The last equation conditions on completion or a waiting abandonment. Reward can be accounted for at completion because commitment guarantees completion. Memorylessness gives fresh independent remaining clocks at each event. By induction every history-dependent randomized action is bounded by the displayed maximum, and a maximizing action with optimal continuation attains it. For committed states with $k$ waiters both the free maximum and the waiting-abandonment terms use commitments with $k-1$ waiters. With $Q_i(\varnothing)=w_i$ this constructs the legal values uniquely. They are invariant under relabelling copies. Grouping equal summands in $G$ recovers the count process with rates equal to counts times abandonment rates.

On all subsets of a fixed finite set, $(r+G)f\ge0$ implies $f\ge0$ for $r>0$, by induction on size and the positive diagonal $r+\sum_{k\in S}\gamma_k$. Adding an available job can only increase $V$, since it can be served after the old jobs clear if it survives. Equivalently set $X_{ij}(S)=Q_i(S+j)-Q_i(S)$. Subtracting the equations gives
$$
(m+b+G)X_{ij}=m(V(S+j)-V(S)).
$$
Starting with the empty set, compare the old maximizing action on both sets. Its remainder is smaller, so this equation and positivity prove monotonicity by induction. In particular $GV\ge0$. Put $u=w+V-Q_i$ and $y=v+V-Q_j$. Then
$$
(m+G)u=(n+G)y=GV,\qquad u,y\ge0 .
$$

## Comparing two actions

Induct on the number of available jobs. Compare the first label $i$ and any other label $j$, leaving $S$. Work on all $T\subseteq S$. Induction gives $V(T+i)=Q_i(T)$ since $j$ is absent. Therefore $u\le w$. For $z=n(y-u)$,
$$
(n+G)z=n(m-n)u .
$$
Comparison with constants places $z$ between $0$ and $(m-n)w$, in either order.

Write $D(T)=Q_i(T+j)-Q_j(T+i)$ and
$$
L=(m+b-n)w-bv+(n-b)(u-y)-(m+b-n-a)X_{ji}.
$$
Expand $D=Q_i-Q_j+X_{ij}-X_{ji}$. The equations for $X_{ij}$ and $X_{ji}$ use respectively $V(T+j)\ge Q_j(T)$ and $V(T+i)=Q_i(T)$. Substituting and collecting terms gives
$$
(m+b+G)D\ge L,\qquad
(n+a+G)L=\Delta+b(m-a)u-a(n-b)y=:F .
$$
For the second identity use $(n+a+G)X_{ji}=n(w-u)$ and the two loss equations.

It remains to check an affine function,
$$
nF=n\Delta+n\alpha u+a(b-n)z.
$$
If $m\ge n$ use the rectangle $0\le u\le w$, $0\le z\le(m-n)w$. If $m<n$ use $0\le -z\le(n-m)w$, $-z/n\le u\le w$, where the sloping edge follows from $y\ge0$. In either case the vertex values, allowing repetitions, are
$$
n\Delta,\quad n(\Delta+w\alpha),\quad n\Delta+w\beta,\quad
n\Delta+wP(0)=b(n+a)(mw-nv).
$$
Indeed $\beta=a(m-n)(b-n)$ for $m\ge n$ and $\beta=b(n-m)(m-a)$ otherwise. All four values are nonnegative by hypothesis. Positivity applied twice gives $L\ge0$ and then $D\ge0$. This proves optimality at the current state and completes the induction.

## Range and sharpness

Consider $(2,4,t),(4,5,1),(1,3,1)$ for $2\le t<10/3$. The margins in order are

| Pair | $\Delta$ | $mw-nv$ | $\Delta+w\alpha$ | $n\Delta+w\beta$ |
|---|---:|---:|---:|---:|
| 12 | $28t-40$ | $2t-4$ | $22t-40$ | $92t-160$ |
| 13 | $20t-15$ | $2t-1$ | $22t-15$ | $28t-15$ |
| 23 | $17$ | $3$ | $24$ | $47$ |

At $t=3$ all inequalities are strict. Speeds change direction, abandonment rates differ, and pair 13 violates the minimum comparison ($1<2$) in the source's simultaneous-order test. Thus this family supplies a separate range of applicability.

[The sharpness supplement](SHARPNESS.md) gives a stronger sufficient hypothesis $\Delta/w\ge\alpha_-+\beta_-/\min(m,n)$, where $x_-=\max(0,-x)$. It implies all four inequalities by $P(0)=\min(m,n)\alpha+\beta$ and the vertex formulas. Pair 12 above fails the second test with margin $12t-40<0$. The supplement also proves that under nonincreasing rewards and speeds and favorable two-job comparisons, the first possible failure size is seven, and every prescribed first failure size $N\ge7$ occurs with three equal-reward classes. Those assertions have separate hypotheses.

The last two inequalities in the box need not hold for an optimal priority order. For example, take $(2,3/10,1),(1,1/2,1),(1/2,1/4,1)$. The service rates decrease, each is at least its own abandonment rate and the products of service and abandonment rates strictly decrease. Theorem 6 of the source gives optimality. Yet for the first pair $\Delta=1/10$ and $\beta=-3/20$, so $n\Delta+w\beta=-1/20$. For a failure of the other comparison take $(1,1,5/2),(2,1,1),(3,1,1/2)$. The common abandonment rate and decreasing reward rates put the example under Theorem 8 of the source. For the first pair $\Delta=2$ and $\alpha=-1$, so $\Delta+w\alpha=-1/2$.

## Verification scope

[QueueSolution](../../lean/QueueSolution.lean) constructs the Bellman solution and proves the maximizing first action for every nonempty finite labelled set. [QueueBellman](../../lean/QueueBellman.lean), [QueueTest](../../lean/QueueTest.lean) and [QueueCompare](../../lean/QueueCompare.lean) prove the comparison principle, loss bounds, four inequalities and population induction. The stochastic interpretation for randomized policies, identification of counts with labels, examples and sharpness supplement are written arguments. Run `python3 -IB verify.py` for the exact seven-job comparison and `python3 -IB construct.py 10` for a ten-job construction.
