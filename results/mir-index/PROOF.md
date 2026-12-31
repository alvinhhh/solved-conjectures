# The conditional maximum counts rewards that both policies already earn

[Conjecture 1 of Bahar, Ben-Porat, Leyton-Brown and Tennenholtz](https://arxiv.org/html/2502.12766v2#S6.SS1) proposes an optimal policy for their Goal MDP after dropping stochastic ordering. **The policy can be strictly suboptimal with three independent two-point arms.** A corrected rule for two negative-mean arms appears below.

## Model and proposed rule

In the [Goal MDP, §3.2](https://arxiv.org/html/2502.12766v2#S3.SS2), the state $U$ consists of the arms remaining from the initial set $A$. Each arm has a static independent reward $X_j$ of nonzero mean $\mu_j$. The default return is zero. An action is a probability distribution on $U$ with nonnegative mean. The arm drawn is removed. The draw uses the chosen probabilities independently of the rewards.

Stop when there is no positive-mean arm left. The terminal reward is the maximum over **all** of $A$ if any removed arm has positive realized reward, and zero otherwise. Thus the expected reward at each terminal state uses the product law, regardless of the removal path.

With arms of both signs available, the proposed rule pairs any positive-mean arm $i$ with a negative-mean arm maximizing

$$
f^U(j)=\frac{\mathbb E[\mathbf1_{\{X_j>0\}}\max_{\ell\in U}X_\ell]}{|\mu_j|}.
$$

This is the probability times conditional expectation in the question, divided by the mean cost. The mixture $p_{i,j}$ draws $j$ with probability $\mu_i/(\mu_i+|\mu_j|)$ and $i$ otherwise. With only positive-mean arms remaining all must be removed.

## Three arms

Use the following independent laws.

| Arm | High reward | Probability of high reward | Other reward | Mean |
|---|---:|---:|---:|---:|
| $P$ | 5 | $1/2$ | $-3$ | 1 |
| $B$ | 5 | $1/4$ | $-3$ | $-1$ |
| $C$ | 1 | $1/2$ | $-3$ | $-1$ |

The negative arms have crossing distribution functions. Every mixed pair is a fair coin with mean zero. At the initial state, success of $B$ makes the maximum 5. Conditional on success of $C$, the maximum is 1 if both other arms fail (probability $3/8$) and 5 otherwise. Therefore

$$
f^A(B)=5/4,\qquad f^A(C)=\tfrac12(1\cdot3/8+5\cdot5/8)=7/4.
$$

There is no tie. The proposed policy starts with $C$. Compare starting with $B$, using the prescribed mixtures thereafter. With first negative arm $j$, the removed set is $\{P\}$, $\{P,j\}$ or $A$ with probabilities $1/2,1/4,1/4$, respectively. Indeed, after two negative draws $P$ is removed for certain.

Write $V(S)$ for the expected terminal reward with **removed** set $S$. We have

$$
V(\{P\})=5/2,\quad V(\{P,B\})=25/8,\quad
V(\{P,C\})=3,\quad V(A)=53/16.
$$

To see the middle two values, success of $P$ always contributes $5/2$. On failure of $P$, success of $B$ adds $5(1/2)(1/4)$ in the first case. In the second, success of $C$ adds $(1/2)(1/2)(5/4+3/4)$, since even an unremoved $B$ enters the maximum. For the last value add $1\cdot(1/2)(3/4)(1/2)$ to $25/8$.

Consequently the two values are

$$
W_C=\tfrac12\cdot\tfrac52+\tfrac14\cdot3+\tfrac14\cdot\tfrac{53}{16}
=\frac{181}{64},\qquad
W_B=\tfrac12\cdot\tfrac52+\tfrac14\cdot\tfrac{25}8+\tfrac14\cdot\tfrac{53}{16}
=\frac{183}{64}.
$$

The strict gain $1/32$ disproves the conjecture. It suffices to compare two feasible policies. In fact $W_B$ is optimal. At any nonterminal state, feasibility requires mass at least $1/2$ on $P$, so every action is a convex combination of pure $P$ and the available fair pairs. With just one negative arm left, pairing weakly improves on pure $P$ because it can only enlarge the removed set before stopping. At the root, pure $P$ gives only $5/2$. Linearity and backward induction now give the claim.

## What changes the ranking

For one positive-mean arm, the authors’ earlier [Appendix F, Proposition 13](https://arxiv.org/html/2006.04497#A6) and [Proposition 15 of the 2025 preprint](https://arxiv.org/html/2502.12766v2#A6) use the same displayed score and order the negative arms once. With two negative arms the initial choice determines their entire order, so recomputation makes no difference in this example. The displayed exchange argument there conditions on failure of the positive-mean arm and takes a maximum over the remaining negative-mean arms. The displayed score in the proposition takes a maximum over the whole state. These can rank arms differently, as the calculation above shows. Hence the one-positive claim with the displayed score also fails if read without the ordering assumption. The stochastic-order theorem is unaffected.

Here is a replacement for **exactly two negative-mean arms** $B,C$ and any finite nonempty set $I$ of positive-mean arms. Assume independent integrable rewards of nonzero means as above. Put $a_i=\mu_i>0$ for $i\in I$, $d_j=-\mu_j>0$ for $j=B,C$, and

$$
M=\max(X_B,X_C),\qquad
v_j=\mathbb E[\mathbf1_{\{X_j>0\}}M].
$$

An optimal policy pairs any positive arm with the negative arm of larger $v_j/d_j$, breaking ties arbitrarily, then pairs with the other once the first has been removed. Continue with this priority as positive arms are removed. When only positive arms remain, exhaust them in any order.

**Proof.** Every terminal path has removed all positive-mean arms. On the event that one of their rewards is positive, the payoff is the same for every path. On the complementary event, independent of draws and of $X_B,X_C$, the expected payoff according to the set of negatives removed is $0,v_B,v_C$ or $\mathbb E[\max(0,M)]$ for neither, only $B$, only $C$, or both. This table is nondecreasing under inclusion. The calculation applies to the initial problem, with the table determined by removed arms even in recursive subproblems. If the complementary event has probability zero the policy is automatically optimal.

It suffices to compare pure positive actions and zero-mean pairs. The feasible polytope is a simplex cut by one half-space. A vertex with two or more positive masses must have the mean constraint tight, and a support of size at least three would permit a nonzero two-sided perturbation preserving total mass and mean. Thus the listed actions cover all vertices, and the Bellman objective is linear in the action.

For a fixed priority order of the negatives, assign independent exponential durations of means $a_i,d_B,d_C$ to the arms, independently of the rewards. Run one positive and the first remaining negative simultaneously at unit speed until one finishes. Remove it, retaining all unfinished work, and repeat. The probability that the negative finishes first is $a_i/(a_i+d_j)$ as required. Memorylessness gives the same transition law even if the positive arm changes after a completion. The positive side supplies time $T=\sum_{i\in I}T_i$, where $T_i$ is the duration of arm $i$. The negatives completed are exactly the prefix whose cumulative durations fit before $T$. Hence the law of this prefix is independent of the positive order.

Conditional on $T=t>0$, the chance that both negatives complete is independent of their order. The probability of completing only the first, say $j$ followed by $k$, is

$$
\frac{H(t)}{d_j},\qquad H(t)=\int_0^t e^{-s/d_j-(t-s)/d_k}\,ds .
$$

The substitution $s\mapsto t-s$ shows that $H$ is symmetric in the two durations’ means. The payoff difference between the two orders is therefore $H(t)(v_B/d_B-v_C/d_C)$ on the failure event, averaged over durations given $T=t$.

To check adaptive policies, induct on the number of remaining arms. After any first action use the stated priority on the smaller problem, which is optimal by induction. If one negative remains, pairing uses all remaining positive time. Drawing a positive arm purely first removes its duration from that time and cannot improve the payoff table. With two negatives still present, a pure draw loses time in exactly the same way under the optimal continuation. For a pair action, if the positive finishes first, the induction hypothesis uses the better priority thereafter. In comparing the two possible first pairs **with the same positive arm**, this common continuation is optimal but need not equal the continuation of the worse fixed order. We handle this point explicitly below.

Suppose the better arm is $B$, so $\Delta=v_B/d_B-v_C/d_C\ge0$. Write $T'=T-T_i$. When the first pair is $(i,C)$, switching from fixed $C$ priority to the optimal continuation matters only when $i$ finishes first, with probability $d_C/(a_i+d_C)$. It then gains $\Delta\,\mathbb E H(T')$ on the failure event, by the smaller fixed-order comparison. This includes $T'=0$ with $H(0)=0$. By contrast, first pairing $(i,B)$ already has the optimal continuation. Its advantage over $(i,C)$ with optimal continuation is therefore

$$
\Delta\left(\mathbb E H(T)-\frac{d_C}{a_i+d_C}\mathbb E H(T')\right)\ge0.
$$

Indeed $H(t+s)\ge e^{-s/d_C}H(t)$ by keeping the first $t$ units of the integral with $C$ second. Use independence and $\mathbb E e^{-T_i/d_C}=d_C/(a_i+d_C)$. This completes the induction. On the failure event this inequality is strict if $\Delta>0$, since $T_i>0$ almost surely and the discarded part of the integral is positive.

In particular one can take arbitrarily many independent copies of $P$ in the example. The proposed index of $B$ stays $5/4$, and that of $C$ is at least $7/4$. Yet $v_B=5/4$ and $v_C=1$, both costs are one, and simultaneous failure of the positive arms has positive probability. Thus even with multiple positive arms the proposed first choice is strictly suboptimal.

## Why the correction stops at two

A natural extension would recompute the corrected score using the maximum over all remaining negative-mean arms. Even that rule can fail with three. Consider independent rewards

| Arm | High reward | Probability of high reward | Other reward | Mean |
|---|---:|---:|---:|---:|
| $P$ | 8 | $3/5$ | $-6$ | $12/5$ |
| 1 | 3 | $1/3$ | $-4$ | $-5/3$ |
| 2 | 1 | $1/3$ | $-2$ | $-1$ |
| 3 | 2 | $1/4$ | $-2$ | $-1$ |

For arm 1, a high reward always wins among the negatives. For arm 2, conditional on success the expected maximum is $3/3+(2/3)(2/4+3/4)=11/6$. For arm 3 it is $3/3+2(2/3)=7/3$. The scores of $1,2,3$ are therefore $3/5,11/18,7/12$. After 2 is removed, the scores of 1 and 3 do not change. This forces order $(2,1,3)$ as long as $P$ survives.

Compare two policies that always pair $P$ with the next negative in their order. Write $L(S)$ for the expected terminal reward if $P$ is removed after precisely the negatives in $S$. The positive arm contributes $24/5$ unconditionally. Add $2/5$ times the expected maximum of the three negatives on the event of at least one success in $S$, counted as zero off that event. For example, for $S=\{1,2\}$ the latter expectation is $1+(2/3)(1/3)(2/4+3/4)=23/18$. The resulting table is

| Order | $L(\varnothing)$ | $L$ after one | $L$ after two | $L$ after three | Policy value |
|---|---:|---:|---:|---:|---:|
| $(2,1,3)$ | $24/5$ | $227/45$ | $239/45$ | $27/5$ | $1351204/264435$ |
| $(1,3,2)$ | $24/5$ | $26/5$ | $16/3$ | $27/5$ | $450528/88145$ |

Indeed, the chances $r_j$ of removing the paired negative are $36/61,12/17,12/17$ for $j=1,2,3$. Start with $27/5$ and go backwards through the order, replacing the continuation value $w$ by $(1-r_j)L(S)+r_j w$, where $S$ is the prefix before $j$. The second order improves the value by $76/52887$. Thus removing the contribution of the positive arm fixes the two-negative problem but does not give an index theorem for arbitrary numbers of arms.
