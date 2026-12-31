# Constructing the ranking with rational arithmetic

**Theorem.** Given an explicitly listed finite approval profile with positive rational voter masses of total one, we can compute a ranking satisfying prefix-JR and $2/3$-additive weak fractional Pareto optimality at every prefix in deterministic polynomial bit time.

We use [the two-thirds proof](TWOTHIRDS.md), including its constants, the clipped function $g$ and the selection test of [Becker and Frank](https://arxiv.org/pdf/2612.35194v1#page=8). We allow a small error in the candidate scores, and use a different tie rule on score steps. The bounds below prove polynomial running time. The exponents and constants are large.

Let $m$ be the number of candidates and $n\ge1$ the number of voters. Use the empty ranking for $m=0$ and the greedy rule of §1 of the two-thirds proof if anyone has an empty ballot. Assume henceforth $m\ge1$ and every voter has an approval. Fix input order to resolve all ties. Put
$$
 \sigma=1/(10000m),\qquad \eta=\sigma^2/8,\qquad d=2\eta/\sigma=\sigma/4 .
$$

## 1. Sufficient data

Take a lottery $q$ with approval probabilities $p_i$, and a number $a$ satisfying
$$
 1/(3m)\le a\le\min_i p_i.
$$
Set $t_i=p_i/a-1$, $g_i=g(t_i)$, $A=1-\sum_i\mu_i(1+t_i)g_i$ and $D=\sum_i\mu_i t_i g_i$. Thus $A\ge1/8$. Suppose there is a probability vector $\rho$ on the voters such that with weights
$$
 v_i=A\rho_i+\mu_i g_i
$$
each candidate's score, the sum of $v_i$ over its supporters, is at most $a+2\eta$. These weights sum to $1-D$. The mean score under $q$ is
$$
 A\sum_i\rho_i p_i+\sum_i\mu_i g_i p_i\ge a.
$$
Consequently the lottery mass on candidates scoring less than $a-\sigma$ is at most $2\eta/(\sigma+2\eta)\le d$. Call the others eligible.

As in §2 of the two-thirds proof, let $j$ count previous selections, $r$ be the represented mass, $u=1-r$, $B=\sum_{\rm unseen}\mu_i\min(t_i,3/2)$, and $H$ the maximum new mass of an available candidate. When $jH>r$, take a candidate with new mass $H$. Otherwise take an available eligible candidate with the most new mass. If no eligible candidate remains, take an available candidate of largest score.

The new mass $h$ always satisfies
$$
 h\ge (a-d)(u+B).
$$
Indeed, before discarding any candidates, the lottery mean of new mass is at least $a(u+B)$. The ineligible candidates contribute at most $du$ and previously selected candidates contribute zero. If $u>0$ the remaining contribution is positive, so there is an available eligible candidate attaining at least $(a-d)(u+B)$. If $u=0$ the desired inequality is automatic. The induction proving prefix-JR applies without change.

Let $\alpha=a-d>0$. Define $X$ as in the two-thirds proof using $\alpha$ for the cost of a coverage step, keeping $t_i,g_i,B,D$ as defined above. The estimates from (2) through §7 involving the clock and the final value of $X$ need only the new-mass bound with $\alpha$, the cutoff relations, and the coverage test. In particular all uses of $a$ in the clock now use $\alpha$. The result is
$$
 X_{\rm end}+ED < E-M,\qquad E=2/3,\qquad M=69613/286875000,
$$
where $M$ is the difference between $2/3$ and the final rational upper estimate there. We only use the final value of $X$ with this cost. At intermediate prefixes we use the nonnegative charges at cost $a+2\eta$.

For the prefix comparison instead charge a coverage step $a+2\eta$ minus the sum of $\mu_i g_i$ over newly represented voters. This charge is nonnegative by the upper bound on scores. On a score step the shortfall relative to the candidate of the corresponding rank in decreasing score order is at most $\sigma+2\eta$, including the fallback to a maximum available score. Thus at **any** prefix the weighted gain of every fractional challenger is at most
$$
 X_{\rm end}+m(d+\sigma+2\eta)
 < E(1-D),
$$
since $m(d+\sigma+2\eta)\le 3/20000<M$. The weights have positive sum $1-D$. Therefore some voter has gain less than $E$ against that challenger.

## 2. Finding sufficient data

A feasible pair consists of a lottery and a number $0<a\le\min_i p_i$. Start with the uniform lottery and $a=1/m$. For the analysis define
$$
 \Phi(q,a)=\log a+\sum_i\mu_i\int_0^{p_i/a-1}g(t)\,dt .
$$
We never evaluate $\Phi$. Each integral lies in $[0,3/4]$ because $g\le1/2$ and vanishes from $3/2$ onward. So as long as $\Phi$ is nondecreasing we have $a\ge e^{-3/4}/m>1/(3m)$.

At a given pair define, for each voter $i$ and candidate $c$, the payoff
$$
 b_i(c)= A\mathbf1_{\{i\text{ approves }c\}}+
             \sum_{j\text{ approving }c}\mu_j g_j .
$$
This is in $[0,1]$, since $A+\sum_j\mu_j g_j=1-D$. We either obtain the desired $\rho$ or find a lottery $q^*$ with probabilities $p_i^*$ and $a^*=\min_i p_i^*$ satisfying
$$
 Aa^*+\sum_i\mu_i g_i p_i^*>a+\eta . \tag{11}
$$
Here $a^*$ may be zero.

To do so, start each voter with weight one and run at most $T=\lceil4n/\eta^2\rceil$ rounds with $\lambda=\eta/2$. In a round normalize the current weights to a distribution $\rho$. Choose a candidate maximizing $\sum_i\rho_i b_i(c)$. If this maximum is at most $a+2\eta$, return $\rho$ and stop. Otherwise record the maximizing candidate $c$ and multiply voter $i$'s unnormalized weight by $1-\lambda b_i(c)$.

If no round stops, let $q^*$ be the empirical distribution of the $T$ recorded candidates. Let $V$ be the average of the $T$ maxima and $V_i$ the average payoff of voter $i$ over this list. The total terminal weight is at most $n\exp(-\lambda T V)$. Each individual's terminal weight is at least $\exp(-\lambda T V_i-\lambda^2 T)$, using $\log(1-y)\ge-y-y^2$ on $[0,1/2]$. Hence
$$
 V_i\ge V-\lambda-\frac{\log n}{\lambda T}\ge V-\eta>a+\eta .
$$
Taking the minimum over $i$ proves (11).

## 3. Progress and bit lengths

When (11) holds, replace $(q,a)$ by its convex combination with $(q^*,a^*)$, giving the latter coefficient $\gamma=\eta/L$ where $L=10^6m^3$. Start a new round of the search with all voter weights reset to one.

To verify progress, parameterize this segment by $0\le y\le1/2$, writing $\Delta a=a^*-a$ and $\Delta p_i=p_i^*-p_i$. Along it $a(y)\ge1/(6m)$ and $a(y)\le p_i(y)$, so the segment is feasible. With the quantities on the right evaluated at $y$,
$$
 \Phi'(y)=\frac{A(y)\Delta a+\sum_i\mu_i g_i(y)\Delta p_i}{a(y)}.
$$
By (11), $\Phi'(0)>\eta/a\ge\eta$. The derivative is $L$-Lipschitz on the segment. Here are explicit bounds.

* The ratios $p_i(y)/a(y)$ have derivative at most $6m+36m^2\le42m^2$ in absolute value.
* From the three branches, $g$ is $170$-Lipschitz, since $E/(4x_0(1-x_0))<170$ and the middle branch has derivative of magnitude at most $E$. The function $(1+t)g(t)$ is $500$-Lipschitz by the product rule up to $3/2$ and constancy thereafter. Both functions are continuous at the joins.
* The numerator thus has Lipschitz constant at most $670\cdot42m^2$ and absolute value at most one. The reciprocal $1/a(y)$ has derivative bounded in absolute value by $36m^2$. Hence $6m\cdot670\cdot42m^2+36m^2<L$ suffices.

The step of length $\gamma$ raises $\Phi$ by at least $\eta^2/(2L)$. The total increase is at most $\log m+3/4$, so a successful search occurs after at most $1+\lceil2L(m+1)/\eta^2\rceil$ searches.

All computations except the analysis use rational arithmetic. Both loop bounds are polynomial in $m,n$. The empirical $q^*$ and $a^*$ have common denominator $T$, and the current lottery and $a$ can be stored with common denominator initially $m$, multiplied by at most $T$ times the denominator of $\gamma$ after each segment update. Its bit length thus grows additively by $O(\log(mn+1))$ per update. The fixed formulas for $g$, $A$ and the payoffs use rational functions of bounded degree and sums of at most $n$ rationals, with polynomial bit lengths. Within one search each unnormalized weight is a product of at most $T$ such factors. Normalization is used for comparisons only and is never fed back into those products. This bounds all intermediate bit lengths by a polynomial in the explicit input size. The final ranking needs only score and mass comparisons.
