# Two fifths of a unit of approval at every prefix

**Theorem.** Every finite approval election with a nonempty electorate and positive voter masses has a ranking with justified representation at every nonempty prefix such that, for each fractional committee of that size, some voter gains strictly less than $2/5$ over the prefix. For rational input given explicitly, a deterministic algorithm computes such a ranking in polynomial bit time.

This strengthens [the three-fifths bound](THREE.md) for [Becker and Frank's question in §7](https://arxiv.org/pdf/2612.35194v1#page=18). We retain [their coverage test](https://arxiv.org/pdf/2612.35194v1#page=8). We estimate how much a score step contributes to the cost of future coverage steps by integrating backwards from full representation. The resulting estimate reduces to two polynomial inequalities on a cube.

Throughout, use
$$
 E=2/5,\qquad \lambda=1/1000,\qquad M=199/500 .
$$

## 1. Selection and the cost to bound

There are $m$ candidates and a finite nonempty electorate with positive masses $\mu_i$ summing to one. Each voter approves a set of candidates. A fractional committee has entries between zero and one and the sum of its entries is the committee size. A voter's utility is the sum of the entries of approved candidates. For any prefix of size $j>0$, JR means that the unrepresented voters supporting any one candidate have total mass less than $1/j$. The efficiency requirement is that against each size-$j$ fractional committee some voter gains strictly less than $E$ compared to the prefix.

If $m=0$ nothing is required. A voter with an empty ballot certifies efficiency for every prefix, and repeatedly maximizing newly represented mass gives JR. Indeed if a group of unrepresented voters sharing a candidate after $j$ steps had mass $1/j$ or more, each step would have covered at least that much and the group could not remain.

Otherwise put
$$
 x(t)=\min(Et,1),\quad f(x)=\frac E{E+x},\qquad
 g(t)= f(x(t))\min\{1,(1-x(t))/\lambda\}.
$$
Choose a probability distribution on candidates. Let $p_i$ be the probability that voter $i$ approves the sampled candidate. Choose the distribution to maximize
$$
 \log a+\sum_i\mu_i\int_0^{p_i/a-1}g(t)\,dt,\qquad a=\min_i p_i>0.
$$
Since $g(t)\le1/(1+t)$ up to $1/E$ and is zero thereafter, the integrals are at most $\log(1+1/E)\le\log 4$. Comparison with the uniform lottery restricts the maximization to the compact region $a\ge1/(4m)$.

Write $t_i=p_i/a-1$, $g_i=g(t_i)$, $x_i=x(t_i)$, $A=1-\sum_i\mu_i(1+t_i)g_i\ge0$ and $D=\sum_i\mu_i t_i g_i$. Thus $D\le 1/(1+E)<1$. As in the [earlier construction](THREE.md), there is a distribution $\rho$ on minimum-probability voters for which weights $v_i=A\rho_i+\mu_i g_i$ give every candidate score (the sum of weights of its supporters) at most $a$, with equality throughout the lottery support. Indeed, the right derivative towards any lottery with approval probabilities $p'_i$ gives
$$
 A\min_{i:p_i=a}p'_i+\sum_i\mu_i g_i p'_i\le a .
$$
The expression on the left is the minimum of a bilinear payoff over distributions on the minimum-probability voters. Finite minimax gives one distribution attaining the bound against every challenger lottery. This also holds when $A=0$. The mean score on our lottery is exactly $a$, giving the support claim. These voter weights sum to $1-D$.

After $j$ selections let $r$ be the represented voter mass and $H$ the largest new mass of an available candidate. When $jH>r$ choose a candidate covering $H$ new mass, called a coverage step. Otherwise use a score step, taking a maximum available score with the largest new mass among ties. This gives JR. In fact, if a group of mass $\gamma\ge1/k$ sharing an approval is still unseen after $k$ steps, every coverage step so far adds at least $\gamma$. Immediately before the last score step, say after $j$ choices, $r\ge jH\ge j\gamma$. The score step adds positive new mass by (1) below. Counting all subsequent coverage steps and the group itself now gives more than $k\gamma$. The first step is always a score step.

Write $u=1-r$ and $B=\sum_{\rm unseen}\mu_i x_i/E$. In either kind of step the new mass $h$ satisfies
$$
 h\ge\alpha(u+B),\qquad \alpha=a.                                      \tag{1}
$$
Indeed the lottery average of new mass is $\sum_{\rm unseen}\mu_i p_i\ge a(u+B)$. All previous winners have zero new mass, and while $u>0$ some available lottery candidate attains at least this average. Its score is maximal, so the score tie rule as well as the coverage rule suffices. We use $\alpha$ to allow a reduced positive cost later.

Let $X$ be the sum over coverage steps of $\alpha-\sum_{\rm new}\mu_i g_i$. For $\alpha=a$ these charges are nonnegative. Continue with $\alpha=a$ for this prefix comparison. The score of the $j$-th choice at a score step is at least the $j$-th highest score overall. At a coverage step the shortfall from that order statistic is at most the charge. A size-$j$ fractional committee has total score at most the sum of the top $j$ scores, by shifting mass to higher scores. Thus the weighted gain of any fractional challenger at **any** prefix is at most the final $X$. Since the weights sum to $1-D>0$, the desired voter exists if $X<E(1-D)$. The estimate for the final sum in §§2–3 holds for any $\alpha>0$ satisfying (1) when the first step is a score step and all coverage steps pass the stated test. Section 4 accounts separately for the cost of using a smaller $\alpha$.

## 2. A backward comparison

Stop at full representation and process the voters first represented on each step in any order along a unit interval indexed by represented mass $r$. Let $x=x_i$ and $g=g_i$ over the length $\mu_i$ belonging to voter $i$. Use $c=0$ on score steps and $c=1$ on coverage steps. Put $u=1-r$, $f(z)=E/(E+z)$ and let
$$
 z(r)=\frac1u\int_r^1 x(v)\,dv,\quad
 L(r)=\exp\left(\int_r^1 c(v)\frac{dv}v\right),\quad q(r)=r(L(r)-1)/u .
$$
All are continuous with one-sided limits. Indeed $z$ is eventually constant, $L$ is bounded because the first step is a score step, and $q$ stays in $[0,1]$ because $1\le L\le1/r$. Moreover $q(0)=0$ and on the final step $q$ is identically zero or identically one. Both $z$ and $q$ are constant on a final interval. Their derivatives elsewhere are bounded on each of finitely many pieces. Except at the endpoints of these pieces,
$$
 u z'=z-x,\qquad u q'=\tau=(1-c)\frac qr-c(1-q).
$$
Each step through full representation adds positive mass by (1). The clock $T$ starts at zero and has slope $\alpha/h$ on each step, where $h$ is that step's newly represented mass. Thus $T(r_{\rm start})=\alpha j$. On a coverage step starting at $r_0$, we have $T-rT'=\alpha(j-r_0/h)>0$ by the coverage test. On score steps $T'\le f(z)/u$ by (1) at the start, since $u/f(z)=u+\int_r^1 x(v)/E\,dv$ only decreases. Therefore
$$
 (LT)'\le (1-c)LT',\qquad
 \int_0^1 c T'\le\int_0^1 (1-c)(L-1)T'
 \le \int_0^1(1-c)\frac qr f(z).
$$
Indeed $L'=-cL/r$, and $L(1)=1$. Integrating the derivative and subtracting the score contributions to $T(1)$ gives the first integral inequality. There is no endpoint singularity since $q/r$ stays bounded near zero. We have $Et_i g_i=x_i g_i$ even beyond the cutoff, where $g_i=0$. Writing $X=\int c(T'-g)$ and $ED=\int xg$, we obtain
$$
 X+ED\le \lambda +\int_0^1 \left[(1-c)\frac qr f(z)+(x-c)f(x)\right]dr.    \tag{A}
$$
Replacing $g$ by $f(x)$ increases the second term on score steps. On coverage steps the loss per unit of represented mass is at most $\lambda$, as the change is confined to $x\ge1-\lambda$ and is multiplied by $1-x$.

## 3. Polynomial criterion

Take a polynomial $Y(r,q,z)$ with every term involving $q$ divisible by $r$. Suppose $Y(0,0,z)\le M(E+z)$ for all $0\le z\le1$. Write $w=E+z$. For each $c=0,1$ check on the whole four-dimensional unit cube in $r,q,z,x$
$$
 (E+x)\left[w(Y-uY_r-\tau Y_q)-(z-x)(wY_z-Y)
       - Ew(q+c(1-q))-Eq(z-x)\right] - E(x-c)w^2\ge0.                      \tag{B}
$$
All denominators cancel, in particular $qY_q/r$ is polynomial. Set
$$
 V=u\,\frac{Y-Eq}{E+z}.
$$
Along the path,
$$
 -V'=\frac{Y-Eq-uY_r-\tau(Y_q-E)}{w}
      -(z-x)\frac{wY_z-Y+Eq}{w^2}.
$$
Substitution shows that (B) is precisely $-V'\ge(1-c)(q/r)f(z)+(x-c)f(x)$. Since $V(1)=0$ and $V(0)\le M$, integration proves
$$
 X+ED\le M+\lambda=399/1000<E.                                      \tag{2}
$$

Here is the complete certificate. Entry $k$ of row $(i,j)$ is the coefficient of $r^i q^j z^k$ in $10^6Y$. Unlisted entries vanish.

| $i$ | $j$ | $k=0$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 159200 | 398000 | 0 | 0 | 0 |
| 1 | 0 | -276150 | 104415 | 586500 | -135319 | -125281 |
| 1 | 1 | 1248048 | -606462 | -85404 | -2909471 | 2160804 |
| 1 | 2 | -1784803 | 1089550 | -1580658 | 6015305 | -3762048 |
| 2 | 0 | 759679 | -160231 | -513491 | -426043 | 116217 |
| 2 | 1 | -3350433 | 2916747 | -8025861 | 17636057 | -8131421 |
| 2 | 2 | 4540734 | -6066584 | 19859553 | -33446331 | 13573885 |
| 3 | 0 | -903094 | 332743 | -589762 | 99567 | 2012844 |
| 3 | 1 | 3850762 | -5446928 | 25125106 | -42229103 | 17304762 |
| 3 | 2 | -4916784 | 9676429 | -43055838 | 65000000 | -25278852 |
| 4 | 0 | 437051 | 64315 | 339042 | -703695 | -1008861 |
| 4 | 1 | -1657305 | 2694375 | -14857480 | 26145884 | -11525855 |
| 4 | 2 | 1929327 | -4887406 | 24086291 | -36327280 | 14940034 |

The first row gives $Y(0,q,z)=M(E+z)$. Let $F$ be the left side of (B), in variable order $(r,q,z,x)$. Its coordinate degrees are bounded by $(4,2,5,2)$. Divide the four coordinate intervals into $(3,4,3,6)$ equal parts, respectively. We check each resulting box by substituting nonnegative variables.

In one coordinate let the degree bound be $d$ and the number of parts be $n$. For an interval $[a/n,(a+1)/n]$, $0\le a<n$, substitute
$$
 v=\frac{a+(a+1)t}{n(1+t)},\qquad t\ge0,
$$
and multiply by $n^d(1+t)^d$. The contribution of $v^k$ to the coefficient of $t^j$ is
$$
 n^{d-k}\sum_{h=\max(0,j-d+k)}^{\min(j,k)}
 {k\choose h}a^{k-h}(a+1)^h {d-k\choose j-h}.
$$
Here $0^0=1$. The row $j=d$ coincides with the next interval's row $j=0$, so only $nd+1$ rows are needed per coordinate.

Apply these four transformations in turn to $125\cdot10^6 F$, whose coefficients are integers. Each kind of step gives $13\cdot9\cdot16\cdot13=24336$ entries after deleting the shared rows. Their minimum is $149880533760$ for score steps and $362003437440$ for coverage steps. The [exact checker](two_fifths.py) constructs $F$ with rational coefficients, checks the initial value and degree bounds, and computes all these integers. Each transformed polynomial is positive for nonnegative arguments. Taking limits at the upper faces of the boxes proves (B) throughout the closed cube. This completes the existence proof.

## 4. A rational algorithm

We give the details for this potential, following [the rational search method](ALGORITHM.md). No logarithms, integrals or exact maximizers are needed in the algorithm. Handle empty ballots and $m=0$ as in §1. Assume $m\ge1$ and $n\ge1$ voters, all with nonempty ballots. Use input order to resolve remaining ties. Set
$$
 \sigma=1/(10000m),\quad \eta=\sigma^2/8,\quad d=2\eta/\sigma=\sigma/4 .
$$

### Approximate scores

In this section $q$ denotes a lottery. Take $q$ and $a$ satisfying $1/(4m)\le a\le\min_i p_i$ and define $t_i,x_i,g_i,A,D$ as before. We still have $A\ge0$ and $D\le5/7$. Suppose a probability distribution $\rho$ on all voters gives candidate scores at most $a+2\eta$ with weights $v_i=A\rho_i+\mu_i g_i$. The mean score under $q$ is
$$
 A\sum_i\rho_i p_i+\sum_i\mu_i g_i p_i\ge a.
$$
Thus the lottery mass on candidates scoring less than $a-\sigma$ is at most $2\eta/(\sigma+2\eta)\le d$. Call the others eligible.

Keep the coverage test and the choice at coverage steps unchanged. On a score step take an available eligible candidate of largest new mass, falling back to an available candidate of maximum score if no eligible candidate remains. The lottery mean of new mass is at least $a(u+B)$. Ineligible candidates contribute at most $du$ and previous winners contribute zero. For $u>0$ this leaves positive mass on available eligible candidates, one of which adds at least $(a-d)(u+B)$ new mass. Thus (1) holds with $\alpha=a-d>0$ in both kinds of step. This gives JR and permits (2) for the **final** sum $X$ with this reduced cost.

For the prefix comparison, charge a coverage step $a+2\eta$ minus the sum of $\mu_i g_i$ over newly represented voters. This is nonnegative by the bound on candidate scores. It exceeds the corresponding term of $X$ by $d+2\eta$. On a score step the shortfall from the corresponding order statistic is at most $\sigma+2\eta$, including the fallback. If $N$ is the total number of coverage steps and $S_j$ counts score steps through prefix $j$, we can extend the sum of nonnegative coverage charges to the end. Thus the weighted gain at prefix $j$ is at most $X+(d+2\eta)N+(\sigma+2\eta)S_j$. Since the two sets of steps are disjoint, $N+S_j\le m$. At every prefix the weighted gain of any fractional challenger is therefore at most
$$
 X+m(d+\sigma+2\eta)
 \le 399/1000-ED+3/20000 < E(1-D).
$$
The desired voter exists since the sum of the weights is $1-D>0$.

### Search for the lottery and weights

A feasible pair consists of a lottery and a number $0<a\le\min_i p_i$. Start with the uniform lottery and $a=1/m$. For the analysis define
$$
 \Phi(q,a)=\log a+\sum_i\mu_i\int_0^{p_i/a-1}g(t)\,dt .
$$
We never evaluate $\Phi$. The integral bound $\log 4$ and the initial lower bound $-\log m$ from §1 ensure $a\ge1/(4m)$ as long as $\Phi$ is nondecreasing.

At a given pair define, for each voter $i$ and candidate $c$, the payoff
$$
 b_i(c)= A\mathbf1_{\{i\text{ approves }c\}}+
             \sum_{j\text{ approving }c}\mu_j g_j .
$$
This is in $[0,1]$, since $A+\sum_j\mu_j g_j=1-D$. We either obtain the desired $\rho$ or find a lottery $q^*$ with probabilities $p_i^*$ and $a^*=\min_i p_i^*$ satisfying
$$
 Aa^*+\sum_i\mu_i g_i p_i^*>a+\eta . \tag{3}
$$
Here $a^*$ may be zero.

To do so, start each voter with weight one and run at most $T=\lceil4n/\eta^2\rceil$ rounds with $\xi=\eta/2$. In a round normalize the current weights to a distribution $\rho$. Choose a candidate maximizing $\sum_i\rho_i b_i(c)$. If this maximum is at most $a+2\eta$, return $\rho$ and stop. Otherwise record the maximizing candidate $c$ and multiply voter $i$'s unnormalized weight by $1-\xi b_i(c)$.

If no round stops, let $q^*$ be the empirical distribution of the $T$ recorded candidates. Let $V$ be the average of the $T$ maxima and $V_i$ the average payoff of voter $i$ over this list. The total terminal weight is at most $n\exp(-\xi T V)$. Each individual's terminal weight is at least $\exp(-\xi T V_i-\xi^2 T)$, using $\log(1-y)\ge-y-y^2$ on $[0,1/2]$. Hence
$$
 V_i\ge V-\xi-\frac{\log n}{\xi T}\ge V-\eta>a+\eta .
$$
Taking the minimum over $i$ proves (3).

### Progress and bit lengths

When (3) holds, replace $(q,a)$ by its convex combination with $(q^*,a^*)$, giving the latter coefficient $\gamma=\eta/L$ where $L=10^6m^3$. Start a new round of the search with all voter weights reset to one.

To verify progress, parameterize this segment by $0\le y\le1/2$, writing $\Delta a=a^*-a$ and $\Delta p_i=p_i^*-p_i$. Along it $a(y)\ge1/(8m)$ and $a(y)\le p_i(y)$, so the segment is feasible. With the quantities on the right evaluated at $y$,
$$
 \Phi'(y)=\frac{A(y)\Delta a+\sum_i\mu_i g_i(y)\Delta p_i}{a(y)}.
$$
By (3), $\Phi'(0)>\eta/a\ge\eta$. The derivative is $L$-Lipschitz on the segment. Here are explicit bounds.

* The ratios $p_i(y)/a(y)$ have derivative at most $8m+64m^2\le72m^2$ in absolute value.
* The function $(1+t)g(t)$ equals the taper $\min\{1,(1-x(t))/\lambda\}$, which is $400$-Lipschitz. Hence $g$ is $401$-Lipschitz since $1/(1+t)$ is bounded by one and is $1$-Lipschitz.
* The numerator thus has Lipschitz constant at most $801\cdot72m^2$ and absolute value at most one. The reciprocal $1/a(y)$ has derivative bounded in absolute value by $64m^2$. Hence $8m\cdot801\cdot72m^2+64m^2<L$ suffices.

The step of length $\gamma$ raises $\Phi$ by at least $\eta^2/(2L)$. The total increase is at most $\log m+\log 4\le m+1$, so a successful search occurs after at most $1+\lceil2L(m+1)/\eta^2\rceil$ searches.

All computations except the analysis use rational arithmetic. Both loop bounds are polynomial in $m,n$. The empirical $q^*$ and $a^*$ have common denominator $T$, and the current lottery and $a$ can be stored with common denominator initially $m$, multiplied by at most $T$ times the denominator of $\gamma$ after each segment update. Its bit length thus grows additively by $O(\log(mn+1))$ per update. The fixed formulas for $g$, $A$ and the payoffs use rational functions of bounded degree and sums of at most $n$ rationals, with polynomial bit lengths. Within one search each unnormalized weight is a product of at most $T$ such factors. Normalization is used for comparisons only and is never fed back into those products. This bounds all intermediate bit lengths by a polynomial in the explicit input size. The final ranking needs only score and mass comparisons.
