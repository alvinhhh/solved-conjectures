# Joint extremes with a random initial state

Fix the conventions of [the fixed-state theorem](joint.md). Write $M$ for the number of initial jobs, $V$ for the sum of their positive residual services and $X\sim G$ for the tagged service. We use the **same** residual list for both policies and the same future input. The list, the tagged service and the future input are mutually independent. We allow arbitrary dependence within the list. Assume $E M^p<\infty$ for some $p>\nu$. In particular, the list can have the stationary LCFS-PR law, with geometric count as in [JLB §6.1.4](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=21). Since stationary workload is invariant under work-conserving service disciplines, the FCFS marginal then has the [stationary law](stationary.md) used here. This construction specifies the coupling. Separate marginal stationarity alone would leave it undetermined. In particular $V$ is computed from the LCFS-PR list, so it is generally dependent on $M$.

For every finite-mean service law with $\bar G\in RV_{-\nu}$, $\nu\ge1$, every $a>0$ and $b\ge0$, let the event $A_u(a,b)$ impose $\mathcal E_L>au$ and, when $b>0$, also $\mathcal E_F>bu$. Define $q,h,T=V+X$ as in the fixed-state theorem, with $x=X$. Put

$$
 W_{a,b}(s)=
 \begin{cases}
 q(s)/a & b=0,\\
 \min(q(s)/a,\kappa h(s)/b)& b>0 .
 \end{cases}
$$

Then

$$
 \boxed{\displaystyle
 \lim_{u\to\infty}\frac{P(A_u(a,b))}{\bar G(u)}
 =\frac{E[M^\nu]}{[a(1-\rho)]^\nu}
 +\lambda(1-\rho)^{-1-\nu}
 E\int_0^{V+X} W_{a,b}(s)^\nu\,ds .}
 \tag{1}
$$

The two terms correspond to a large tagged service and a large future busy period. The first is independent of every fixed FCFS threshold $b$, because that mechanism gives a quadratic FCFS cost. The integral is finite since $\int q(s)^\nu ds\le M^\nu X$. For $M=0$ the whole expression vanishes. When $M=1$ almost surely and $b=0$, the coefficient simplifies to $a^{-\nu}(1-\rho)^{-1-\nu}$, in agreement with the busy-period tail.

## Proof of (1)

Put $r=1-\rho,\ C=r^{-1-\nu},\ \mu=E X,\ g=\bar G$. First condition on the initial list.

Fix a finite list of length $n>0$. Write $D_i(x)$ for its individual LCFS delays and $Z(t)=t+Y(t)$ for the drain time of $t$ units. Here $Y(t)$ sums the busy durations on the record axis up to $t$. For deterministic $x$, each $D_i(x)$ has law $Z(x)$ by stationary increments. Integrating over the tag gives exactly an ordinary busy duration started with law $G$, including duration zero when $X=0$. This remains true when only positive marks count. In that case the positive-root law is mixed with a zero duration, so $P(X>0)C\bar G_*(u)=C\bar G(u)$. Thus, for $t=a/n$,

$$
 P(D_i(X)>tu)\sim C t^{-\nu} g(u),\qquad
 P(D_i(x)>tu)/g(u)\longrightarrow \lambda C t^{-\nu} x .
$$

The second limit follows from the scalar compound Poisson tail at fixed time, since $\kappa x$ is the expected number of jumps and $\kappa\bar G_*=\lambda g$. No independence among the delays is used.

Choose $0<d<t r$. Intersect each of the events $D_i(X)>tu$ and $A_u(a,b)$ with $X>du$. The probabilities of these intersections divided by $g(u)$ all tend to $(tr)^{-\nu}$. Indeed $D_i(x)/x\to1/r$, the sum divided by $x$ tends to $n/r$, and $\mathcal E_F(x)/x^2\to\kappa/(2r)>0$. These limits follow almost surely from the strong laws for the cumulative duration and customer count on the record axis. In fact $D_i(x)=Z(w_i+x)-Z(w_i)$, with $w_i$ fixed, and $\mathcal E_F(x)$ integrates the count process at $V+y$ for $0<y<x$. Its linear growth rate is $\kappa E N=\kappa/r$, so integration gives the factor $1/2$. Use the right-continuous versions simultaneously for all $x$. The same slopes hold with the other tie convention by squeezing the monotone costs at $x$ between their right-continuous values at $x-1$ and $x+1$ for $x>1$. Ties have probability zero for either a fixed tag or an independent random tag.

With probability tending to one all slope bounds hold for every $x>du$. Their failure costs $o(g(du))$ by independence. Indeed for any $0<\epsilon<tr-d$, take the slope errors small enough that on the good event all these intersections contain $\{X>(tr+\epsilon)u\}$ and lie inside $\{X>(tr-\epsilon)u\}$. The FCFS inequality holds throughout $X>du$ for large $u$ by its quadratic growth. Use regular variation and send $\epsilon\downarrow0$.

On the remaining part define

$$
 f_u(x)=\mathbf1_{x\le du}P(Z(x)>tu)/g(u),\quad
 j_u(x)=\mathbf1_{x\le du}P(A_u\mid X=x,\text{list})/g(u).
$$

If the LCFS sum exceeds $au$, some delay exceeds $tu$. Hence $0\le j_u\le n f_u$, and

$$
 \int f_u\,dG\to C t^{-\nu}-(tr)^{-\nu}
 =\rho C t^{-\nu}=\int\lambda C t^{-\nu}x\,dG(x).
$$

We have pointwise convergence for both functions by the fixed-state result, with value zero at $x=0$. Fatou applied to $j_u$ and $n f_u-j_u$ gives convergence of the integrals of $j_u$ to the integral of its pointwise limit. The limit is $\lambda C E\big[\int W_{a,b}^\nu\,ds\mid\text{list}\big]$. Here the LCFS marginal when $b=0$ follows from the one-coordinate formula in the fixed-state proof.

Finally, if $\sum_i D_i(X)>au$, then $\sum_i(D_i(X)\wedge au)\ge au$. Convexity gives

$$
 P(A_u\mid\text{list})\le n^p\,E[(Z(X)\wedge au)^p]/(au)^p
 =O_a(n^p g(u))
$$

for any $p>\nu$, by Karamata's theorem applied to the integral of the busy tail against $p s^{p-1}$ up to $au$. This bound is independent of the residual sizes. Dominated convergence over lists proves (1) under the stated moment assumption. Empty lists contribute zero.

## Consequence at the heavier scale

When $V$ has the stationary workload law, (1) gives $P(\mathcal E_L>au)=o(P(\mathcal E_F>u))$, by [the stationary theorem](stationary.md). For $\nu>1$ the index of the FCFS survival function is $-\beta$, $\beta=\min(\nu-1,\nu/2)$. Thus the joint tail measure normalized by $P(\mathcal E_F>u)$ lies on the vertical axis and has radial density $\beta r^{-\beta-1}$ there. For $\nu=1$ the comparison still holds, while the stationary FCFS tail is slowly varying. Formula (1) in both cases describes a different scale, restricted to positive LCFS thresholds.

## Evaluating the stationary coefficient

Use [JLB §4.4.1, equation (40)](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=15). The stationary LCFS-PR count has $P(M\ge k)=\rho^k$. Given the count, the residual services are iid with density $g(t)/\mu$ on $t>0$. Thus a series evaluates the integral term of (1) without sampling whole lists. Put $\tau=b/(\kappa a)$, $f_y(k)=\min(k,y/\tau)^\nu$ with $f_y(k)=k^\nu$ at $b=0$, and $d_k(y)=f_y(k)-f_y(k-1)$. Write $S_j=R_1+\cdots+R_j$ for sums of iid equilibrium residuals, $S_0=0$, $F_j(y)=P(S_j\le y)$, and $A_j(x)=E[(x-S_j)_+]$. Then

$$
 a^\nu E\left[\int W_{a,b}^\nu\,ds\mid X=x\right]
 =\sum_{k\ge1}\rho^k\left[
 \int_0^x F_{k-1}(y)d_k(y)\,dy
 +\frac{\rho}{r}\big(A_{k-1}(x)-A_k(x)\big)d_k(x)
 \right].
$$

To verify, reverse distance from the final endpoint, $y=V+x-s$. Up to endpoints the windows now start at $S_0,\ldots,S_{M-1}$ and each has length $x$. Extend multiplicity by zero off their union. At $y<x$, at least $k$ windows cover $y$ precisely when $M\ge k$ and $S_{k-1}\le y$. This contributes the first integral since $h=y$.

Over the whole axis, $(q-k+1)_+$ counts consecutive covered blocks of size $k$. Its integrated expectation is $E[(M-k+1)_+]A_{k-1}(x)$. Subtract the corresponding expression for $k+1$ to get the expected length with $q\ge k$. Subtract also $P(M\ge k)A_{k-1}(x)$ for the part below $x$. This leaves $E[(M-k)_+]\,(A_{k-1}(x)-A_k(x))$ where $h=x$, giving the second term. The argument before substituting the two geometric factors also works for independent arbitrary counts and iid gaps.

All summands are nonnegative. Since $d_k(y)\le k^\nu-(k-1)^\nu$, averaging over $X$ and stopping at $k=K$ loses at most

$$
 \frac{\lambda C\mu}{a^\nu r}\sum_{k>K}\rho^k\big(k^\nu-(k-1)^\nu\big)
$$

in the full coefficient of (1), with its tag term kept exact. This bound does not require a finite mean residual. At $\nu=1,b=0$, summing the series telescopes to $x\rho/r$ before averaging, recovering the overlap-independent answer.

## Two initial jobs

Take rate 1, two remaining services equal to 1, and a Pareto tagged service with scale $1/4$ and exponent 2. Here $\rho=1/2$. At $a=1$ the tagged-service term of (1) is 16. For $b=0$ the two LCFS intervals overlap for length $(X-1)_+$, hence the integral in (1) is $2X+2(X-1)_+$. Its expectation is $1+1/8$, giving total coefficient $16+8(1+1/8)=25$.

This distinguishes equality in distribution for individual delays from pathwise equality. Each old job separately has the busy-period delay law after averaging over $X$. If both always received the very same delay, the tail coefficient of their sum would be $2^2(1-\rho)^{-3}=32$. In the record representation, the two intervals for $x<1$ are disjoint and the future contributions on them are conditionally independent.

For $a=b=1$, integration of the squared minimum over $(1,1+x]$ and $(2,2+x]$, counting overlap through $q$, gives

$$
 \int W_{1,1}^2 =
 \begin{cases}
  4x^3/3 & x\le1,\\
  1+x^3/3 & 1<x\le2,\\
  4x-13/3 & x>2.
 \end{cases}
$$

For example when $x>1$, the three contributions are $1$ on $(1,2]$, $\int_1^x \min(2,t)^2dt$ on the overlap and $1/3$ on the final unit interval. Integrating against $x^{-3}/8$ on $[1/4,\infty)$ gives $1/8+17/192+35/192=19/48$. The joint coefficient is $16+8(19/48)=115/6$.
