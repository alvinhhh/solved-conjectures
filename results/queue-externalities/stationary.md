# Stationary FCFS externalities in the M/G/1 queue

**Question.** Jacobovic, Levering and Boxma (JLB), [Queueing Systems 104 (2023), 239–267](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf), [§6.1.4, p. 258](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=21), conjecture tail index $1-\nu$ for the total extra waiting time imposed by a typical arrival in stationary FCFS when the service survival function $\bar G$ varies regularly with index $-\nu$, $1<\nu<2$.

**Result.** Use a unit-speed server. Let arrivals be Poisson at rate $\lambda>0$, services iid nonnegative of law $G$, independent of arrivals, and $\rho=\lambda E X<1$. Write $X\sim G$ for the added customer's service and $V$ for the independent prearrival stationary workload. Put $m=\lambda/(1-\rho)$ when all arrivals count. A convention for zero service is given below. For the entire conjectured range,

$$
 \boxed{P(\mathcal E_F>u)\sim
 m^{\nu-1}E[X^{\nu-1}]\,P(V>u)
 \sim \frac{\lambda\,m^{\nu-1} E[X^{\nu-1}]}{(1-\rho)(\nu-1)}
 u\bar G(u).}
$$

## Short proof for the conjecture

At a typical arrival, removing the tagged point leaves an ordinary two-sided marked Poisson process independent of its mark, by the [Mecke formula, Last and Penrose, Theorem 4.1](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf#page=39) with intensity $\lambda\,dt\,G(dx)$. The prearrival workload depends on the strict past. It is therefore independent of the tagged service and the future input, which are themselves independent. Equivalently, insert an independent tagged service at time zero in a stationary system.

Using [Jacobovic and Mandjes, Corollary 2, (23) and (25)](https://arxiv.org/pdf/2207.02599#page=12) or JLB Theorem 1, equation (10), conditioned on $V,X$ and using independent stationary increments,

$$
 \mathcal E_F\overset d= X S(V)+\int_0^X S'(s)\,ds=:A+D .
$$

Here $S,S'$ are independent copies of JLB's compound Poisson count process $S_2$, independent of $(X,V)$. Both terms use the **same** $X$. The representation includes $V=0$ by starting with an empty queue, also explicit in JLB (75). A direct pathwise justification is in [the joint proof](joint.md), step 3. The jumps count customers in a busy period, with mean $1/(1-\rho)$ by the subcritical family tree with mean offspring $\rho$. Thus $E S(t)=mt$, and $S(t)/t\to m$ almost surely. By Pollaczek–Khinchine, $V$ is a geometric sum of equilibrium services with mean number $\rho/(1-\rho)$. Their tail is $\int_u^\infty\bar G(s)ds/E X$, regularly varying with index $-a=1-\nu$ by Karamata. The geometric sum therefore has tail

$$
 H(u):=P(V>u)\sim \frac{\lambda}{1-\rho}\int_u^\infty\bar G(s)ds
 \sim \frac{\lambda u\bar G(u)}{(1-\rho)(\nu-1)}.
$$

Indeed for fixed count $k$ the sum has asymptotic tail $k$ times the summand tail by subexponentiality. The union bound at $u/k$ and Potter bounds give a polynomial majorant in $k$, summable under the geometric law.

For any $\epsilon,\delta>0$, independence bounds

$$
 P(|S(V)-mV|>\epsilon u,\ V\le\delta u)
 \le 2m E[V;V\le\delta u]/(\epsilon u)
 = O_\epsilon(\delta^{1-a})H(u)
$$

in the limsup after dividing by $H(u)$, by truncated Karamata. For $\delta u<V\le Mu$, bound the probability by

$$
 H(\delta u)P\left(\sup_{t\ge\delta u}|S(t)/t-m|>\epsilon/M\right)=o(H(u))
$$

for fixed $M>\delta$. The rest costs at most $H(Mu)$. Send $M\to\infty$, then $\delta\downarrow0$. Squeezing around $mV$ yields $P(S(V)>u)\sim m^a H(u)$. By independence and Breiman's lemma, $P(A>u)\sim E[X^a]m^aH(u)$, since $E X<\infty$ and $a<1$.

For clarity, the product step also follows directly. For a tail $K\in RV_{-a}$, $a>0$, and independent nonnegative multiplier $Y$ with a finite $(a+\eta)$-moment, $K(u/Y)/K(u)\to Y^a$ pointwise (zero at $Y=0$). Potter bounds dominate by $C(1+Y^{a+\eta})$ for large $u$, also when $u/Y$ is bounded since $1/K(u)=O(u^{a+\eta})$. Take expectations.

Choose $a<p<\nu/2<1$. Jensen's inequality conditional on $X$ gives

$$
 E[D^p]\le (m/2)^p E[X^{2p}]<\infty .
$$

Hence $P(D>\epsilon u)=o(H(u))$ for each fixed $\epsilon>0$. Squeeze between $P(A>u)$ and $P(A>(1-\epsilon)u)+P(D>\epsilon u)$, then let $\epsilon\downarrow0$. This proves the conjecture without assuming a finite second service moment or using any busy-period tail estimate.

**Zero service.** JLB §2 permits $G(0)>0$, while (6) indexes jumps of the cumulative input. If only strictly positive jumps count, thin the background process to rate $\kappa=\lambda P(X>0)$ with service law $G_+=G(\cdot\mid X>0)$. Use $m=\kappa/(1-\rho)$ throughout, keeping the added customer's stated law $G$. Neither $\rho$ nor $\lambda\bar G(u)=\kappa\bar G_+(u)$ changes. If all customers count, including zero marks, keep the unthinned marked Poisson process, with zero-duration roots counting once. In each case the compound Poisson representation follows by grouping arrivals into busy excursions from successive descending workload levels, as in JLB §3.1.

## The two contributions for general service tails

For **every** $\nu>1$, under the same independence and stability assumptions with $\bar G\in RV_{-\nu}$,

$$
 P(\mathcal E_F>u)\sim m^{\nu-1}E[X^{\nu-1}]H(u)
 +\bar G(\sqrt{2u/m}).
$$

The first term dominates for $1<\nu<2$, the second for $\nu>2$. At $\nu=2$ both have exponent one, and both slowly varying factors must be retained in general.

To prove this, the busy-period customer count has moments of all orders $1\le q<\nu$ by the busy-period estimate and Poisson comparison proved in [joint.md](joint.md). Hence $E[S(t)^q]\le C_q(1+t)^q$ by bounding with the sum of $\lceil t\rceil$ iid unit increments and using Minkowski's inequality.

Use the following observation. Suppose $T\ge0$ has tail $H_T\in RV_{-b}$, $b>0$, and is independent of the pair $(F,Z)$, where $F$ is jointly measurable on nonnegative times and the probability space with right-continuous paths and $Z$ is a random slope. If $F(t)/t\to Z$ almost surely and $E|F(t)-t Z|^q\le C(1+t)^q$ for some $q>b$, then

$$
 P(|F(T)-TZ|>\epsilon u)=o(H_T(u)).
$$

For fixed $\epsilon>0$ put $p(u,t)=P(|F(t)-tZ|>\epsilon u)$. Joint measurability and independence give the left side as the integral of $p(u,t)$ against the law of $T$. For $\delta u<t\le Mu$ the kernel is bounded by $P(\sup_{s\ge\delta u}|F(s)/s-Z|>\epsilon/M)$, which tends to zero. Right continuity lets us take this supremum over rational times. These are the middle-range hypotheses of the [integral estimate](FORMAL.md).

The preceding three-region proof applies verbatim with the first bound replaced by $C\epsilon^{-q}u^{-q}E[(1+T)^q;T\le\delta u]$. Truncated Karamata gives limsup relative to $H_T(u)$ at most $C'\epsilon^{-q}\delta^{q-b}$.

Take $\max(1,\nu-1,\nu/2)<q<\nu$. Apply the observation first to $T=V,F(t)=X S(t),Z=mX$, then to $T=X^2,F(t)=\int_0^{\sqrt t}S'(s)ds,Z=m/2$. The second limit follows by integrating the strong law and the moment bound follows from $F(t)\le\sqrt t S'(\sqrt t)$. Thus it suffices to add the tails of $mXV$ and $mX^2/2$ if simultaneous exceedances are negligible. Breiman gives the first tail as above. For any fixed $\epsilon>0,K>0$ and sufficiently large $u$, simultaneous exceedance of $\epsilon u$ requires $X>K$, so the joint probability is bounded by $P(mX\mathbf1_{X>K}V>\epsilon u)$. Its ratio to $H(u)$ tends to $(m/\epsilon)^{\nu-1}E[X^{\nu-1};X>K]$, tending to zero as $K\to\infty$. Inclusion-exclusion below and the union of individual exceedances at $(1-\epsilon)u$ and the simultaneous exceedance at $\epsilon u$ above now give the asserted sum. The approximation errors vanish on this scale by the observation.

## Integrable index-one boundary

Suppose now $\bar G\in RV_{-1}$ and $E X<\infty$. Then

$$
 \boxed{P(\mathcal E_F>u)\sim P(X>0)H(u)
 \sim \frac{\lambda P(X>0)}{1-\rho}\int_u^\infty\bar G(s)\,ds.}
$$

Indeed $I(u)=\int_u^\infty\bar G(s)\,ds$ satisfies $I(u)/(u\bar G(u))\to\infty$, since integrating from $u$ to $Cu$ for any fixed $C>1$ gives limiting lower bound $\log C$ by regular variation. For each $c>0$ the difference $I(cu)-I(u)=O_c(u\bar G(u))$, so $I$ is slowly varying. The preceding geometric-sum argument still gives $H(u)\sim\lambda I(u)/(1-\rho)$. For fixed $k$, subexponentiality here follows just by comparing the maximum of $k$ summands to the thresholds $u$ and $u/k$.

Choose $M>1/m$. On $V>Mu$, the strong law implies $S(V)>u$ with conditional probability tending to one, by independence and the eventual uniform lower bound on $S(t)/t$ for $t>Mu$. Also $H(Mu)\sim H(u)$. The part with $V\le Mu$ contributes at most

$$
 \frac{m}{u}E[V;V\le Mu]
 =\frac{m}{u}\left(\int_0^{Mu} H(t)\,dt-MuH(Mu)\right)
 =o(H(u))
$$

by Karamata. Hence $P(S(V)>u)\sim H(u)$. The product argument with exponent zero and $0<\eta<1$ has pointwise limit $\mathbf1_{\{X>0\}}$. This yields the factor $P(X>0)$. Finally the same Jensen estimate for $D$ with $0<p<1/2$ makes its tail negligible relative to $H$. The conclusion is slow variation, with no positive power index asserted.
