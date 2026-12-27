# Joint extremes of LCFS-PR and FCFS externalities

Jacobovic, Levering and Boxma (JLB), [Queueing Systems 104 (2023), 239–267](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf), [§6.1.3, p. 258](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=21), ask whether service-tail regular variation implies bivariate regular variation of their coupled externalities. They also ask about the busy-period pair. **Both answers are yes for every positive added service.** Zero added service produces the identically zero externality vector, which has no nonzero tail measure.

## Statement

Take the stable M/G/1 of JLB §2 with $\lambda>0,\rho=\lambda E X<1, X\sim G$, and $\bar G\in RV_{-\nu}$. Necessarily $\nu\ge1$, including the finite-mean borderline. Use the same future arrivals and services in both queues. Fix any $n\ge1$, remaining services $v_i>0$ ordered from oldest to newest, and $x>0$. Set

$$
 v=\sum_i v_i,\quad w_k=\sum_{i=k}^n v_i,\quad T=v+x,
 \quad q(s)=\sum_{k=1}^n\mathbf1_{\{w_k<s\le w_k+x\}},
 \quad h(s)=\min(x,T-s)\quad(0<s<T).
$$

For ordinary customer counts put $\kappa=\lambda$. If zero-service marks are possible and only visible jumps count as in a literal reading of JLB (6), put $\kappa=\lambda P(X>0)$ and use the conditional positive service law $G_*$ for busy periods. Otherwise set $G_*=G$. In both cases $\kappa\bar G_* = \lambda\bar G$ on the positive half-line and $\kappa E_{G_*}X=\rho$.

Let $C=(1-\rho)^{-1-\nu}$. On the nonnegative quadrant minus the origin the limit is

$$
 \boxed{\frac{P((\mathcal E_L,\mathcal E_F)/u\in\cdot)}{\bar G(u)}
 \ \xrightarrow{v}\ \lambda C\int_0^T\!\int_0^\infty
 \delta_{r(q(s),\kappa h(s))}(\cdot)\,\nu r^{-\nu-1}dr\,ds .}
$$

It is a nonzero homogeneous Radon measure of order $-\nu$. It assigns no mass to the positive horizontal axis since $h>0$ almost everywhere. The interval $(v,T)$ contributes interior mass. The positive vertical axis has mass above height $b>0$ equal to

$$
  \lambda C(\kappa x/b)^\nu\left[v_n+\sum_{i=1}^{n-1}(v_i-x)_+\right].
$$

Indeed $q=0$ exactly in the uncovered gaps of the intervals $(w_k,w_k+x]$, up to endpoints. Inside $(0,v]$ their total uncovered length is the bracketed quantity and $h=x$ there. This describes mass in the limit, where the scaled first coordinate can tend to zero without being identically zero. For an initially empty system take $v=q=0$ with $T=x>0$, giving a purely vertical limit. For simultaneous thresholds $a,b>0$, the limit of $P(\mathcal E_L>au,\mathcal E_F>bu)/\bar G(u)$ is

$$
 \lambda C\int_0^T\min\{q(s)/a,\kappa h(s)/b\}^{\nu}\,ds.
$$

## Proof

**1. Busy-period duration.** Write $(B,N)$ for duration and number served in the chosen stream, including the initiating arrival. The scalar estimate

$$
 P(B>u)\sim (1-\rho)^{-1}\bar G_*((1-\rho)u)\sim C\bar G_*(u)
$$

agrees with JLB (53). See also [De Meyer and Teugels](https://doi.org/10.2307/3212973). To derive it under the present hypotheses, including the finite-mean case $\nu=1$, apply [Asmussen and Foss, Theorem 1(i)–(ii)](https://arxiv.org/pdf/1709.05140v3#page=2). The busy-period family tree gives $B\overset d=Q+\sum_{j=1}^K B_j$, with $Q\sim G_*$, $K\mid Q\sim\mathrm{Poi}(\kappa Q)$, and iid copies independent of $(Q,K)$. Here $E K=\rho<1$ and $E Q<\infty$. The generation means sum to $E B=r_0=E Q/(1-\rho)$. For each $c>0$,

$$
 P(Q+cK>u)\sim \bar G_*(u/(1+c\kappa)).
$$

Indeed, split at $(1\pm\epsilon)u/(1+c\kappa)$. Below the lower cut the upper Poisson error is exponentially small, and above the upper cut the lower error is exponentially small, by stochastic monotonicity and Chernoff at those deterministic cuts. Send $\epsilon\downarrow0$. This proves their intermediate regular variation hypothesis. At $c=r_0$ one has $1+\kappa r_0=(1-\rho)^{-1}$, giving the scalar estimate.

**2. Busy-period pair.** On a natural construction, $N=1+P_\kappa(B)$ almost surely for the Poisson count of subsequent arrivals. This count is evaluated at a dependent time. For any fixed $M,\epsilon>0$,

$$
 P(|N-\kappa B|>\epsilon u)
 \le P(B>Mu)+P\left(\sup_{0\le s\le Mu}|P_\kappa(s)-\kappa s|>\epsilon u-1\right).
$$

The second term decays exponentially in $u$: sandwich counts between adjacent integer times and apply Poisson Chernoff bounds with deviation $\epsilon u/2$ at the $O_M(u)$ grid points of means $\le\kappa(Mu+1)$. Divide by $\bar G_*(u)$, take limsup, then send $M\to\infty$. This gives a zero limit. Thus $(B,N)$ and $(B,\kappa B)$ have the same tail measure relative to $\bar G_*$, namely

$$
 C\int_0^\infty \delta_{r(1,\kappa)}\nu r^{-\nu-1}dr.
$$

For example, test against a compactly supported continuous function vanishing near zero. If the scaled perturbation is at most $\epsilon$, its effect is bounded by the modulus of continuity times the probability of lying outside a fixed neighborhood of zero, which is $O(\bar G_*(u))$. This also gives $P(N>u)\sim C\kappa^\nu\bar G_*(u)$ by a threshold sandwich.

**3. Marking the jumps.** For positive services use [JLB Theorem 1, equations (9)–(10)](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=6). With zero marks use the corresponding counted or thinned construction below. In each case the coupled vector equals in law

$$
 (nx,0)+\sum_{j=1}^{L}\left(q(U_j) B_j,h(U_j) N_j\right),
 \qquad L\sim\mathrm{Poi}(\kappa T).
$$

Here the unordered locations $U_j$ are iid uniform on $(0,T)$, independent of the iid busy-period pairs and count. In particular the mark uses the **same** location for both coordinates. The factor $h$ is the length of $\{y\in[0,x]:v+y\ge U_j\}$. For one mark, boundedness of $h$ allows replacement of $N$ by $\kappa B$ by step 2. Conditioning on the uniform location and integrating the radial limit gives the double integral in the statement with prefactor $C/T$ for one mark relative to $\bar G_*$. Dominated convergence applies since $q\le n,h\le x$ and the test function vanishes near zero.

One can also check the coupling directly. Write $J(t)$ for arriving work and $R(t)=\sup_{0\le z\le t}(z-J(z))$. For initial work $b$, the reflected workload is $J(t)-t+\max(b,R(t))$. Thus the two FCFS workloads differ at each arrival by $h(R(t))$ up to record level $T$, and by zero thereafter. While a busy excursion runs, the record is constant, so all its customers have the same FCFS weight. The calendar time to drain $w$ units of initial work is $w$ plus the lengths of excursions with record below $w$. We take the right-continuous version on the record axis, including a jump at $w$ if tied. This agrees almost surely at each fixed level. Under LCFS-PR the difference of these drain times for $w_k+x$ and $w_k$ gives exactly the stated LCFS weight. On the record axis the gaps between roots are iid exponential with rate $\kappa$, independent of their iid excursion marks by the strong Markov property. A counted zero-service root is an excursion of length zero and count one. Endpoints have probability zero for fixed levels.

**4. Summation.** In any fixed norm the one-mark tail is $O(\bar G_*(u))$, also directly by the scalar tails of $B,N$. For fixed $k$, the chance of two marks exceeding $\eta u$ in norm is $O_{k,\eta}(\bar G_*(u)^2)$. For a test function vanishing on the radius-$d$ ball take $k\eta<d/2$. With at most one such mark, the test on the scaled sum differs from the sum of individual tests by at most its modulus at $k\eta$, and only when one mark is larger than $du/2$. Letting $\eta\downarrow0$ gives $k$ times the one-mark limit. A union bound at $du/k$ followed by Potter bounds gives a majorant $C_d k^{1+\nu+\epsilon}$ after normalization, also when $du/k$ is bounded by using $1/\bar G_*(u)=O(u^{\nu+\epsilon})$. Thus Poisson mixing multiplies by $\kappa T$. The deterministic shift disappears by continuity. Since $\kappa\bar G_*=\lambda\bar G$, this proves the formula. The same union bound at $Mu/k$ gives tightness at infinity after normalization as $M\to\infty$, and the positive threshold boundaries have zero radial mass, justifying the exceedance formula.

## Marginal consistency check

The FCFS coefficient relative to $\bar G(u)$ is

$$
 \lambda C\kappa^\nu\int_0^T h(s)^\nu ds
 =\lambda C(\kappa x)^\nu[v+x/(\nu+1)] .
$$

With $\kappa=\lambda$, this follows independently from (75)–(77) by the uniform multiplier's moment $E[U^\nu]=1/(\nu+1)$. At threshold $ux$ the service-tail normalization must therefore be $\bar G(u(1-\rho)/\lambda)$, with no extra $x$ in the argument. More explicitly, [JLB (75)–(77)](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=24) give

$$
 P(\mathcal E_F>ux)\sim
 \frac{\lambda}{1-\rho}\left(v+\frac{x}{\nu+1}\right)
 \bar G\left(\frac{u(1-\rho)}{\lambda}\right).
$$

Both the [journal, equation (60)](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=20) and the [preprint](https://www.eurandom.tue.nl/wp-content/uploads/2023/02/EXTERNALITIES___LCFS-2.pdf#page=21) put $ux$ in the event **and** in the argument of the service tail. By regular variation, the ratio with that printed denominator tends to $x^\nu$ times the stated constant. In the underlying [equation (82)](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=25) the outside factor $x$ in (75) means that the two terms inside parentheses are to be compared with $u$, given threshold $ux$. This correction concerns the regularly varying case only. Our derivation of the joint measure uses (9)–(10) independently of (60).
