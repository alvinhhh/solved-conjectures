# Extreme delays caused by one extra arrival in an M/G/1 queue

How much extra waiting time does one customer impose on everybody else? At a fixed service time and a fixed initial state, a single large future busy period can make two different service policies incur extreme costs together. At a stationary arrival the backlog and the tagged service supply two more mechanisms, with a change in the leading term at service-tail exponent two.

These results address the two questions on p. 258 of Royi Jacobovic, Nikki Levering and Onno Boxma, [*Externalities in the M/G/1 queue: LCFS-PR versus FCFS*](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf), Queueing Systems **104** (2023), 239–267, DOI 10.1007/s11134-023-09878-8, [§§6.1.3–6.1.4](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=21), abbreviated JLB.

Use a Poisson input of rate $\lambda>0$ and independent nonnegative iid service times with generic value $X$, law $G$, finite mean and $\rho=\lambda E X<1$. Assume $\bar G(u)=P(X>u)$ varies regularly with index $-\nu$. Here $\nu\ge1$. Write $\mathcal E_L,\mathcal E_F$ for the total incremental delays under preemptive-resume last-come-first-served and first-come-first-served, using the same input. The formulas below count all arrivals. The proofs also specify how to count only positive marks when $P(X=0)>0$.

## Results

1. **Fixed initial state, fixed added service.** The answer to §6.1.3 is affirmative for every positive added service. The [joint theorem](joint.md) gives the entire limiting measure and all simultaneous exceedance constants. The duration and number served in one busy period have a common limiting ray of slope $\lambda$. Its image depends on the location of the busy period. Some locations contribute only to the FCFS tail. At zero added service both costs vanish.
2. **Stationary FCFS.** The conjecture in §6.1.4 holds. Let $H(u)$ be the stationary workload tail and $m=\lambda/(1-\rho)$. With an independent tagged service $X\sim G$, the [stationary theorem](stationary.md) gives, for every $\nu>1$,

   $$
      P(\mathcal E_F>u)\sim
        m^{\nu-1} E[X^{\nu-1}] H(u)+\bar G(\sqrt{2u/m}).
   $$

   In the conjectured range $1<\nu<2$ the first term dominates, so the index is $1-\nu$. For $\nu>2$ the second dominates. At $\nu=2$ both slowly varying factors matter. For integrable $\nu=1$ the answer is $P(X>0)H(u)$ to first order.
3. **Simultaneous costs for a random list.** The [random-state theorem](stationary-joint.md) computes the joint exceedance probability to first order on the smaller scale $\bar G(u)$, even though FCFS alone has a heavier tail in stationarity. It applies to the stationary LCFS-PR initial list and more generally to every independent initial list whose count has a finite moment of some order $p>\nu$. The [stationary series](stationary-joint.md#evaluating-the-stationary-coefficient) needs only convolutions of the equilibrium residual law.

For $n$ fixed initial jobs, the [proof for a random list](stationary-joint.md#proof-of-1) also gives $\mathcal E_L(x)/x\to n/(1-\rho)$ almost surely as $x\to\infty$. In [JLB (45)](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=17) the factor $n$ is missing. Equations (48)–(49) there give the limit $1/(1-\rho)$ for **each** job, and the externality is their sum. The same argument sharpens their FCFS bounds (46) to $\mathcal E_F(x)/x^2\to\lambda/[2(1-\rho)]$ for ordinary customer counts.

The [marginal calculation](joint.md#marginal-consistency-check) also corrects the scale in JLB (60) under regular variation. Keeping the event at $ux$ requires removing an extra $x$ in the service-tail argument.

## Sources and scope

The input coupling and compound Poisson representations are from [JLB, Theorem 1, (9)–(10)](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=6). Their [Theorems 3 and 4](https://pure.tue.nl/ws/portalfiles/portal/307934874/s11134-023-09878-8.pdf#page=20) give fixed-state marginal results, including the LCFS overlap multiplicities. In §§6.1.3–6.1.4 they propose studying the busy-period pair, anticipate workload dominance in the conjectured range and identify the stationary LCFS tail order. The [two-job example](stationary-joint.md#two-initial-jobs) explains why equal marginal delay laws do not imply identical delays on a common input.

The scalar busy-period theorem is classical. [Denisov and Shneer, Theorem 2.1 and Proposition 2.3](https://www.eurandom.tue.nl/reports/2007/001-report.pdf#page=3) study duration and count tails using the joint law. We use [Asmussen and Foss, Theorem 1](https://arxiv.org/pdf/1709.05140v3#page=2) to cover the integrable index-one endpoint without a density assumption. A uniform bound for the Poisson fluctuation then gives the busy-period pair. The proofs use standard regular variation, including Potter bounds and Karamata's integral theorem, and identify where the queueing variables are dependent.

The [2024 Levering thesis, Chapter 7, Remarks 7.6.5–7.6.6](https://pure.uva.nl/ws/files/152002316/Chapter_7.pdf#page=18) restates both questions. [Jacobovic and Mandjes, Corollary 2 and §3.3](https://arxiv.org/pdf/2207.02599#page=12) give the FCFS integrated compound Poisson representation and its split into a linear term and a fresh increment. Their [§7.1](https://arxiv.org/pdf/2207.02599#page=24) allows random initial workload. The [stationary proof](stationary.md) uses the same random tagged service in both terms.

For $\nu>1$, [Robert and Segers, Theorem 3.2](https://arxiv.org/pdf/math/0703022#page=8) also gives the sampling step for the workload. Bound $S(V)$ between sums of unit increments up to $\lfloor V\rfloor$ and $\lceil V\rceil$. Both counts have tail asymptotic to $H$, and $S(1)$ has a finite moment of order $\max(1,\nu-1)<r<\nu$. For finite mean counts, Markov's inequality gives (3.10). For infinite mean counts, truncated Karamata gives (3.11) with $q=1$ if $\nu-1<1$. At $\nu-1=1$ the truncated mean is slowly varying, so any $1<q<r$ works. The product step uses [Breiman's lemma](https://pure.tue.nl/ws/portalfiles/portal/2201801/601322.pdf#page=2). The integrated term and joint exceedances with the shared service require separate estimates.

For a fixed list, the passage from a jump measure to the law of a compound Poisson sum is a special case of [Hult and Lindskog, Proposition 3.1](https://doi.org/10.1239/aap/1143936144). After identifying the busy-period ray, there is also a process-level route via their [Theorem 3.4](https://arxiv.org/pdf/math/0703802#page=11). For a nonempty list and positive added service, take time interval length $T$ as one time unit, and deterministic left-continuous integrands $(q(Tt),h(Tt))$. Both are bounded, predictable and have positive suprema. The theorem's uniform jump time then gives the common location of the two costs. The elementary proof in [the joint theorem](joint.md) includes the empty list separately.

These applications use established transfer and sampling results. The source questions concern the fixed-state vector and the stationary FCFS exponent. The two-term extension, random-list comparison and scaling correction are given together with them. No separate priority claim is made for the scalar ingredients or for the elementary Poisson comparison.

## Exact examples

With service survival $\min(1,(s/u)^\nu)$ on $u>0$, the following checks use rational arithmetic.

* For $s=1,\nu=3/2,\lambda=1/6$, the stationary tail is asymptotic to $1/\sqrt{3u}$.
* For $s=1/4,\nu=2,\lambda=1$, the two stationary contributions are $1/(8u)$ and $1/(16u)$. For a fixed initial job with remaining service 1 and fixed added service 2, the LCFS, FCFS and simultaneous coefficients at equal thresholds, relative to $\bar G(u)$, are $16,160/3,32/3$. At threshold $ux$ the corrected ratio in (60) is $10/3$, and the printed normalization yields $40/3$.
* With that second service law, two initial jobs of remaining service 1 each and a random tagged service, the LCFS coefficient is $25$ and the simultaneous coefficient is $115/6$. The calculation is in the [random-state example](stationary-joint.md#two-initial-jobs).

The [checker](check.py) verifies the displayed constants. Its [output](results.md) records the values. The second [checker](traces.py) compares calendar-time queues and record sums on 10,240 traces, checks 1,488 overlap integrals and tests the stationary series before geometric averaging on 36 finite examples. The [verifier](verify.py) compares both outputs byte for byte, including the [trace results](traces.md). See the [commands](README.md#verification). The limiting arguments are proved in the text.
