# Linear-size inputs with both degrees capped

[Matching problem](README.md) · [All finite degrees](REGROUP.md) · [Exact checks](linear_check.py)

Let $F(d)=1-(1-1/d)^d$ and let $I(d)$ be the optimal randomized integral ratio in the [original model](PROOF.md). The following bounds use only inputs with a perfect matching, equally many vertices on each side, **both degrees at most $d$**, and a number of vertices linear in $d$.

For every randomized integral policy and all sufficiently large $d$, each row below guarantees a fixed input on which the policy's expected ratio is at most $F(d)-c/d$.

| Vertices on each side | $c$ |
| --- | --- |
| $\lfloor9d/5\rfloor$ | $0.0008$ |
| fewer than $126d$ | $0.04$ |
| fewer than $2\,000\,000d$ | $0.041823$ |

Allowing an arbitrary fixed population multiplier gives
$$
 \liminf_{d\to\infty}d(F(d)-I(d))>0.04182319.
$$

The population bounds use different fixed choices of parameters. The last display bounds a lower limit. It does not identify the optimal integral ratio or prove the existence of a limiting coefficient. These are written asymptotic results.

The key choice concerns a group slightly larger than $d$. Each arrival sees $d$ of its active labels. All labels omitted from one arrival return in the next, so a policy cannot isolate the omissions from later service. Once the group fits in a neighborhood, it can shrink as in the random triangular construction of [Karp, Vazirani and Vazirani](https://ics.uci.edu/~vazirani/KVV.pdf). [Feige, Theorem 14 and Corollary 21](https://arxiv.org/pdf/1812.11774#page=15) give the exact finite answer and the constant correction for a complete triangular instance begun with all labels free. We need a partially occupied group and account separately for the time spent above width $d$.

## A family of inputs

Fix an integer $m\ge1$, $1\le b<2$ and $2(1-1/b)<p\le1$. Put
$$
 a=mb,\qquad \tau=1-p,\qquad K=ae^\tau,\qquad
 H=\int_a^K\frac{\lceil y\rceil}{y^2}\,dy,\qquad N=\lfloor Kd\rfloor.
$$
The letters $a$ and $K$ are local to this proof. The best integral expected ratio $Q_d$ against the following distribution satisfies
$$
 F(d)-Q_d=\frac{\gamma}{d}+O_{m,b,p,\rho}(d^{-3/2}),\qquad
 2e\gamma=1-H+\frac{1+2(m-1)(1+p)}{mb}+\frac{3-2em}{K}
                -(1-1/b)^2. \tag{1}
$$

Start with $N$ active labels. Every arrival retires a distinct active neighbor, whether matched or not. Retired labels disappear from all subsequent neighborhoods.

1. **Regroup.** While the active count $A$ exceeds $ad$, partition all active labels uniformly into $\ell=\lceil A/d\rceil$ ordered rows with predetermined sizes differing by at most one. Offer each row once in order. Retire one uniform label per row independently. Use a fresh partition at each layer. This is a variation of the layered retirement method of [Azar, Cohen and Roytman, Theorem 2](https://arxiv.org/pdf/1604.01697#page=9) and the [hidden-permutation argument](SHUFFLE.md).
2. **Reuse.** At the switch, split the active labels uniformly into $m$ groups balanced in size. Process groups separately. In a group of size $n=bd+O(1)$, start with a uniform $d$-subset if $n>d$. While the group's active count $A>d$, offer the current row and retire one uniform row member. Use every active label from outside the current row in the next row, filling the remaining places by a uniform sample from the $d-1$ surviving row members.
3. **Shrink.** When $A\le d$, offer the entire active group, retiring one uniform label after each arrival, until $\lfloor\rho d\rfloor$ labels remain. Finish with one singleton arrival per remaining label. Fix
$$
 1+\log b-p<\rho<be^{-p}.
$$
The interval exists and lies in $[0,1]$ because $\log b\le2(1-1/b)<p$ for $1\le b<2$, and $1+t<e^t$ for $t=\log b-p<0$.
4. **Enforce the degree cap.** Sample the complete schedule in advance. If any offline degree would exceed $d$, use a fixed all-singleton input of the same size instead. Below we show this happens with exponentially small probability.

Fix the order of row and group sizes in advance. Process groups in index order and list singleton labels in increasing order. Use independent fresh randomness for each indicated conditional draw. In step 4 the replacement has one singleton per distinct label. For the martingale analysis expose the original draws progressively, without exposing the replacement decision.

The schedule uses no decisions or private coins. Its retirements certify exactly $N$ arrivals and a perfect matching, also on the replacement input. The algorithm sees its ordinary prefix, without information about future permutations, retirements or future individual degrees. The degree bounds and horizon may be known.

For the analysis before step 4 it suffices to consider greedy policies. A policy can simulate any given policy and use its choice when still free, making an arbitrary available match otherwise. Inductively its used set contains the simulated used set. All greedy policies give the same expected size. Indeed each disjoint row serves one if possible, and subsequent uniform retirement sees just the post-service count. After regrouping the free counts are distributed according to the aggregate count. During reuse the omitted labels all return, while the current row is treated uniformly after service, so the two free counts in the group and the row suffice. Shrinking requires only the group count. These facts hold conditional on earlier history, including persistent policy state, since the relevant future random choices are fresh. They concern only the input before replacement. Altering an event of probability $\eta$ changes the expected ratio for each fixed policy, and hence its supremum, by at most $\eta$. A policy defined only on valid inputs can be extended to other histories by skipping from the first prefix with no valid completion.

## Loss within a group

Let $x_0$ be the initial free fraction in a group of size $n$. Write
$$
 V(x)=x(1-x),\qquad
 \psi(x)=\tfrac12(x^2+x+2)e^{-x}-1,\qquad
 G(A,k)=Ae^{-k/A}+\psi(k/A).
$$
For all $x_0$ in a sufficiently small fixed neighborhood of $p$, the expected number of missed arrivals in this group is
$$
 G(n,nx_0)-\frac{b e^{-x_0}}2(1-1/b)^2+O(d^{-1/2}). \tag{2}
$$
All constants may depend on the fixed parameters and $\rho$. Keep $n$ exact in $G$. In particular, an $O(1)$ change in the starting population cannot be dropped from the leading term.

### Service and fluctuation bounds

During reuse, $nx_0\ge2(n-d)$ for all sufficiently large $d$. After $i<n-d$ arrivals at least $nx_0-2i-(n-i-d)\ge n-d-i>0$ current row members are free. Thus every reuse arrival is served.

At active count $A$ let $x=k/A$ and $f$ be the group and row free fractions. Set $B=f-x$, $y=A/d$, $\delta=1/d-1/A$, $h=A-1-d$. Primes indicate the next state. Conditional on the past and the current row, the number $Z$ of free retirements is Bernoulli with parameter $f-1/d$, and $x'=(Ax-1-Z)/(A-1)$. Let $W$ be the number of free labels among the $h$ current-row survivors omitted next. A uniform permutation after service can select the retiree followed by those $h$ labels. Thus $\mathbb E_i W=h(f-1/d)$, $B'=(hx'-W)/d$, and
$$
 \mathbb E_i x'=x-\frac1A-\frac{B-\delta}{A-1},\qquad
 \mathbb E_i B'=-r(B-\delta),\quad
 r=\frac{A(A-1-d)}{d(A-1)}=y-1-\frac1{A-1}. \tag{3}
$$

Here $0\le r\le r_*<1$ for some fixed $r_*$ since $b<2$. The initial $B$ is centered with mean absolute value $O(d^{-1/2})$. The innovation $B'-\mathbb E_i B'$ has the same order in conditional mean absolute value. Indeed $W$ is a sample count without replacement, of variance $O(d)$, and the fluctuation of $x'$ is at most $1/(A-1)$. The contraction in (3) gives $\mathbb E|B|=O(d^{-1/2})$ uniformly. For any fixed positive tolerance, the probability that any $|B|$ exceeds it is exponentially small. To see this, bound the initial deviation and every innovation by a smaller fixed tolerance times $1-r_*$. Sampling without replacement has exponential tails at every fixed positive fraction of $d$, by exposing the sample and applying Azuma to conditional expected counts, whose successive differences are at most one. Apply a union bound and (3), using $\delta=O(1/d)$.

Summing (3), with centered increments for $x$ bounded by $O(1/d)$, gives
$$
 \mathbb E|x-x_0+\log(n/A)|=O(d^{-1/2}).
$$
Indeed the centered sum has variance $O(1/d)$ by orthogonality and the expected absolute drift error is $O(d^{-1/2})$. For any fixed positive tolerance the same approximation holds with exponentially small exception probability by Azuma and the uniform control of $B$. During shrinking the conditional mean decrement is exactly $1/A$ until the free count hits zero. Stop the centered increments there and apply the same tail bound. Put $s=\lfloor\rho d\rfloor$ and write $x_s=k_s/s$ at that width. On $k_s>0$ all decrements up to that width were active, so for any fixed $\epsilon>0$ the stopped estimate gives
$$
 \Pr\{k_s>0,\ |x_s-x_0+\log(n/s)|>\epsilon\}\le C_\epsilon e^{-c_\epsilon d}.
$$
This is a joint probability. Since $x_0-\log(b/\rho)$ is strictly negative for $x_0$ sufficiently close to $p$, one can choose a fixed tolerance smaller than the separation from zero. Thus the group runs out of free labels before the singleton finish with exponentially high probability. When $b=1$, the switch groups have size at most $d$ and the argument starts directly with shrinking.

### A corrected potential

At a full-row step with $k>0$, the free retirement probability is $q=x-1/A$ and the next fraction is $q+(q-Z)/(A-1)$. Taylor expansion with bounded third derivatives gives
$$
 \mathbb E_i[(A-1)e^{-x'}]=Ae^{-x}+\frac{e^{-x}(V(x)-1)}{2A}+O(A^{-2}),
 \qquad
 \mathbb E_i\psi(x')=\psi(x)-\frac{\psi'(x)}A+O(A^{-2}).
$$
Since $\psi'(x)=e^{-x}(V(x)-1)/2$, the one-step drift of $G$ is $O(A^{-2})$. Stop when the group has no free labels or reaches the singleton finish. At zero free labels $G(A,0)=A$ is exactly the remaining loss. The exceptional finish with free labels contributes at most $O(d)$ times an exponentially small probability to the expectation. All widths in the expansion are at least $\lfloor\rho d\rfloor$, so the cumulative error in shrinking is $O(d^{-1})$.

In a reuse step the retirement probability differs from $q$ by $B-\delta$. The successor $G$ for $Z=1$ exceeds that for $Z=0$ by $e^{-x}+O(d^{-1})$, by the mean value theorem. Before each such step $k\ge2(A-d)\ge2$, so both arguments are in range. This gives
$$
 \mathbb E_i(G'-G)=e^{-x}(B-\delta)+O(d^{-2}+|B|/d).
$$
Use $G+e^{-x}B/y$ during reuse. Freezing $e^{-x'}/y'$ at its current value in the next correction costs $O(\mathbb E_i|B'|/d)$. The remaining main terms use (3) and
$$
 B-\delta-\frac{r(B-\delta)+B}{y}
 =-\frac{\delta}{y}+\frac{B-\delta}{y(A-1)} .
$$
The initial correction has mean zero and the last is exactly zero. All accumulated error terms are $O(d^{-1/2})$ in expectation. Replacing $e^{-x}$ by $e^{-x_0}n/A$ in the main term costs the same order after summation. Its sum is
$$
 -b e^{-x_0}\int_1^b\frac{y-1}{y^3}\,dy+O(d^{-1})
 =-\frac{b e^{-x_0}}2(1-1/b)^2+O(d^{-1}),
$$
proving (2).

## The cost of regrouping

Write $A_t$ for the population before layer $t$, with $A_0=N$ and $A_T=ad+O(1)$ at the switch. Let $\ell_t=\lceil A_t/d\rceil$, $u_t=\ell_t/A_t$ and $p_t=1-\sum_{j<t}u_j$. All $O$-constants below permit fixed $m,b,p$. We have $T=O(d)$, $\ell_t=O(1)$, and $u_t=O(d^{-1})$. Using $A_{t+1}=A_t(1-u_t)$ gives
$$
 p_t=1-\log(N/A_t)+O(d^{-1}),\qquad
 p_T=p+O(d^{-1}),\qquad T\le d\tau+O(1)
$$
since $u_t\ge1/d$.

Let $X_t$ be the free fraction before the fresh partition. Condition on the past with $x=X_t\ge p/4$, and abbreviate $A=A_t$, $\ell=\ell_t$, $u=u_t$. Each width $w_i$ is at least a fixed positive multiple of $d$. The chance of a row without a free label is at most $(1-x)^{w_i}$, exponentially small. Before accounting for service, the $\ell$ retirees are a uniform subset, so their free count has conditional mean $\ell x$ and variance $\ell V(x)(A-\ell)/(A-1)$. Service reduces this free count in expectation by $\sum_i1/w_i$ up to exponentially small error, and the chance of any change is at most that sum. Each layer depletes at most $2\ell$ free labels, so the variance of total depletion differs from the pre-service retirement variance by $O(d^{-1})$. Since the widths differ from $A/\ell$ by at most one with zero sum of deviations, $\sum_i1/w_i=\ell^2/A+O(d^{-3})$. Consequently
$$
 \mathbb E_t X_{t+1}=x-\frac{\ell-\sum_i1/w_i}{A-\ell}+O(e^{-c d})
 =x-u+O(d^{-4}),\qquad
 \operatorname{Var}_t X_{t+1}=\frac{\ell V(x)}{A^2}+O(d^{-3}). \tag{4}
$$

Stop $X_t-p_t$ the first time $X_t<p/4$. By (4) the stopped process has predictable drift of total absolute size $O(d^{-3})$ and centered increments bounded by $C/d$. Azuma gives exponential tails for deviations by any fixed positive amount. Since $p_t\ge p/2$ for large $d$, the stopping probability is exponentially small. Boundedness then gives $\mathbb E|X_t-p_t|=O(d^{-1/2})$ by the centered sum's variance and makes the expected number of missed arrivals in this phase exponentially small.

Apply Taylor expansion to $G$ as in the shrinking step. With $G_t=G(A_t,A_t X_t)$, the conditional drift in the dense region is
$$
 \mathbb E_t(G_{t+1}-G_t)
 =\frac{e^{-x}}{2A}(-\ell^2+\ell V(x))-\frac{\ell}A\psi'(x)+O(d^{-2})
 =-\frac{e^{-x}\ell(\ell-1)}{2A}+O(d^{-2}).
$$
Here $|X_{t+1}-X_t|=O(d^{-1})$ controls the cubics. In expectation, replacing $e^{-x}$ by $N/(eA)$ costs $O(d^{-3/2})$ in each drift. Summing along $y_t=A_t/d$ with mesh $y_t-y_{t+1}=\ell_t/d$ yields
$$
 \mathbb E G_T=\frac Ne+\psi(1)-\frac K{2e}\int_a^K
       \frac{\lceil y\rceil-1}{y^2}\,dy+O(d^{-1/2}).
$$
The Riemann-sum error is $O(1/d)$ because the integrand has finitely many jumps and bounded derivative between them. The rounded endpoints change the integral by $O(1/d)$.

At the final partition, conditional on $x=X_T$ and $A=A_T$, each group of size $n_i$ has free fraction $Y_i$ of mean $x$ and variance $V(x)(A-n_i)/(n_i(A-1))$. The third absolute moment about $x$ is $O(d^{-3/2})$ by the same sampling tail bound as above. The expected sum of the group potentials differs from $\mathbb E G_T$ by
$$
 (m-1)R(p)+O(d^{-1/2}),\qquad
 R(x)=\psi(x)+\tfrac12e^{-x}V(x)=(1+x)e^{-x}-1 .
$$
Indeed the sum of the variances weighted by $n_i$ is $(m-1)A V(x)/(A-1)$. Expand each exponential about $x$ and use $\mathbb E|X_T-p|=O(d^{-1/2})$. For $m=1$ there is no split cost.

All $Y_i$ are in the neighborhood required by (2) except with exponentially small probability. Nothing in the sampling rule depends on this event. The group loss and potential are bounded by $O(d)$ even there. Summing (2) now gives total expected loss before enforcing the cap
$$
 \frac Ne+\psi(1)-\frac K{2e}(H-1/a+1/K)
   +(m-1)R(p)-\frac{mb e^{-p}}2(1-1/b)^2+O(d^{-1/2}).
 \tag{5}
$$
When $p=1$ the first phase is empty and the formula holds directly.

## Why the degree cap is harmless

During regrouping each label appears at most $T\le(1-p)d+O(1)$ times. The shrinking and singleton part adds at most $(1-\rho)d+O(1)$. For every fixed $\epsilon>0$ the probability that a given label makes more than $d(\log b+\epsilon)$ reuse visits is exponentially small.

For a given label let $I_i$ indicate membership in the current row at reuse step $i$. An omitted label always returns next. A present label, conditional on surviving, is omitted next with probability $c_i=(A-1-d)/(d-1)$, where $A=n-i$. Extend the indicator chain beyond retirement using independent draws with these same transition probabilities, including a fresh transition at the retirement step. Thus the actual visit count is bounded above by the sum on an extended chain with
$$
 \mathbb E_i I_{i+1}=1-c_i I_i .
$$
Put $w_i=1/(1+c_i)=(d-1)/(A-2)$ and $\eta_{i+1}=I_{i+1}-1+c_i I_i$. Then
$$
 I_i-w_i=w_i(I_i-I_{i+1})+w_i\eta_{i+1}.
$$
The first sum on the right is bounded by two by telescoping with increasing weights in $[0,1]$. The second sum has centered increments of magnitude at most one. Apply Azuma and use $\sum_i w_i=d\log b+O(1)$. For $n\le d$ the visit count is zero.

The total degree coefficient is at most $1-p+\log b+1-\rho<1$ with fixed slack. A union bound over $N=O(d)$ labels proves the claim for the replacement probability. In particular the replacement costs $o(d^{-3/2})$ in ratio. Using a replacement on the sampled schedule avoids any assumption about how the conditional policy law would behave after restricting the input distribution.

## Constants

Subtract $N(1-1/d)^d=N/e-K/(2e)+O(d^{-1})$ from (5) and divide by $N$. Since $\psi(1)=2/e-1$ and $mb e^{-p}=K/e$, this gives (1). Averaging provides for every randomized policy a fixed input where its expected ratio is at most $Q_d$. The common ceiling survives taking the supremum.

For $m=p=1$ the first phase is empty and
$$
 \gamma=\frac{6-2e-1/b}{2eb}.
$$
Every fixed $1/(6-2e)<b<2$ gives a positive coefficient. At $b=9/5$ it exceeds $0.0008053$.

For fixed $b,p$ let $m$ grow **after** taking $d\to\infty$ at each fixed $m$. We have $0\le H-\tau\le1/a-1/K$. With $z=1/b$ the coefficients in (1) therefore tend to
$$
 g(p,z)=\frac{p-2z(e^p-1-p)-(1-z)^2}{2e}.
$$
Taking $p=449/1000$ and $z=88226/100000$ satisfies the hypotheses and gives $g(p,z)>0.04182319$. The liminf is at least every fixed-$m$ coefficient and hence at least $g(p,z)$. This argument needs no error estimate uniform in $m$.

For explicit populations the same upper bound on $H-\tau$ gives
$$
 \gamma\ge g(p,z)+\frac{z[4e^{p-1}-2(1+p)]}{2em}.
$$
At $m=64$ this gives $\gamma>0.04032$ and $K<126$. At $m=10^6$ it gives $\gamma>0.04182310$ and $K<2\,000\,000$. In each row of the table the stated $c$ is strictly below the corresponding coefficient, which absorbs the remainder in (1) for sufficiently large $d$.

For the decimal inequalities use
$$
 L(t)=\sum_{j=0}^{18}t^j/j!,\qquad
 L(t)\le e^t\le U(t)=L(t)+\frac{t^{19}}{19!(1-t/20)}
 \quad (0\le t\le1).
$$
In $g$ use $U(p)$ in the numerator and $U(1)$ in the denominator. For the negative correction use $4/U(1-p)$ and denominator $2L(1)m$. The [rational checks](linear_check.py) also compare the finite transition laws with direct enumeration. Their numerical examples of reuse omit the singleton finish and the cap replacement, so they test the underlying transitions only.
