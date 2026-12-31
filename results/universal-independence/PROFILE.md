# Sharp upper bound for a prescribed marginal profile

Write $s=\lceil t/2\rceil$, $t\ge2$, $\Lambda=n^{1/(s+1)}$,
$\varepsilon=\Lambda^{-s}$ and $c=s!/(2s)!$. Suppose the empirical law of
$p_i/\varepsilon$ converges to $\sum_b \rho_b\delta_{a_b}$, with finitely many
distinct $0<a_b<\infty$ and positive masses. Put $r_b=\rho_b a_b$.
Then the universal guarantee satisfies
$$
 \beta_t(p)\ \le\ 1-e^{-1}+\varepsilon e^{-1} F+o(\varepsilon),\qquad
 F=\min_{\theta\in\Delta}\left\{\frac12\sum_b a_b\theta_b
       +c\left(\sum_b\frac{\theta_b^2}{r_b}\right)^s\right\}.
 \tag{1}
$$
The upper proof uses moments only through order $\max(2,2s-1)$. Its key step is to keep the exact logarithm of the sampling
fraction in a single linear statistic. The correction for sampling without
replacement then has order $\varepsilon$ and can be evaluated using two moments.

## Fixed bins and the stopped test

We prove a slightly more general bound. Use finitely many disjoint bins of
sizes $N_b\sim\rho_b n$, with bin means $u_b=\sum_{i\in b}p_i/N_b\sim
\varepsilon a_b$. Assume $|\delta_i|=|p_i/u_b-1|\le1/2$ there and set
$D_b=N_b^{-1}\sum_{i\in b}\delta_i^2$. Ignore all other coordinates.
For a fixed member $\theta$ of the bin probability simplex $\Delta$, omit zero entries. Write $T$ for the tested random set and set
$$
 m_b=\theta_b/u_b,\qquad \lambda_b=N_b u_b\sim r_b\Lambda,
 \qquad L_b=|T\cap b|.
$$
In the estimates below the bins and $\theta$ are fixed as $n$ grows.
For any admissible $Q$ we will obtain
$$
 \inf_f\frac{\mathbb E_Q f}{f^+(p)}
 \le 1-\mathbb E_Q\prod_b h_{m_b}(L_b)
       + C\sum_b\theta_b u_b D_b +o(\varepsilon),
 \tag{2}
$$
where $C$ is absolute, $h_k(L)=\binom{N-L}{k}/\binom Nk$ in its own bin
and $h$ is interpolated linearly in $k$. All little-oh bounds are uniform
in $Q$. For (1) take shrinking neighborhoods of the atoms sufficiently
slowly that the required proportions converge. Then every $D_b=o(1)$.
For exactly constant bins the stopping lengths below are deterministic.

In each active bin use a separate uniform random permutation. Suppress the bin index.
Since $m\to\infty$ and $m/N\to0$, for large $n$ the conditional marginals
$p_i/\theta_b=(1+\delta_i)/m$ are valid. Take a prefix $A$
ending at the first $K$ with $\sum_{i\in A}(1+\delta_i)\ge m-3$, put
$r=m-\sum_{i\in A}(1+\delta_i)\in[3/2,3]$, $w=r/(N-m+r)$, and define
$$
 f_b(T)=\min(1,|T\cap A|+w|(T\cap b)\setminus A|),\qquad
 f(T)=1-\prod_b(1-f_b(T)).
$$
Each gain in $f$ is the corresponding bin gain multiplied by the other
nonnegative, nonincreasing deficits. Thus $f$ is monotone submodular, takes
values in $[0,1]$ and vanishes at the empty set.

For every choice of prefixes, select one bin with probabilities $\theta_b$.
Conditional on this choice take each singleton $i\in A$ with probability
$p_i/\theta_b$, and on the remaining probability $r/m$ take a subset of the
complement in the bin with inclusion probabilities $(1+\delta_i)/r\le1$.
These sum to $(N-m+r)/r=1/w$, so a uniform translate of the integer lattice on
consecutive intervals of these lengths gives at least $\lfloor1/w\rfloor$
points. More explicitly, lay out these half-open intervals end to end and take
the items whose intervals contain a point of $\mathbb Z+U$ for a common
$U$ uniform on $[0,1)$. Each inclusion probability equals the interval length.
Other active bins are empty. Extend independently on ignored bits.
The marginals are $p$ and $f^+(p)\ge 1-\sum_b\theta_b(r_b'/m_b)w_b'=
1-o(\varepsilon)$, with primes denoting the realized residuals and tail weights. Indeed each residual cost is $O(1/(m_bN_b))$.

Here are details of the error in (2) for bins of nonvanishing relative width.
For $B=T\cap b$, $L\le N/2$, use the restricted permutation of the bin
minus $B$. Here $K,r,w$ are computed on that restricted permutation with the same $m,N$, with expectation $\mathbb E_0$. Counting ordered prefixes gives
$$
 d_b(T):=\mathbb E_\pi(1-f_b(T))=\mathbb E_0[h_K(L)(1-wL)_+].
$$
Since $m/2\le K\le2m$ for large $n$, replacing $w$ by $r/(N-K)$ after dropping the
positive part costs at most $C mL/N^2$. Use $\Delta h_K=-h_K L/(N-K)$
and $0\le\Delta^2 h_j=h_j L(L-1)/[(N-j)(N-j-1)]\le C L^2/N^2$
near $K$. The tangent extrapolation $h_K+r\Delta h_K$ differs from
$h_{K+r}$ by at most $C L^2/N^2$. Now $K+r=m-S_K$, where
$S_j=\sum_{\ell\le j}\delta_{\pi_\ell}$. Convexity at $m$, with slope of
magnitude at most $2L/N$, yields
$$
 (h_m(L)-d_b(T))_+\le
 C\left(\frac{mL+L^2}{N^2}+\frac L N|\mathbb E_0 S_K|\right).
 \tag{3}
$$
For $L>N/2$ the left side is at most $2^{-\lfloor m\rfloor}$.

Put $U=\sum_{i\in B}\delta_i$, $b'=N-L$.
The process $(U+S_j)/(b'-j)$ is a martingale up to $\lfloor 2m\rfloor$
because the next deviation has mean $-(U+S_j)/(b'-j)$. Its increments
are bounded by $C/N$. Thus $X=(U+S_K)/(b'-K)-U/b'$ has mean zero and
second moment $O(m/N^2)$. From $S_K=(b'-K)X-KU/b'$ and
$K=m-S_K-r$ we have
$$
 \mathbb E_0 S_K^2\le C(m+(mU/N)^2),\qquad
 |\mathbb E_0 S_K|\le C\left(\frac{m|U|}{N}
                       +\frac{m+(mU/N)^2+1}{N}\right).
$$
Indeed $\mathbb E_0[KX]=-\mathbb E_0[(S_K+r)X]$, so Cauchy–Schwarz gives
the second bound. Since $|U|\le N$ and $m/N=o(1)$, this simplifies to
$C(m|U|/N+m/N)$. Pairwise independence gives
$$
 \mathbb E_Q L^2\le\lambda^2+\lambda,\quad
 \mathbb E_Q U=\lambda D,\quad
 \operatorname{Var}_Q U\le\lambda.
$$
In particular $\mathbb E_Q[L|U|]\le\lambda^2D+O(\lambda^{3/2})$.
Averaging (3) gives at most $C\theta u D+o(\varepsilon)$ since
$m\lambda^2/N^2=\theta u$. The product loss is bounded by the sum of
the positive losses, and independent prefixes give mean deficit $\prod_b d_b(T)$.
Choose a realization at least as good in expected deficit and use the
comparison law. This proves (2).

## One projection controls all bin counts

Interpolate by independently rounding $m_b$ to adjacent integers $k_b$ with
mean $m_b$. First fix any rounding. Write
$$
 q_b=k_b/N_b,\qquad \gamma_b=-\log(1-q_b),\qquad
 Y=\sum_b\gamma_b L_b,\qquad V=\sum_b\theta_b^2/r_b .
$$
We claim, uniformly over $Q$,
$$
 \mathbb E_Q\prod_b h_{k_b}(L_b)
 =\mathbb E_Q e^{-Y}-\frac{e^{-1}}2\sum_b k_b u_b^2+o(\varepsilon).
 \tag{4}
$$
Indeed $h_k(L)\le (1-q)^L$. For $L\le N/2$ the ratio is exactly
$$
 \frac{h_k(L)}{(1-q)^L}
   =\prod_{j=0}^{L-1}\left(1-\frac{k j}{(N-k)(N-j)}\right).
$$
Its loss from one is bounded by $C k L^2/N^2$, also for $L>N/2$
by the trivial bound one. For $L/\lambda\to1$, summing the factors'
losses gives $(1+o(1))k L(L-1)/(2N^2)$, with an error in passing from
the sum to the product loss at most the square of the sum. Consequently
on $L_b/\lambda_b\to1$ in every bin the joint difference
$e^{-Y}-\prod_b h_{k_b}(L_b)$ divided by $\varepsilon$ tends to
$e^{-1}\sum_b\theta_b a_b/2$, since $Y\to1$ there.
This convergence holds in probability under any sequence of $Q$.
The scaled difference is bounded by $C'\sum_b(L_b/\lambda_b)^2$.
Each summand converges to one in $L^1$ by
$\mathbb E_Q(L_b/\lambda_b-1)^2\le1/\lambda_b$ and Cauchy–Schwarz.
This proves (4), including uniformity, without a higher tail moment.

Let $\mathbb E_*$ denote independent bits of the same means, and put
$\mu=\mathbb E_*Y$, $\sigma^2=\operatorname{Var}_*Y$.
Since $\gamma_b\sim\theta_b/\lambda_b$,
$$
 \mu\to1,\qquad \sigma^2\sim V/\Lambda,\qquad
 X_*=(Y-\mu)/\sigma\ \text{under the product law}
$$
has moments converging to the standard Gaussian's in every fixed order.
Indeed for $j\ge3$ the $j$th cumulant of $Y$ is
$O_j(\sum_b\lambda_b\gamma_b^j)=O(\Lambda^{1-j})$ by the Bernoulli
cumulant formula. The independent exponential is particularly simple:
$$
 \mathbb E_* e^{-Y}
 =\prod_b\prod_{i\in b}(1-q_b p_i)
 =\exp\left(-\sum_b k_b u_b+O(\varepsilon/\Lambda)\right).
 \tag{5}
$$
Here $\sum_{b,i\in b}(q_b p_i)^2=O(\varepsilon/\Lambda)$.
Replacing $\gamma_b$ by $q_b$ in the projection would lose this cancellation.

Take the Hermite interpolant $P$ of $e^{-y}$ matching values and first
derivatives at $y_j=\mu+\sigma z_j$, where $z_j$ are the $s$ roots of the
monic probabilists' $\mathrm{He}_s$. All nodes are positive eventually.
For **every real $y\ge0$**, the repeated-node remainder gives
$$
 0\le e^{-y}-P(y)
 \le \frac{e^{-\min(y,\min_j y_j)}}{(2s)!}
       \sigma^{2s}\mathrm{He}_s((y-\mu)/\sigma)^2 .
$$
The sign follows from the positive derivative of order $2s$ and the squared
node product. Under the product law the exponential factor tends to $e^{-1}$
in $L^2$ by boundedness, and the squared Hermite polynomial has bounded
second moment and mean tending to $s!$. Since $P$ has degree at most $2s-1$,
$\mathbb E_Q P(Y)=\mathbb E_* P(Y)$ by expansion into bit monomials. Thus
$$
 \mathbb E_Q e^{-Y}\ge\mathbb E_*e^{-Y}-e^{-1}c\,\varepsilon V^s+o(\varepsilon).
 \tag{6}
$$
This uses no moment of order $2s$ under $Q$.

Average (4)–(6) over the roundings. The exponent's linear term
$\sum_b k_bu_b$ differs from one by $O(\varepsilon)$ with mean difference
zero, and $\mathbb E_k\sum_b k_bu_b^2=\sum_b\theta_b u_b$. Therefore
$$
 \mathbb E_Q\prod_b h_{m_b}(L_b)\ge
 e^{-1}\left[1-\varepsilon\left(\frac12\sum_b\theta_b a_b+c V^s\right)\right]
 +o(\varepsilon).
$$
Together with (2) this proves (1) by choosing any fixed minimizing $\theta$.

## Optimizer and extension to weak limits

More generally suppose the empirical measures converge weakly on $[0,\infty]$
to $\nu$ with positive mass in $(0,\infty)$. Set $dR(a)=a\,d\nu(a)$ on
the open interval. The same upper bound holds with
$$
 F=\inf_{g\ge0,\ \int g\,dR=1}
 \left\{\frac12\int a g\,dR+c\left(\int g^2\,dR\right)^s\right\}.
$$
In the atomic case $\theta_b=r_b g(a_b)$. Define
$I_j(d)=\int(d-a)_+^j\,dR$ for $j=1,2$. There is a unique $d$ with
$I_1>0$ satisfying
$$
 I_1=4sc\,V^{s-1},\qquad V=I_2/I_1^2 .
$$
Indeed $I_1$ increases strictly from zero to infinity after the lower
support edge. The continuous ratio $V$ is nonincreasing there by
$I_1^2\le R((0,d))I_2$ and differentiation almost everywhere on compact
subintervals, and stays bounded below by a positive constant near the edge.
Then
$$
 g_*=\frac{(d-a)_+}{I_1},\qquad
 w_*=\frac{(d-a)_+}{\sqrt{I_2}},\qquad
 F=\frac d2-(2s-1)cV^s .
$$
To see the saddle property, $\int w_*^2\,dR=1$ and $\int w_*g_*\,dR=\sqrt V$.
For any competitor the power $c(\int w_*g\,dR)^{2s}$ is at most
$c(\int g^2\,dR)^s$. Its tangent at $\sqrt V$, including the linear cost,
has coefficient
$$
 a/2+2sc\,V^{s-1/2}w_*(a)=a/2+(d-a)_+/2\ge d/2
$$
with equality on the support of $g_*$. This proves both optimality and
the matching lower estimate used in [the limiting argument](LIMIT.md).

For the upper extension first restrict $g_*$ to a compact interval
$[\alpha,A]\subset(0,\infty)$ with continuity endpoints, $A>d$, and
renormalize its integral to one. Call the result $g$. The cost tends to
$F$ as $\alpha\downarrow0$ by boundedness and bounded support. Partition
the interval at continuity points into bins of relative width at most
$\eta<1/2$ (upper endpoint at most $1+\eta$ times lower). Ignore zero-mass
bins and take $\theta_b=\int_b g\,dR$. Then $r_b=R(b)$, $a_b=r_b/\nu(b)$
are the limiting bin masses and means required above, and $D_b\le\eta^2$.
The term $\sum\theta_b^2/r_b$ is at most $\int g^2\,dR$ by Cauchy–Schwarz,
the linear cost differs by at most $A\eta/2$, and the extra error in (2)
divided by $\varepsilon$ is at most $C A\eta^2+o(1)$. Take $n\to\infty$ first,
then $\eta\downarrow0$, then $\alpha\downarrow0$. No uniformity in the
number of bins is required. Atoms at zero or infinity need no tests.
