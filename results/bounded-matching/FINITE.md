# A bound valid at every degree

The same [two-stage construction](CARRY.md) gives a short quantitative estimate without asymptotic error terms. For $d\ge2$, write $a=1-1/d$ and $\rho=1-2/d$. For any integer $1\le r\le d$,
$$
 F(d)-I(d)\ \ge\ \frac{a^{d-1}}{5d^2}
 \left(\frac12+\left(r-\frac12\right)\rho^r\right).
$$
In particular $F(d)-I(d)>1/(120d)$.

Use $t=d-r$ mixing steps, with $m=t+1$, and allow any finite depth $L\ge d$. Keep the notation $b_j=(d-j)_+$, $q_j=b_j/d$, $D_j=\mu_j-b_j$ and $H_j$ of the [moment calculation](CARRY.md). We need only that $D_j,H_j\ge0$ and that
$$
 H_{j+1}+2D_j\ge \rho H_j+2q_j(1-q_j)
$$
for $j\ge m$. The binomial input $W$ at layer $m$ has success probability $p_t\ge r/d$. Hence
$$
 H_m=\mathbb E W(W-1)-r(r-1)=d(d-1)p_t^2-r(r-1)\ge r-r^2/d .
$$

Iterating to $d$ and using $0\le\rho\le1$ on the $D_j$ terms gives
$$
 \begin{aligned}
 H_d+2\sum_{j=m}^{d-1}D_j
 &\ge\rho^{r-1}(r-r^2/d)
   +\sum_{b=1}^{r-1}\rho^{b-1}\frac{2b}{d}(1-b/d)\\
 &=\frac12+\left(r-\frac12\right)\rho^r .
 \end{aligned}
$$
For the sum, write $2b(1-b/d)=1+\rho b^2-(b-1)^2$ and telescope. Empty sums have value zero, including at $r=1$.

For $j\ge d$ we have $H_j\le(d+1)\mu_j$ because $0\le S_j\le d$. Thus
$$
 H_j-aH_{j+1}\le(1-a\rho)H_j+2a\mu_j
 \le(5-1/d-2/d^2)\mu_j\le5D_j .
$$
Multiply by $a^{j-d}$ and sum from $d$ through $L$. The discarded end term $a^{L+1-d}H_{L+1}$ tends to zero as $L\to\infty$, since $H_{L+1}\le d(d+1)$. Here one may extend the recurrence beyond the last group layer. Every finite depth bounds $I(d)$, and the one-group laws at earlier layers are unchanged by extension. We obtain
$$
 \begin{aligned}
 F(d)-I(d)
 &\ge \frac1{d^2}\sum_{j\ge1}a^{j-1}D_j\\
 &\ge\frac{a^{d-1}}{5d^2}\left(H_d+2\sum_{j=m}^{d-1}D_j\right).
 \end{aligned}
$$

## A finite witness

At $L=2d$ we can retain the end term. As $S_j\le d-1$ and $H_j\le d\mu_j$ for $j\ge d$, equation (1) of the [moment calculation](CARRY.md) gives $H_{j+1}\le H_j-2a\mu_j\le(1-2a/d)H_j$. Thus
$$
 a^{d+1}H_{2d+1}\le [a(1-2a/d)]^{d+1}H_d
 \le e^{-(1+2a)(1+1/d)}H_d\le e^{-3}H_d
$$
because $(1+2a)(1+1/d)=3+(d-2)/d^2$. Consequently the expected greedy ratio $Q_{d,2d}$ at this depth satisfies
$$
 F(d)-Q_{d,2d}\ge\frac{a^{d-1}(1-e^{-3})}{5d^2}B_r,\qquad
 B_r=\frac12+\left(r-\frac12\right)\rho^r .
$$

The difference $B_{r+1}-B_r=\rho^r[1-(2r+1)/d]$ shows that $r=\lceil d/2\rceil$ and $r=\lfloor d/2\rfloor$ both maximize this lower bound. The former corresponds to $t=\lfloor d/2\rfloor$. Evaluate at the latter. For $d=2,3$ the constant term alone gives $B_r\ge d/8$. For $r\ge2$ we have $\rho^r\ge(1-1/r)^r\ge1/4$. Indeed $x\log(1-1/x)$ is increasing for $x>1$ since $\log(1+y)<y$ for $y=1/(x-1)$. Hence $B_r\ge r/4+3/8\ge d/8$. Finally $a^{d-1}=(1+1/(d-1))^{-(d-1)}>1/e$, so this finite bound exceeds $(1-e^{-3})/(40ed)>1/(120d)$ using $5/2<e<11/4$. These inputs have offline degree at most $2d+1$.
