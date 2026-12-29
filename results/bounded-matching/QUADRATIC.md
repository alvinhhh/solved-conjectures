# A quadratic population for the bounded-degree separation

[Model](README.md) · [Regrouping proof](REGROUP.md) · [Lean proof](../../lean/DegreeRegroup.lean)

For every integer $d\ge2$ use $N=2^{16}d^2$ offline labels. Every randomized policy has a fixed stream of $N$ arrivals with online degree at most $d$, offline degree at most $3d-1$, and a perfect matching, on which its expected matched fraction is at most
$$
 1-(1-1/d)^d-\frac1{256d}.
$$
For $d\ge3$ the same construction works at every larger size divisible by $d$. The Lean theorem covers the displayed size. The construction uses the full policy model and the one-block identity in [the regrouping proof](REGROUP.md). Here each layer may leave some rows untouched. Two opportunities to serve a row replace a single compulsory layer. This prevents the loss from rounding the number of blocks from accumulating in the first moment.

Write $a=1-1/d$, $\varepsilon=1/1024$, $p=1-\varepsilon$ and $\delta=1-2/d-2/d^2$. For $d=2$ use the regrouping proof's multiple-size result with multiplier $N/16=16384$. Its $1/(119d)$ deduction and $2d$ offline degree bound imply the stated ones. Assume $d\ge3$. For a quadratic score $P(s)=o+Ls+c\,s(s+1)$ let $R_bP$ be the right side of (1) in [the regrouping proof](REGROUP.md), with input $s$. Thus, with $g(s)=2(s/d)(1-s/d)$,
$$
 (R_b P)(s)=s+a\left[P(s-1)+c\left(g(s)-2(s-b)^2/d\right)\right].
$$
This follows by expanding the square. The new curvature is $\mu c$ where $\mu=a\delta$. Nonnegative $L$, $0\le c\le1/4$ and $b\ge0$ keep the new linear coefficient nonnegative.

## Partially active layers

The total number of opportunities is $3d-2$. At the start of a layer let $M$ be the number of rows. We may activate $d\lfloor M/d\rfloor$ of them in complete blocks of $d$, or none at all. After regrouping each active block into $d-1$ rows and leaving the others untouched there are at least $aM$ rows. Since $a^d\ge1/4$, throughout the process $M\ge 2^{16}d/64=1024d$. For the power bound use $a^{d-1}\ge4/11$ from (5)'s proof in REGROUP.md when $d\ge4$, giving $a^d\ge(3/4)(4/11)=3/11$. At $d=3$ one has $a^d=8/27$. Thus the maximum active fraction is at least $p$.

If $Q$ is an admissible active score against continuation $P$ in (1), then
$$
 Q_\lambda=(1-\lambda)P+\lambda Q
$$
is an admissible score for a partially active layer for every $0\le\lambda\le p$. Indeed, for each row compute the expected difference of $Q(x-1)$ and $P(x-1)$ at its current free count $x$, using the law before this layer starts. If their sum is nonpositive leave all rows untouched. Otherwise activate a subset of maximum allowed size with at least the corresponding fraction of the total difference. A uniform subset of that size has expected sum equal to its cardinality fraction times the total, so taking the largest differences suffices. The coefficient $\lambda$ weights the score. The actual number of active rows may differ from $\lambda M$. Reveal just the active rows in a fixed order. For each, the pre-service score $Q(x-1)$ is at most $Q(s)$ after service as in the regrouping proof. Choose the regrouping in each block using the policy law **after all active arrivals**. Retirement emits no arrival, so this same law is used for every block. Inactive rows retain their own $P(x-1)$ without a shift. In particular, selection uses the law before service and regrouping uses the law after service. Hence the expected score at the start is bounded by the retirement charge and the next score, even with arbitrary policy memory. Every decision uses only a distribution at a fixed prefix with a promised completion. The input construction does not inspect any realized random choices.

Match all activated row arrivals to their own retirements. Finally offer singleton arrivals for all survivors. This gives a perfect matching with exactly $N$ arrivals. Every label is seen at most once per opportunity and once at the end.

## Last $d$ opportunities

Take $P_n(s)=c_n s(s+1)$ after $n$ backwards steps, with $c_n=n/(7d)$ for $0\le n\le d$. For $0\le n<d$ use mixture weight $p$ and active score $(c_n+u)s(s+1)$ with $u=1/(7dp)$. The transfer at $b=0$ is valid precisely when $u(d+1)+(5-3/d)c_n\le1$, by the same calculation as in the regrouping proof. After dividing by $s>0$ the most restrictive test is at $s=d$, and at $s=0$ both scores vanish. This holds since $(d+1)/p\le2d$ and $n\le d$. The mixture is $P_{n+1}$. Its final curvature is $1/7$.

## First $2(d-1)$ opportunities

Use pairs in reverse order for $b=1,\ldots,d-1$. Starting with $P=P_{b-1}^*$ and $P_0^*(s)=s(s+1)/7$, define
$$
 A=pP+\varepsilon R_{b-1}P,\qquad P_b^*=\varepsilon A+pR_b A.
$$
During these pairs all scores have nonnegative linear coefficient and curvature in $[0,1/7]$. Each pair multiplies curvature by $(p+\varepsilon\mu)(\varepsilon+p\mu)=\mu+p\varepsilon(1-\mu)^2\ge\mu$.

Set $V_b=P_b^*(b)$. Suppose $V_{b-1}=P(b-1)\ge0$, which holds initially. For this $P$ put $X=P(b-1)$ and $Y=L+c(2b-1)\ge0$. Then $P(b)=X+Y+c$ and $P(b-2)=X-Y+c$. In particular we never need a sign for $P(b-2)$, which at the first pair evaluates the polynomial at $-1$. Direct expansion gives
$$
\begin{aligned}
 &P(b)+b+a(b-1)+a^2P(b-2)-2[b+aX]\\
 &\qquad=-b/d-a+(1-a)^2X+(1-a^2)Y+(1+a^2)c\ge-2.
\end{aligned}
$$
At $b$ the two single transformations have scores $b+aX+acg(b)$ and $b+aX+ac(g(b)-2/d)$. The double transformation contributes at least $b+a(b-1)+a^2P(b-2)$ because $g(b-1)$ and $g(b)$ are nonnegative. Expanding the pair as a convex combination of identity, single, and double transformations is valid because $R_b$ preserves convex mixtures. The weights of identity and double are both $p\varepsilon$, while the singles have weights $p^2,\varepsilon^2$ respectively. We obtain
$$
 V_b\ge b+aV_{b-1}+p^2 a c g(b)-2p\varepsilon-2ac\varepsilon^2/d
 \ge b+aV_{b-1}+p^2 a c g(b)-2\varepsilon.
$$
In particular $V_b\ge0$. The curvature entering pair $b$ is at least $\mu^{b-1}/7$. The recursion $W_b=b+aW_{b-1}$ with $W_0=0$ has solution $W_b=d(b+1-d)+d^2a^{b+1}$. A gain at index $j$ has discount $a^{d-1-j}$, so the curvature term uses $a^{d-1-j}a\mu^{j-1}=a^{d-1}\delta^{j-1}$. Summing and using the paired-power estimate in the regrouping proof gives
$$
 V_{d-1}\ge d^2a^d+\frac{p^2}7a^{d-1}\sum_{j=1}^{d-1}\delta^{j-1}g(j)-2\varepsilon d
 \ge d^2a^d+d\left(\frac{5p^2}{7\cdot118}-2\varepsilon\right)
 \ge d^2a^d+\frac{d}{256}.
$$
Indeed $5(1023/1024)^2/(7\cdot118)>6/1024$. The starting pre-service score is $V_{d-1}$ per row. As in (2) in REGROUP.md, divide by $d^2$ to obtain the claimed lower bound on the missed fraction.
