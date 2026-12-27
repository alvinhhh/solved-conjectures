# The optimal real load for committees covering at most half the boxes

For even $m\ge2$, integers $1\le k\le m/2$ and **real** $r\ge1$, set
$$
 p(r)=\sum_{i=0}^k(-1)^i\binom ki
      \left(\frac{\binom{m-i}k}{\binom mk}\right)^r.
$$
This continues the inclusion–exclusion formula of [Burns, equation (60)](https://arxiv.org/pdf/1908.04810v1#page=27). The domain matters. There is a [sign change](FAILURE.md) in the unrestricted continuation.

**Theorem.** On this domain $0<p(r)<1$ and
$$
 -\frac rm\log p(r)\le\frac1m\log\binom m{m/2},
$$
with equality precisely at $k=m/2$, $r=1$. This gives a real-load version of the global assertion in [Conjecture 28](https://arxiv.org/pdf/1908.04810v1#page=37) restricted to the lower half. It does not compare every pair of adjacent peaks in that range. The proof uses two finite arithmetic certificates.

## 1. Reduction

The [Jacobi argument](POSITIVE.md) proves positivity and strict increase in $r$, and gives the central case $k=m/2$, including $m=2$. Assume $m\ge4$, $1\le k<m/2$. Write
$$
 a=k/m,\quad \lambda=-\log(1-a),\quad x=1-e^{-(r-1)\lambda},
 \quad w=-\log(1-x),\quad r=1+w/\lambda,
$$
$$
 C_j=\binom mj,\quad C_{-1}=0,\quad D_j=C_j-C_{j-1},\quad
 C_*=C_{m/2},\quad \beta_*=\frac{\log C_*}{m},\quad L=\log2.
$$
Use [the quadratic correction](DEATH.md):
$$
 p(r)\ge W/C_k,\qquad
 W=\sum_{j=0}^k D_j G_j,\qquad G_0=1,\quad G_1=x,\quad
 G_j=xG_{j-1}+(j-1)yG_{j-2},\quad y=\frac{c x(1-x)}m.
$$
Here $c=1/4$ for $m<160$ and $c=2/5$ otherwise. Since $G_0,\ldots,G_k$ are nonincreasing and $\sum_{j=0}^h D_j=C_h$, we have
$$
 p(r)\ge C_hG_h/C_k\quad(0\le h\le k),\qquad p(r)\ge G_k\ge x^k.
$$

For $x\ge4/5$, $\lambda\ge 2a/(2-a)$ by the positive series for $2\operatorname{atanh}(a/(2-a))$. Therefore
$$
 -\frac rm\log p(r)\le [w+a(1-w/2)]\,(-\log x)
 \le\max\{w,1/2+3w/4\}(-\log x).
$$
Both terms after multiplication decrease here since $w(-\log x)$ decreases on $[1/2,1)$ by the one-bit calculation in the Jacobi argument. At $4/5$ the maximum is below $(1/2+3\cdot1.61/4)\cdot0.224<0.39$. Meanwhile $\beta_*\ge(\log6)/4>0.44$ since the ratios of successive central binomial coefficients in even sizes are $4-2/j$ at step $j$, an increasing sequence. The logarithmic bounds are checked in [rectangles.py](rectangles.py).

For $4\le m<160$ the remaining domain $0\le x\le4/5$ is covered by the [finite-size certificate](FINITE.md) for all 3,081 pairs. The lower bound on the logarithmic gap exceeds $1/125000$ throughout those intervals. Below we cover every $m\ge N=160$. Put
$$
 b=L-\frac{\log(2N)}{2N}.
$$
Then $\beta_*\ge b>0.67$. Indeed $C_*/2^m\ge 1/\sqrt{2m}$ by induction starting at $m=2$, using $(m+1)/(m+2)\ge\sqrt{m/(m+2)}$, and $\log(2m)/m$ decreases here. We also have $\beta_*\le L$.

## 2. Three sufficient inequalities

For $x>0$ write
$$
 z=\frac{x}{1+x},\quad v=\frac{c x(1-x)}{(1+x)^2},\quad
 \mu=z+\frac{v}{1+x},\quad
 I(t,x)=\begin{cases}
 \displaystyle\frac{(t-1/N)t c(1-x)}{2(x+t c(1-x))},& t>1/N,\\
 0,&t\le1/N.
 \end{cases}
$$
Let $H(t)=-t\log t-(1-t)\log(1-t)$ with $0\log 0=0$. It suffices to prove any one of the following tests, subject to the stated conditions.
$$
\begin{array}{ll}
{\rm E1}\ (a>\mu):&
 \displaystyle\frac{2N}{N+1}(1/2-a)^2+\log(1+x)+\frac{(N-1)v}{2N(1+2v)}
 +\frac{\log(1-\mu/a)}{N}>\frac{L w}{\lambda+w},\\[5pt]
{\rm E2}:&
 \displaystyle b\frac{\lambda}{\lambda+w}+a\log x+I(a,x)>0,\\[5pt]
{\rm E3}\ (z\le a):&
 \displaystyle b\frac{\lambda}{\lambda+w}-H(a)+\log(1+x)
 -\min\left(x,\frac{1}{4N^2 z(1-z)}\right)
 +I(z-1/(2N),x)>0.
\end{array}
$$

**E1.** First
$$
 \frac1m\log(C_*/C_k)
 =\frac2m\sum_{i=1}^{m/2-k}\operatorname{atanh}\frac{2i-1}{m+1}
 \ge\frac{2N}{N+1}(1/2-a)^2.
$$
Since $D_j/C_j=1-j/(m-j+1)\ge1-j/(k+1)$ for $j\le k$, and the right side is nonpositive beyond $k$,
$$
 W\ge\sum_{j=0}^m C_j G_j\left(1-\frac j{k+1}\right).
$$
Set $Z=\sum C_jG_j$. The polynomial $G_j$ sums weights of partitions of $j$ selected sites into singletons of weight $x$ and unordered pairs of weight $y$. The recurrence chooses the block containing the first selected site. Equivalently, first choose disjoint pairs among $m$ sites and then choose any of the remaining sites as singletons. Thus $Z=(1+x)^m T_m$ with
$$
 T_0=T_1=1,\qquad T_i=T_{i-1}+(i-1)\frac vm T_{i-2}
$$
for this fixed $m$. The ratios $T_i/T_{i-1}$ are between $1$ and $1+v$, so $T_i/T_{i-1}\ge1+(i-1)v/(m(1+v))$. Summing $\log(1+t)\ge t/(1+t)$ gives $m^{-1}\log T_m\ge(m-1)v/(2m(1+2v))$.

Under weights $C_jG_j/Z$, the expected number of pairs is $\binom m2 (v/m)T_{m-2}/T_m\le(m-1)v/2$, by marking a pair. Conditional on the pairs, each remaining site is selected with probability $z$. Hence the expected $j$ is at most $mz+(1-z)(m-1)v\le m\mu$. This proves $W\ge Z(1-\mu/a)$. The left side of E1 is therefore a lower bound on $m^{-1}\log(C_*p)$, while the right side bounds $\beta_*(1-1/r)$ above. This proves sufficiency.

**E2.** For $1\le j\le k$ we have
$$
 \frac1m\log G_j\ge\frac jm\log x+I(j/m,x).
$$
Indeed, putting $d=c(1-x)/m$, the recurrence gives $G_i/G_{i-1}\le x+(i-1)d$ for $i\ge1$. Consequently
$$
 \log\frac{G_{i+1}}{xG_i}
 \ge\log\left(1+\frac{id}{x+(i-1)d}\right)
 \ge\frac{id}{x+(3i/2-1)d}.
$$
The last step uses $\log(1+t)\ge2t/(2+t)$. Sum for $1\le i\le j-1$. The mean of $i$ with weights $i$ is $(2j-1)/3$, so Jensen's inequality for the reciprocal gives a sum at least $j(j-1)d/[2(x+jd)]$ when $j\ge2$. Division by $m$ and $m\ge N$ give the claim. It holds also at $j=0,1$. Taking $j=k$ and using $p\ge G_k$ proves E2.

**E3.** Choose $h$ nearest to $mz$ and put $t=h/m$. Then $0\le h\le k$ and
$$
 \frac1m\log(C_h/C_k)\ge H(t)-H(a).
$$
To see this, integrate $H'(u)=\log((1-u)/u)$ over each mesh interval from $t$ to $a$. By convexity on $(0,1/2]$ its integral over $[(j-1)/m,j/m]$ is at least $m^{-1}\log((m-j+1/2)/(j-1/2))$, which is at least $m^{-1}\log((m-j+1)/j)$ for $j\le k$. The logarithmic singularity at zero is integrable.
Further,
$$
 \log(1+x)-H(t)-t\log x
 = t\log(t/z)+(1-t)\log((1-t)/(1-z))
 \le\frac{(t-z)^2}{z(1-z)}
 \le\min\left(x,\frac1{4N^2 z(1-z)}\right).
$$
Use $\log u\le u-1$, continuity at zero and $|t-z|\le\min(z,1/(2m))$. Now $I$ is increasing in its first argument and decreasing in the second, in the weak sense. Apply the bound in E2 to $G_h$ and use $p\ge C_hG_h/C_k$.

## 3. Certification on the continuous domain

When $a\le1/32$ and $x\le a$, use $r\le2$, $p\ge 1/C_k$ and $\log C_k\le mH(a)$ from the binomial theorem. Thus the efficiency is at most $2a(1-\log a)<0.28$. When $a\le1/32$ and $x\ge a$, the bound $p\ge x^k$ gives at most $-a\log a+L^2<0.60$ by the one-bit calculation.

For $a\ge1/32$ and $0\le x\le1/1024$ use E1, which extends to $x=0$. We have $\mu\le1.4x$, $w\le1.001x$, $\log(1+x)\ge0.999x$, $0.398x\le v\le0.4x$ and $(N-1)v/(2N(1+2v))\ge0.19x$. The logarithmic correction is bounded below by $-\mu/[N(a-\mu)]$. If $a\le0.38$, this is at least $-47x/N$ and the first term alone is at least $2N(0.12)^2/(N+1)>0.028$, exceeding $32\cdot0.694\cdot1.001x$. If $a\ge0.38$, the correction is at least $-4x/N$, so the terms beyond the first on the left give at least $1.16x$. For $0.38\le a\le0.48$ the right side is at most $1.55x$ since $\lambda\ge a+a^2/2>0.45$, while the first term on the left exceeds $0.00079>0.39/1024$. For $a\ge0.48$, $\lambda>0.65$ by summing the first seven terms of $-\log(1-0.48)$, so the right side is at most $1.07x$. At $x=0$ strictness comes from $a<1/2$.

It remains to cover $1/32\le a\le1/2$, $1/1024\le x\le4/5$. Run `python3 -IB rectangles.py`. The checker bisects the longer side of each closed rectangle until one of E1–E3 is certified. For $a\in[A,B]$, $x\in[X,Y]$, use $\lambda(A)$ and $w(Y)$ in the worst direction for each ratio, $H(B)$ as the largest entropy, $B\log X$ as a lower bound for $a\log x$, and the monotonicity of $I$. For E1 use $cX(1-Y)/(1+Y)^2$ below $v$ and $Y/(1+Y)+cY(1-X)/(1+X)^3$ above $\mu$. For E3 use $z(X)$ and $z(Y)$ as the endpoints for $z$, observing that $z(1-z)$ increases here.

All endpoints use rational arithmetic. To enclose $\log t$, normalize by a power of two to $u\in[1,2]$ and use the first twenty odd terms of $2\operatorname{atanh}((u-1)/(u+1))$. Flooring each at scale $2^{60}$ loses less than twenty units in total. The tail is below one unit by the geometric series. The traversal verifies 4,984 leaves at depth at most 25, with E1, E2, E3 accounting respectively for 4,125, 637 and 222. An unresolved rectangle raises an error.
