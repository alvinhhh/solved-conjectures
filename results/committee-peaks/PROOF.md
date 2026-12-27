# Peak efficiency of random committees

**Integer loads in Burns’s Conjecture 28**

Choose $n$ independent uniform $k$-subsets of $[m]$ and let $X$ be the size of their union. Write $p=p_{m,k}(n)$ for the probability that the union contains a further independent uniform $k$-subset. Define

$$
 F_{m,k}(n)=-\frac nm\log p,\qquad P_k(m)=\max_{n\in\mathbb N,\ n\ge1}F_{m,k}(n).
$$

Logs are natural. Divide by $\log 2$ for efficiency in bits. The maximum exists because $1-p\le k(1-k/m)^n$. Jonathan Burns calls this the classic Bloom filter model. Under the integer interpretation his conjecture states that $P_k$ increases strictly up to the middle layer and that the global optimum for even $m$ is attained uniquely at $n=1,\ k=m/2$. See [Conjecture 28, p. 37](https://arxiv.org/pdf/1908.04810v1#page=37), [the definition of the peak, p. 34](https://arxiv.org/pdf/1908.04810v1#page=34), and [equations (59)–(60), p. 27](https://arxiv.org/pdf/1908.04810v1#page=27).

Our domain is the number of items in the finite experiment. [Corollary 27 and its proof](https://arxiv.org/pdf/1908.04810v1#page=36) also consider a continuous relaxation. The distinction matters already for the twelve-box example. See [the calculation below](#real-loads).

**Theorem.** For positive integer loads and $1\le k\le m$,

1. $P_1(12)>P_2(12)$. The two maximizing loads are uniquely 8 and 4.
2. The global optimum conjectured for even $m$ is correct. More generally, for $m\ge2$ other than 3, the maximum is $m^{-1}\log\binom m{\lfloor m/2\rfloor}$, attained precisely at $n=1$ and either middle layer. For $m=3$ the unique optimum is $(n,k)=(2,1)$.
3. Among even $m$, the set with $P_1(m)>P_2(m)$ has natural density $0.19471108\ldots$ given exactly below.

The reversal comes from rounding the optimal number of committees. The smooth peak values agree through order $1/m$, so rounding can change their order. A [separate proof](PAIRS.md) classifies every fixed pair and shows that all adjacent pairs exhibit both orderings with positive frequency.

## 1. Twelve boxes

Condition on the union, or apply inclusion–exclusion to the requested subset, to obtain

$$
 p=\frac{\mathbb E\binom Xk}{\binom mk}
 =\sum_{i=0}^k(-1)^i\binom ki
 \left(\frac{\binom{m-i}k}{\binom mk}\right)^n.
$$

Maximizing efficiency means minimizing $p^n$. For $m=12$ the two probabilities are $1-(11/12)^n$ and $1-2(5/6)^n+(15/22)^n$. Here are the integer parts of $10^6p^n$.

| $k$ / $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 83333 | 25511 | 12126 | 7464 | 5463 | 4525 | 4109 | **3999** |
| 2 | 15151 | 5774 | 4061 | **4007** | 4788 | 6380 | 9015 | 13085 |

For $k=1$, put $t=n\log(12/11)$. The function $g(t)=-t\log(1-e^{-t})$ increases for $0<t<L=\log 2$ and decreases for $t>L$. Indeed, the sign of $g'$ is the sign of $r\log r-(1-r)\log(1-r)$ at $r=e^{-t}$. This expression is strictly convex with zero endpoints on $[0,1/2]$ and antisymmetric about $1/2$. Since $(11/12)^8<1/2$, the first row suffices.

For $k=2$ and $n\ge8$, $p^n\ge(1-2(5/6)^n)^n$. This lower bound increases from a value above $6698/10^6$. In general, with $u=c e^{-an}<1$ and $an\ge1$, the derivative of $n\log(1-u)$ is $\log(1-u)+an\,u/(1-u)>0$. Here $8\log(6/5)>1$. Thus the strict comparison is between the two true peaks.

## 2. The global maximum

Write $B_m=\binom m{\lfloor m/2\rfloor}$. For $n=1$ we have $p=1/\binom mk$, and $k=m$ always gives zero efficiency. Suppose $n\ge2,\ k<m$. We prove a uniform separation

$$
 F_{m,k}(n)<0.533.
$$

Set $q=1-k/m$ and $v=-n\log q$. Since $X\ge k$ and $\mathbb EX=m(1-q^n)$, Jensen's inequality for the convex polynomial $\binom{x}{k}$ on $x\ge k$ gives

$$
 F_{m,k}(n)\le\frac nm\sum_{i=0}^{k-1}-\log\left(1-\frac{q^n}{1-i/m}\right)
 \le n\int_0^{k/m}-\log\left(1-\frac{q^n}{1-x}\right)\,dx.
$$

Convexity follows by differentiating the product of nonnegative linear factors twice. The sum uses left endpoints of an increasing integrand. With $1-x=e^{-u}$ the integral including its factor $n$ becomes

$$
 v\int_0^1 H_v(vs/n)\,ds,\qquad
 H_v(u)=e^{-u}[-\log(1-e^{u-v})].
$$

For fixed $v$, $H_v$ is increasing on $[0,v)$, since $z/(1-z)+\log(1-z)>0$ for $z=e^{u-v}\in(0,1)$. Thus replacing $n$ by 2 at fixed $v$ gives an upper bound. Put $b=e^{-v/2}$. Direct integration gives

$$
 J(b)=2[-b^2\log b-(1-b)\log(1-b)-(1-b^2)\log(1+b)].
$$

Here $J'(b)/2=2b\log(1+1/b)+\log(1-b)$. For $0<b\le1/2$ this is at least $2b\log(3/2)>0$ by concavity of $\log(1-b)$. On $[1/2,1)$ we have
$J''(b)/2=2\log(1+1/b)-2/(1+b)-1/(1-b)\le 2\log3-3<0$.
The tangent at $5/7$ bounds $J$ there by $0.5313+0.005(5/7-1/2)<0.533$, since $J(5/7)<0.5313$ and $-0.005<J'(5/7)<0$.

Now $\log B_9=\log126>9(0.533)$ and $B_{m+1}/B_m\ge11/6$ for $m\ge9$, proving the result in that range. For the small sizes a uniform cutoff suffices. If $w=n/m\ge2$, the union bound gives $1-p\le k e^{-kw}\le e^{-w}$, so
$F_{m,k}(n)\le w/(e^w-1)\le2/(e^2-1)<1/3$.
Also $B_m\ge2^{m/2}$ for $m\ge2$ by induction from $B_2=2$ and successive ratios at least $3/2$.

For $2\le m\le8,\ 2\le n<2m,\ 1\le k<m$, omit only $(m,n,k)=(3,2,1)$, where $p^n=25/81<1/3$. The finite integer certificate below gives the minimum of $\lfloor1000 B_m p^n\rfloor$ in each remaining range.

| $m$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| minimum | 1125 | 1045 | 1148 | 1162 | 1437 | 1490 | 1836 |

Each entry uses only the displayed inclusion–exclusion formula. For a second count let $v_i$ be the number of ordered draw sequences with union size $i$, starting from $v_0=1$. A union of size $i$ admits $\binom i{k-j}\binom{m-i}j$ draws adding $j$ points. After $n$ draws the numerator over denominator $\binom mk^{n+1}$ is $\sum_i v_i\binom ik$. The [exact verifier](verify.py) compares the two counts in every row. This proves all equality cases.

## Real loads

At $m=12$, if the bases in the inclusion–exclusion formula are raised to real $r\ge1$, the $k=1$ maximum of the efficiency is $L^2/(12\log(12/11))<0.460144$, by the same function $g$ as in Section 1. For $k=2$ the single load $r=7/2$ gives
$$
 -\frac7{24}\log\left(1-2(5/6)^{7/2}+(15/22)^{7/2}\right)>0.461992 .
$$
Thus the integer counterexample does not disprove the corresponding real comparison. This substitution is an interpolation of the formula for whole committees.

All numerical inequalities here and in Section 2 can be verified with rational arithmetic. To bracket a square root, take adjacent multiples of $10^{-20}$ and compare squares. For logs use $z=(x-1)/(x+1)$ and
$$
 \left|\log x-2\sum_{j=0}^{N-1}\frac{z^{2j+1}}{2j+1}\right|
 \le\frac{2|z|^{2N+1}}{(2N+1)(1-z^2)} .
$$
One may first extract multiples of $\log 2$ to keep $|z|$ small. The [verifier](verify.py) records the rational bounds.

## 3. Frequency of reversals

Set $D=1-L$, $s=L/2$, $b=L/(2D)$ and $d_j(x)=\operatorname{dist}(x,j\mathbb Z)$. We will show

$$
 m^2(P_1(m)-P_2(m))=
 D\left[d_2(mL-b)^2-d_1(mL-s)^2-T\right]+O(m^{-1}),
 \qquad T=\frac{L^2/4-L^3+L^2/(4D)}{D}.
$$

For $k=1$, let $\lambda=-\log(1-1/m)$. The objective is $g(n\lambda)/(m\lambda)$. Since $g(L)=L^2$, $g''(L)=-2D$, $1/\lambda=m-1/2+O(1/m)$ and $1/(m\lambda)=1-1/(2m)-1/(12m^2)+O(m^{-3})$, the better of the two integers bracketing $L/\lambda$ gives

$$
 P_1=L^2-\frac{L^2}{2m}+
 \frac{-L^2/12-Dd_1(mL-s)^2}{m^2}+O(m^{-3}).
$$

For $k=2$, take $t=2n/m$, $y=e^{-t}$, and $u=1/m$. Exactly,

$$
 p=1-2(1-2u)^n+\left(\frac{(1-2u)(1-3u)}{1-u}\right)^n.
$$

Expanding the two powers with $n=t/(2u)$ gives

$$
 p=(1-y)^2+u\,t(2y-3y^2)
 +u^2\left[y(8t/3-t^2)+y^2(9t^2/2-17t/3)\right]+O(u^3).
$$

Thus $-(t/2)\log p=g(t)+u h(t)+u^2j(t)+O(u^3)$ where
$h(t)=-t^2(2y-3y^2)/(2(1-y)^2)$.
Substitution gives $h(L)=-L^2/2,\ h'(L)=-L,\ j(L)=L^2/6-L^3$. For example, the logarithms of the two powered terms before exponentiation are $-t-tu-4tu^2/3+O(u^3)$ and $-2t-3tu-17tu^2/3+O(u^3)$. The expansions hold with two $t$ derivatives on any compact subinterval of $(0,\infty)$ by analyticity after removing the singularity at $u=0$.

To justify local optimization, as $t\to\infty$ we have $1-p\le2e^{-t}$. As $t\to0$, for $n\ge2$ divide the committees into two groups of at least $n/3$ each and ask one group to cover the first requested point and the other the second. Then $p\ge(1-e^{-t/3})^2$. Both tails give vanishing efficiency, as does $n=1$ when $m\to\infty$. Hence all maximizers approach $t=L$ by the unique maximum of $g$ and the availability of a grid point within $1/m$ of $L$. There the smooth objective is strictly concave with critical point $L-b/m+O(m^{-2})$. The integer maximum lies at one of the two bracketing grid points. Taylor expansion at the critical point yields

$$
 P_2=L^2-\frac{L^2}{2m}+
 \frac{L^2/6-L^3+L^2/(4D)-D d_2(mL-b)^2}{m^2}+O(m^{-3}).
$$

In both formulas taking the larger of the two quadratic approximations changes the error by at most the uniform remainder, even near a tie. Subtraction gives the stated difference.

Let $a=b-1-s$, $R=1-a^2-T$, and represent $mL-(b-1)$ modulo 2 by $x\in[-1,1)$. Then $d_2(mL-b)=1-|x|$. Since $0.581<T<0.583$ and $-0.218<a<-0.217$, a nonnegative leading difference requires $|x|<0.238$ and hence $d_1(mL-s)=|x+a|$. The leading difference is positive precisely for

$$
 -\frac R{2(1-a)}<x<\frac R{2(1+a)}.
$$

Both endpoints lie within $(-0.238,0.238)$. For even $m=2r$, the irrationality of $\log 2$ (immediate from transcendence of $e$) and [equidistribution of irrational rotations](https://mathweb.ucsd.edu/~jverstra/Weyl2.pdf#page=3) give uniform distribution on this circle of length 2. The vanishing error can affect the sign only in arbitrarily small neighborhoods of the two endpoints. The density is therefore

$$
 \boxed{\frac{1-a^2-T}{2(1-a^2)}=0.19471108\ldots}.
$$

The [real interpolation](real/README.md) treats the remaining domain question. The [positivity argument](real/POSITIVE.md) and [global bound](real/ALL.md) apply up to the middle layer. On the unrestricted range, the [sign change at 64 boxes](real/FAILURE.md) prevents any finite maximum even if one only considers values between zero and one.
