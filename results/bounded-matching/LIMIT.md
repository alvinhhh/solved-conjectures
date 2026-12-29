# The second-order term of the layered bound

Use the notation of [the shuffled grid](SHUFFLE.md). For each $d$, denote by $U_d$ the limit of its finite-depth expected ratios $R_L$. [Xu, Appendix H.4](https://arxiv.org/pdf/2610.17545#page=76) bounds the strict difference between $1-(1-1/d)^d$ and $U_d$ by $2/d^2$ using a geometric estimate to the left of layer $d$ and a quadratic estimate to its right. Keeping the whole sequence around that layer gives a limiting coefficient.

Define $r_h=\max(1-h,0)$ and $c_h=\mathbf 1_{\{h>0\}}$ for integers $h$. There is a unique nonnegative sequence $(w_h)_{h\in\mathbb Z}$ tending to zero as $h\to-\infty$ and satisfying
$$
  w_h=w_{h-1}-c_h+\exp(-r_h-w_{h-1}).
$$
Then
$$
  \lim_{d\to\infty}d^2\big(1-(1-1/d)^d-U_d\big)
    =\kappa:=e^{-1}\sum_{h\in\mathbb Z} w_h.
$$
By the [fractional optimum](PROOF.md) $F(d)=1-(1-1/d)^d$ and the [all-policy inequality](SHUFFLE.md) $I(d)\le U_d$, we have $\liminf_{d\to\infty}d^2(F(d)-I(d))\ge\kappa$. The equality is for the **layered bound**. It does not assume that these distributions are extremal among all distributions.

## Proof

Let $v_j=\max(1-j/d,0)$, so $u_j\ge v_j$. Center and rescale the excess by writing $w_{d,h}=d(u_{d+h}-v_{d+h})$ for $h\ge-d$, and put it equal to zero for $h<-d$. Then $w_{d,-d}=0$. For $h>-d$, direct substitution gives
$$
 w_{d,h}=w_{d,h-1}-c_h+
       \left(1-\frac{r_h+w_{d,h-1}}{d}\right)^d .
$$
Here $r_h+w_{d,h-1}=d u_{d+h-1}\in[0,d]$. For $h\le0$, each increment is at most $\exp(-r_h)$, hence $w_{d,h}\le e^h/(e-1)$. For $h>0$, the new value is at most $w_{d,h-1}^2/2$ by $e^{-x}\le1-x+x^2/2$ for $x\ge0$. In particular $w_{d,h}\le 2^{-h}/(e-1)$ for $h>0$.

Both the finite and limiting updates as functions of the previous value $x$ are nondecreasing and 1-Lipschitz on their domains ($0\le x\le d-r_h$ and $0\le x$, respectively). Indeed their derivatives are $1-(1-(r_h+x)/d)^{d-1}$ and $1-\exp(-r_h-x)$. For an integer $m>0$ start the limiting iteration with zero at $-m$. All iterates are nonnegative. Through $h=0$ the same geometric bound holds, and after that the quadratic bound holds. Starting earlier changes the value at any fixed $h\ge-m$ by at most $e^{-m}/(e-1)$, by nonexpansion from $-m$. Thus the iterates converge as $m\to\infty$ to the required solution. A second such solution could differ at $h$ by at most the difference at any earlier index, proving uniqueness.

For fixed $m$ and $h\ge-m$, restart the finite iteration at $-m$ with value zero for $d>m$. This stays below the full iteration by monotonicity and differs by at most $e^{-m}/(e-1)$. The finite number of updates converges to the corresponding limiting iteration as $d\to\infty$, using $(1-y_d/d)^d\to e^{-y}$ whenever $0\le y_d\to y<\infty$. Sending $m$ to infinity proves $w_{d,h}\to w_h$ at every fixed integer $h$.

By the same geometric summation as in the finite bound,
$$
 d^2(1-a^d-U_d)=\sum_{h\ge1-d} a^{d+h-1}w_{d,h}.
$$
For each $h$ the coefficient tends to $e^{-1}$. All summands, extended by zero, are dominated by the two summable bounds just proved. Dominated convergence finishes the proof.

## Error bound

In fact
$$
 1-a^d-U_d=\kappa/d^2+O(d^{-3}).
$$
To see the rate, factor the difference of two $d$th powers. For $0\le y\le d$,
$$
 0\le e^{-y}-(1-y/d)^d
 \le d e^{-(d-1)y/d}(e^{-y/d}-1+y/d)
 \le y^2e^{-y/2}/(2d).
$$
Write $C=1/(e-1)<1$. At step $h$ from $1-d$ through zero, the cost of changing the update at the finite input $y=r_h+w_{d,h-1}$ is at most $(r_h+C)^2e^{-r_h/2}/(2d)$. By nonexpansion that error is counted at most $r_h=1-h$ times when summing errors through zero. The tail through $-d$ and the error propagated from $-d$ cost $O(de^{-d})$. The sum of absolute errors through zero is therefore $O(1/d)$.

For $h>0$ the limiting derivative is $1-e^{-x}\le C$ on $[0,C]$. The new local errors sum to $O(1/d)$ by the geometric bound on the inputs. Summing the resulting geometric propagation gives $\sum_h|w_{d,h}-w_h|=O(1/d)$. For $h\ge1-d$ we have
$$
 |a^{d+h-1}-e^{-1}|\le (|h-1|+1)/d
$$
by telescoping powers of $a$ and using the previous exponential estimate at $y=1$. The summable bounds on $w_h$ have finite first absolute moment, and the omitted left tail is exponentially small. This proves the claimed error bound for $U_d$.

## A rational lower certificate

With $B=367879/10^6$ and $T_j(x)=\sum_{i=0}^j(-x)^i/i!$, one has $B<T_9(1)<e^{-1}$ and $T_7(x)\le e^{-x}$ for $x\ge0$ by Taylor's theorem. Start $z_{-11}=0$ and, from $h=-10$ through $2$, round
$$
 z_{h-1}-c_h+B^{r_h} T_7(z_{h-1})
$$
down to six decimal places. In increasing index order, the integers $10^6 z_h$ are
$$
 16,\ 61,\ 184,\ 519,\ 1430,\ 3905,\ 10616,\ 28738,\ 77114,\ 202404,\ 502874,\ 107663,\ 5593 .
$$
The displayed iterates lie in $[0,1]$, on which $T_7$ is positive. Monotonicity of the exact update gives $z_h\le w_h$ inductively. The finite sum $B\sum_{h=-10}^2 z_h=0.346217180843$ proves $\kappa>0.34621$. These thirteen contributions alone use only depth $d+2$ for all sufficiently large $d$, hence only offline degree at most $d+3$.

## An enclosure for the coefficient

The [checker](verify.py) also gives
$$
 0.346278469404<\kappa<0.346278469406 .
$$
Here are the rational operations for reproducing the enclosure. Let $\ell=T_{15}(1)$ and $b=T_{16}(1)$, so $0<\ell<e^{-1}<b<1$. At index $-33$ start with $[x,y]=[0,b^{34}/(1-b)]$ and a running sum interval $[0,y/(1-b)]$ for that index and all earlier ones. From $h=-32$ through $5$, use the old endpoints to compute
$$
 [x-c_h+\ell^{r_h}T_{15}(x),\quad y-c_h+b^{r_h}T_{16}(y)].
$$
Round outwards to multiples of $10^{-16}$, replace a negative lower endpoint by zero, and add the resulting interval to the running sum. Every endpoint lies in $[0,1]$. The odd truncation is nonnegative there by grouping successive pairs of terms. The exact update is nondecreasing, so the Taylor bounds at the two endpoints enclose the next iterate. The unused right tail is at most $y^2$ by the quadratic estimate followed by successive halvings. Add that to the upper endpoint of the sum and multiply the two endpoints by $\ell$ and $b$ respectively.
