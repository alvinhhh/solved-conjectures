# A quadratic correction for the committee interpolation

Consider an even integer $m\ge4$, $1\le k\le m/2$, and the real interpolation of [Burns, equation (60)](https://arxiv.org/pdf/1908.04810v1#page=27). Write $C_j=\binom mj$, $C_{-1}=0$, $D_j=C_j-C_{j-1}$, $\lambda=\log(m/(m-k))$, $x=1-e^{-\lambda s}$ for $s=r-1\ge0$. Take $c=1/4$ in all dimensions, or $c=2/5$ if $m\ge22$. Define
$$
 y=\frac{c x(1-x)}m,\qquad G_0=1,\quad G_1=x,\qquad
 G_j=xG_{j-1}+(j-1)yG_{j-2}\quad (j\ge2).
$$

**Claim.** The following lower bound holds:
$$
 C_k p_{m,k}(1+s)\ \ge\ W=\sum_{j=0}^k D_j G_j.
$$

## The transition rates

The [Jacobi expansion](POSITIVE.md) gives $C_k p=\sum_{j=0}^k D_j F_j$, $F_0=1$, $F_j(0)=0$ for $j>0$ and
$$
 F_j'=\sum_{i<j} b_{ji}(F_i-F_j),\qquad b_{ji}\ge0,\qquad
 b_j=\sum_{i<j} b_{ji}=\sum_{\ell=0}^{j-1}\log\frac{m-\ell}{m-k-\ell}\ge j\lambda.
$$
The adjacent term has the explicit value
$$
 b_{j,j-1}=\frac{D_{j-1}}{D_j}(m-2j+1)\log\frac{m-j+1}{m-k-j+1}
 =j\left(1-\frac{h}{M+1}\right)\log\frac{M}{M-k},\qquad h=j-1,\quad M=m-h.
$$
Indeed the first off-diagonal of a function of a triangular matrix equals the original entry times the divided difference of the function at the two diagonal arguments. Here these arguments differ by one. Equivalently the integral in the Jacobi expansion at adjacent indices telescopes into the displayed logarithm.

For $2\le j\le k$ the nonadjacent rate satisfies
$$
 E_j=b_j-b_{j,j-1}\ \ge\ \frac{c jh\lambda}{2M}. \tag{1}
$$
Here is a proof. By convexity of $u\mapsto\log(u/(u-k))$ on $u>k$, we have
$$
 \frac{E_j}j-\frac{ch\lambda}{2M}
 \ \ge\ f(k):=\log\frac{M+h/2}{M+h/2-k}
 -\left(1-\frac h{M+1}\right)\log\frac M{M-k}
 -\frac{ch}{2M}\log\frac{M+h}{M+h-k}.
$$
Allow $k$ in $f$ to vary from zero to $m/2$ with $m,j$ fixed. For $u=M-k$,
$$
 u f'(k)=\frac{u}{u+h/2}-\left(1-\frac h{M+1}\right)
 -\frac{ch}{2M}\frac{u}{u+h}.
$$
This expression is increasing in $u$ since $ch/M<1$. The derivative in $k$ thus changes sign at most once, from positive to negative. The minimum is at an endpoint.

Now $f(0)=0$. Put $v=h/M$ and $L=\log2$. Then
$$
 f(m/2)=\log(2+v)-(1-v)\log\frac2{1-v}
 -\frac v{M+1}\log\frac2{1-v}-\frac{cvL}{2}.
$$
The first two terms together are at least $(L-1/2)v+3v^2/8$. Indeed $\log(1+v/2)\ge v/2-v^2/8$ and $(1-v)\log(1-v)\ge-v+v^2/2$. For the correction, the trapezoid rule on $1/(1-t)$ gives $-\log(1-v)\le v(1-v/2)/(1-v)$. Since $M\ge3$ and $M-h\ge2$,
$$
 \frac{1-v/2}{(M+1)(1-v)}
 =\frac{1+M/(M-h)}{2(M+1)}
 \le\frac{M+2}{4(M+1)}\le\frac5{16}.
$$
Consequently
$$
 f(m/2)\ \ge\ v\left[\left(1-\frac1{M+1}-\frac c2\right)L-\frac12\right]+\frac{v^2}{16}.
$$
The bracket is positive for $M\ge6$ with $c=1/4$ and for $M\ge12$ with $c=2/5$, using $L>693/1000$. The latter follows from the first three positive terms in $2\operatorname{atanh}(1/3)$. We have $M\ge m/2+1$. For $m=4,6,8$ the following integer comparisons verify (1) directly, with $N=8M(M+1)$ clearing the denominators of the exponents. In particular this computation tests the actual rate before the convexity estimate.

```python
from fractions import Fraction as Q
from math import comb
for m in (4, 6, 8):
    for k in range(2, m//2+1):
        for j in range(2, k+1):
            h, M = j-1, m-j+1
            N = 8*M*(M+1)
            lhs = Q(comb(m,k), comb(m-j,k))**N
            rhs = Q(M,M-k)**(8*M*j*(M+1-h))*Q(m,m-k)**(j*h*(M+1))
            if lhs <= rhs:
                raise ArithmeticError((m,k,j))
```

## Comparison with the recurrence

All the $G_j$ are nonnegative. Up to $j=m$ they are nonincreasing in $j$. Indeed $G_j\ge xG_{j-1}$, whence
$$
 G_j\le (x+(j-1)c(1-x)/m)G_{j-1},\qquad
 G_{j-2}-G_{j-1}\ge (1-x)(1-(j-2)c/m)G_{j-2}.
$$
The latter also holds for $j=2$. The exponential generating function of $G_j$ is $\exp(xz+yz^2/2)$. Differentiating with respect to $s$ gives, for $j\ge2$,
$$
 G_j'=j\lambda(G_{j-1}-G_j)+\frac{\lambda c j(j-1)(1-x)}{2m}G_{j-2}.
$$
Thus $G_j$ is increasing in $x$ in the range used here. Also $F_0=G_0$ and $F_1=G_1$. If $F_i\ge G_i$ for all $i<j$, then
$$
 F_j'+b_jF_j\ge b_jG_{j-1}+E_j(G_{j-2}-G_{j-1})\ge G_j'+b_j G_j
$$
by (1), $b_j\ge j\lambda$, and $m-(j-2)c\ge M$. The two initial values agree. Multiplying by $e^{b_js}$ proves $F_j\ge G_j$ and finishes the induction.
