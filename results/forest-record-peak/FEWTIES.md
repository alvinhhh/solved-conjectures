# At most quadratically many ties in the logarithm of the order

For the number of rooted forests $R(n,k)$ on $[n]$ with $k$ records, the number of rows $1\le n\le X$ with more than one maximizing index is
$$
                                  O((\log X)^2).
$$
In fact a single rule based on [the analytic comparison](CONTOUR.md) gives the unique mode outside at most this many rows. We do not decide whether there is a tie or whether the number of ties is finite.

## A window of logarithms

Take $\lambda$ sufficiently large and write $b=b_\lambda$, $H=\lambda^6$ as in the analytic comparison. We bound the number of pairs of integers $(k,y)$ with
$$
       v=\log k,\qquad |v-\lambda|\le\lambda/4,\qquad
                          |y-e^v b(v)|<e^{-H/3}.                    \tag{1}
$$
Each $k$ contributes at most one pair. Two distinct values of $v$ are at distance at least $e^{-2\lambda}$ by the mean value theorem for the exponential.

Set $c=1/500$, $d=\lfloor c\lambda\rfloor$, $s=(d+1)(d+2)/2$ and $h=s(s-1)/2$. Fix $q>0$ so small that $q<1/1000$ and $\log(20q)<-100/c$. Cover the window by $O(1/q)$ intervals of radius $q\lambda$ centered within the window. We prove a bound of $O(\lambda^2)$ on each such interval. The constants in this argument are large and independent of $\lambda$.

## Integer determinants

For an interval with center $v_0$, put $r=\lambda/5$. On the disk $|v-v_0|\le r$ the $s$ functions
$$
                  f_{ij}(v)=e^{iv}(e^v b(v))^j,\qquad
                 i,j\in\mathbb Z_{\ge0},\quad i+j\le d
$$
are holomorphic and bounded by $M=e^{3d\lambda}$. Here $i$ is an integer exponent. The disk lies inside $|v-\lambda|<\lambda/2$, so $|b(v)|=O(\lambda)$.

Take any $s$ pairs in the interval and form the square matrix with rows $(k^i y^j)_{i+j\le d}$. Its determinant is an integer. Replacing $y$ by $e^v b(v)$ changes the determinant by at most
$$
                       s!\,s d M^s e^{-H/3}=o(1).
$$
Indeed both the integer and analytic entries are bounded by $M$, and a difference of powers bounds their difference by $dM e^{-H/3}$. Each product in the determinant telescopes.

Divide the analytic determinant by the Vandermonde product of the $s$ values of $v$. The result is the determinant of the divided differences of orders $0,\ldots,s-1$, each taken at the first one more than its order of these values. This follows by triangular Newton interpolation. Each divided difference of order $a$ is bounded by the supremum of $|f_{ij}^{(a)}|/a!$ on the interval since the functions are real there. Cauchy's estimate on disks of radius $\lambda/10$ gives the bound $M(10/\lambda)^a$. Restoring the Vandermonde product bounds the analytic determinant by
$$
                      s! M^s (20q)^h=o(1).
$$
Indeed $\log(s!)=o(h)$ and $3d\lambda s/h\to12/c$. The integer determinant must vanish.

If there are fewer than $s$ points we are done. Otherwise the vanishing of every such determinant gives a polynomial $P(x,y)$ of total degree at most $d$ vanishing on all the integer pairs in the interval. Normalize its largest coefficient in absolute value to one.

## Interpolation at real points

Define $G(v)=P(e^v,e^v b(v))$. It satisfies $|G|\le sM$ on the disk of radius $r$ about $v_0$. At each of our real points $|G|\le sdM e^{-H/3}\le e^{-H/4}$ by (1). Suppose there are at least $m=\lceil100\lambda^2\rceil$ points and choose $m$ of them.

Interpolate $G$ at the chosen nodes. On $|v-v_0|\le r/4$, the interpolation polynomial is bounded by
$$
                        m e^{-H/4}(2r e^{2\lambda})^{m-1}
$$
by the separation of the nodes and the Lagrange formula. The remainder there has bound
$$
              2sM\left(\frac{1/4+5q}{1-5q}\right)^m .
$$
Indeed in the contour formula for the remainder on $|z-v_0|=r$, each factor $(v-v_a)/(z-v_a)$ for a node $v_a$ has this ratio as an upper bound in modulus, and $|z-v|\ge3r/4$. Since the ratio is below $1/3$, the two bounds together give
$$
                     \sup_{|v-v_0|\le r/4}|G(v)|\le e^{-10\lambda^2}.
                                                                    \tag{2}
$$

## Interpolation on vertical translates

The function $e^v$ is periodic in the imaginary direction. The other factor $b(v)$ is within $O(e^{-\lambda/4})$ of a linear function of slope $-2$ on the entire disk. These two facts give a lower bound incompatible with (2).

For $0\le a\le d$ set $u_a=v_0+a/d$, $x_a=e^{u_a}$. For each $a$, the points
$$
                       u_a+2\pi\mathrm i\,l,\qquad 0\le l\le d
$$
lie in the disk of radius $r/4$ for all sufficiently large $\lambda$, because $2\pi c<1/20$. Their exponentials all equal $x_a$. The $d+1$ numbers $t_l=b(u_a+2\pi\mathrm i\,l)$ have modulus at most $C\lambda$ for an absolute $C$, and mutual distances at least one by (1) of [the analytic comparison](CONTOUR.md).

By (2) the polynomial in $t$ given by $P(x_a,x_a t)$ is bounded by $e^{-10\lambda^2}$ at all these $t_l$. Its coefficients are therefore bounded by
$$
                 (d+1)(1+C\lambda)^d e^{-10\lambda^2}.
$$
For each Lagrange basis polynomial the denominator has modulus at least one, and the sum of absolute coefficients of its numerator is at most $(1+C\lambda)^d$. Since $x_a\ge1$, the same bound holds for the coefficients in $y$ of $P(x_a,y)$.

Now interpolate those coefficients as polynomials in $x$ at $x_0,\ldots,x_d$. These nodes are at most $e^{2\lambda}$ and spaced by at least $e^{v_0}/d>1$. Thus every coefficient of $P$ has absolute value at most
$$
             (d+1)^2(1+C\lambda)^d(1+e^{2\lambda})^d e^{-10\lambda^2}<1.
$$
This contradicts normalization. Hence there are fewer than $m$ points per interval. In particular (1) has $O(\lambda^2)$ solutions over the whole window.

## Passing to rows

For each sufficiently large $k$ choose $\lambda$ to be the unique power of $4/3$ with $3\lambda/4<\log k\le\lambda$, and write $T(k)=T_\lambda(k)$. This makes a single rule independent of $X$. The comparison theorem gives
$$
 T(k)=k^2-2k(\log k+\gamma-1)+o(k).
$$
In particular $T$ is eventually strictly increasing, with consecutive differences asymptotic to $2k$ even across changes of window. For large $n$ let $j$ be the unique large integer satisfying
$$
                             T(j-1)\le n<T(j).
$$
Unless (1) holds for one of $k=j-1,j$ with $y=n-k^2$, both neighbors are strictly smaller than $R(n,j)$. Indeed $j\sim\sqrt n$ places both comparisons inside the row. [Strict log-concavity](CONCAVITY.md) then gives a unique maximum at $j$.

The relevant $k$ for $n\le X$ are at most $X$. Summing the estimates $O(\lambda^2)$ over the powers $\lambda\le(4/3)\log X$ is a geometric sum of order $O((\log X)^2)$. Bounded initial rows do not affect the result. This proves the claim.
