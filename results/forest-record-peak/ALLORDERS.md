# Locating a crossing to any fixed order

Write $F(n,k)$ for the sign test in [the crossing theorem](CROSSING.md), comparing $R(n,k+1)$ with $R(n,k)$. Put $a(k)=\log k+\gamma-1$.

**Theorem.** There are polynomials $p_j$ in one variable such that for every fixed positive integer $H$ the function
$$
 Q_H(k)=k^2-2ka(k)+\sum_{j=1}^{H+1} k^{1-j}p_j(\log k)
$$
has the following properties for all sufficiently large integer $k$.

* For integers $n\ge k+1$, $F(n,k)$ has the strict sign of $n-Q_H(k)$ whenever $|n-Q_H(k)|\ge k^{-H}$.
* In particular a tied comparison can only occur in the open interval of radius $k^{-H}$ about $Q_H(k)$. The first order $m_k$ with mode at least $k+1$, for any choice of a mode in each row, is $\lceil Q_H(k)+\eta_k\rceil$ for some $|\eta_k|< k^{-H}$.

The coefficients are obtained by finite power series operations below. In particular $p_1(\log k)=a(k)^2+3a(k)-1+\zeta(2)$, in agreement with the [second approximation](EXCEPTIONS.md). A consequence for the number of ties is given [separately](SPARSE.md).

## Fixed powers of the logarithm

Write $L=-\log(1-x)$, $D=L/x-1$ and $C=(1-x)^{-2}\exp(-D)$ as in [the coefficient proof](PROOF.md). For fixed nonnegative integers $b,c$ and any nonnegative integer $m$,
$$
 [x^k]C D^b L^c
     =\sum_{j=0}^m k^{-j}P_j(\log k)
                +O(k^{-m-1}(1+\log k)^A)                         \tag{1}
$$
for some polynomials $P_j$ and a constant $A$ depending only on $b,c,m$. We give the details to ensure control at arbitrarily high order.

Use
$$
       C=\frac{e}{1-x}\exp\left(-\frac{(1-x)L}{x}\right).
$$
Expand the exponential through degree $m+3$ in its argument. After multiplication by $eD^b L^c/(1-x)$ the remainder has a continuous extension to the closed unit disk and has $m+1$ continuous derivatives along its boundary. Indeed near one put $z=1-x$. The remainder of the exponential is $(zL/x)^{m+4}$ times an analytic function of $zL/x$ bounded with all fixed derivatives near zero. By the product and chain rules the derivative of order $l\le m+1$ of the full remainder is $O(|z|^{m+3-l}(1+|\log|z||)^{A'})$ there. The logarithm is the analytic branch in the open disk with $L(0)=0$, and the apparent singularity at zero is removable. There are no other boundary singularities. Its coefficient is therefore $O(k^{-m-1})$ by passage to the boundary in Cauchy's formula and integration by parts $m+1$ times.

For a retained term expand the finite powers of $D$ and $1-x$. We need only finitely many fixed shifts $h=k+O(1)$ of
$$
       [x^h]\frac{L^q}{1-x}
       =q![v^q]\prod_{i=1}^h(1+v/i)
       =q![v^q]\exp\left(\sum_{\nu=1}^q
            \frac{(-1)^{\nu-1}}{\nu}H_h^{(\nu)}v^\nu\right),
                    \qquad H_h^{(\nu)}=\sum_{i=1}^h i^{-\nu}.    \tag{2}
$$
The first equality is the binomial series for $(1-x)^{-1-v}$. Negative powers of $x$ in the finite expressions just shift the index. Each harmonic sum in (2) has an expansion through $h^{-m}$ with error $O(h^{-m-1})$, starting with $\log h+\gamma$ for $\nu=1$ and the constant $\zeta(\nu)$ otherwise. For example subtract the indicated leading term. The result tends to zero and its forward difference is a power series in $1/h$ starting in degree at least two. Subtract successive multiples of $h^{-1},\ldots,h^{-m}$ to cancel degrees two through $m+1$, using $(h+1)^{-i}-h^{-i}=-i h^{-i-1}+O(h^{-i-2})$. Summing the remaining $O(h^{-m-2})$ differences to infinity proves the claimed error. Re-expansion of the fixed shifts now gives (1).

In particular the constant-order polynomials in (1) for $C,CL,CD$ are respectively $e,e(\log k+\gamma),e(\log k+\gamma-1)$. The terms of positive degree in the exponential expansion carry a factor $1-x$ relative to the leading denominator, so differences of the fixed shifts remove the constant-order polynomials.

## The sign test in a window

Take $z=\log k$, $u=1/k$ and $n=k^2+k\alpha$, with $|\alpha|\le 10(1+z)$. Define
$$
        W=e^D(1-D/n)^{n-k-2},\qquad
        Y=(1-u)D+(1+u)L-uDL.
$$
Then equation (1) of the crossing theorem gives
$$
             F(n,k)/k=\alpha-1+\frac{[x^k]CWY}{[x^k]CW}.          \tag{3}
$$
The right side also makes sense for real $n$ here for large $k$. We need only the integer comparisons.

At each fixed order $m$, $W$ has an expansion in powers of $u$ through degree $m$, with constant term one and the other coefficients polynomials in $\alpha,D$. The error in the sum of absolute coefficients through degree $k$ in $x$ is $O(k^{-m-1}(1+z)^A)$ for some fixed $A$. To verify this, use the submultiplicative norm $\sum_{i=0}^k |[x^i]f|$ in the truncated series ring, where $\|D\|,\|L\|=O(1+z)$. Start with
$$
       \log W=\frac{k+2}{n}D-(n-k-2)\sum_{\nu\ge2}\frac{D^\nu}{\nu n^\nu}.
$$
Here $1/n=u^2/(1+u\alpha)$. The terms $\nu\ge m+2$ have total norm $O(k^{-2m-2}(1+z)^{m+2})$, by a geometric bound. Each retained coefficient of $D^\nu$ is a nonnegative power of $u$ times a polynomial in $u,\alpha$ divided by a fixed power of $1+u\alpha$. Taylor expansion on $|u\alpha|\le1/2$ gives the required error bound after truncation. Finally $\|\log W\|=O((1+z)/k)$, so exponentiation and truncation preserve an error of the stated form.

The coefficients of $C$ are bounded by $e$, since $(1-x)C=\exp(L-D)$ has nonnegative coefficients summing to $e$. Thus the error bound applies after extracting $[x^k]CW$ or $[x^k]CWY$, enlarging $A$ for the latter. Use (1) on all retained terms. The leading denominator is $e$, and the leading numerator is $e(2z+2\gamma-1)$. Dividing the expansions yields polynomials $G_i$ with
$$
       F(n,k)/k=\alpha+2(z+\gamma-1)+
            \sum_{i=1}^m u^i G_i(z,\alpha)
                    +O(k^{-m-1}(1+z)^A) .                          \tag{4}
$$
The exponent $A$ may change at each fixed order. Coefficients at earlier orders are unchanged by further expansion.

## The recursive predictor

In the polynomial part of (4) substitute
$$
       \alpha_*=-2(z+\gamma-1)+\sum_{j=1}^m u^j p_j(z).
$$
Choose $p_j$ successively to annul the coefficient of $u^j$. The new unknown always enters that coefficient with multiplier one. For $m=H+1$ this gives $k^2+k\alpha_*=Q_H(k)$. To check the first coefficient directly, take an integer $n$ within one of $k^2-2ka(k)$. Formula (2) of [the refinement](REFINEMENT.md) with $H_{k+1}-1=a(k)+3/(2k)+O(k^{-2})$ gives
$$
           F(n,k)=n-(k-a(k))^2-3a(k)+1-\zeta(2)+o(1).
$$
Equation (4) at order one gives $F(n,k)=n-k^2+2ka(k)-p_1(\log k)+o(1)$ in the same range. The two expressions identify the polynomial since their difference tends to zero.

For $m=H+1$ the polynomial part of (4) evaluated at $\alpha_*$ is $O(k^{-m-1}(1+z)^{A'})$. Its derivative in $\alpha$ is $1+o(1)$ uniformly throughout the window, since all higher coefficients are fixed polynomials. Hence for the integer comparisons there,
$$
             F(n,k)=(1+o(1))(n-Q_H(k))+o(k^{-H}).
$$
This gives the strict sign as asserted. The window includes integers on both sides of the crossing. The [single-crossing property](CROSSING.md) propagates their strict signs outside the window. For large $k$ an integer $n$ below $k+1$ cannot have mode at least $k+1$. Above that cutoff, strict log-concavity makes the two strict signs force all modes respectively at most $k$ or at least $k+1$. There is at most one integer in the open uncertainty interval, and either decision there is represented by a shift of absolute value strictly below $k^{-H}$ inside the ceiling. This proves the theorem.
