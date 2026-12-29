# Two nonreal critical points for Jacobi differential orthogonality

The [conjecture immediately after Theorem 5.1, p. 10](https://arxiv.org/pdf/1303.2479#page=10)
in *Orthogonality with respect to a Jacobi differential operator and
applications* asks whether the critical points remain simple, in
$[-1,1]$, and interlacing the zeros of the ordinary orthogonal
polynomial for higher denominator degree. The following counterexample
uses $n=7>2m+1=5$, so it also lies in the stricter index range of
[Theorem 3.1](https://arxiv.org/pdf/1303.2479#page=5).

Take $\alpha=\beta=0,\ m=2,\ a=1/10000$, and
$$
          d\mu(x)=\frac{dx}{x^2+a^2},\qquad -1\le x\le1 .
$$
This is a finite positive measure in the source's $\mathcal P_2(0,0)$
with a strictly positive quadratic denominator. Let $L_7$ denote
the degree-seven monic orthogonal polynomial for $\mu$, and write
$p_j$ for the monic classical Legendre polynomials. By
[the operator (1.2)](https://arxiv.org/pdf/1303.2479#page=1) and
[the defining equations (1.5) and (1.6)](https://arxiv.org/pdf/1303.2479#page=2),
the differential polynomial is determined up to an additive constant by
$$
             \mathcal L Q_7=-56 L_7,\qquad
             \mathcal L f=((1-x^2)f')'.
$$
We take the odd representative below, which fixes $\zeta_7=0$.
For any prescribed $\zeta_7\in\mathbb C$ subtract the value there,
as in [equations (2.6)–(2.8)](https://arxiv.org/pdf/1303.2479#page=4).
This shift preserves the differential equation, monicity, and every
critical point.

## A rational bound on the single coefficient

Symmetry makes $L_7$ odd. For $\deg q\le4$,
$\int_{-1}^1 L_7 q\,dx=\int L_7 q(x)(x^2+a^2)\,d\mu=0$.
Consequently
$$
 L_7=p_7+C p_5,\quad
 p_7=x^7-\frac{21}{13}x^5+\frac{105}{143}x^3-\frac{35}{429}x,
 \qquad p_5=x^5-\frac{10}{9}x^3+\frac5{21}x .
$$
Testing against $x$ for $\mu$ gives $C=-I_7(a)/I_5(a)$, where
$$
       I_j(a)=\int_0^1 \frac{p_j(x)}x \frac{x^2}{x^2+a^2}\,dx .
$$
Direct integration gives $I_5(0)=64/945$ and $I_7(0)=-256/15015$.
Both $p_j(x)/x$ have sums of absolute coefficients less than four.
Splitting the integral at $a$ therefore gives
$$
 |I_j(a)-I_j(0)|
 \le4\int_0^1\frac{a^2}{x^2+a^2}\,dx
 \le4\left(a+\int_a^1\frac{a^2}{x^2}\,dx\right)<8a .
$$
In particular $I_5(a)>0$ and
$$
                  C>\frac{256/15015-8a}{64/945+8a}
                    >\frac{105}{572}.                         \tag{1}
$$

## The critical points

Direct substitution gives $\mathcal L p_j=-j(j+1)p_j$. Hence
$Q_7=p_7+(56/30)C p_5+\mathrm{constant}$ and
$$
             Q_7'(0)=-\frac{35}{429}+\frac{56}{30}\frac5{21}C
                     =-\frac{35}{429}+\frac49 C>0
$$
by (1). The derivative is an even sextic with positive leading
coefficient. On writing $x=iy$, it is positive at $y=0$
and tends to $-\infty$ for real $y\to+\infty$. It therefore has
a nonzero imaginary conjugate pair. This alone disproves the proposed
location and interlacing.

In fact the other four critical points are simple and interior.
The displayed classical expansion of $Q_7$ gives
$\int_{-1}^1 Q_7'(x)(1-x^2)q(x)\,dx=0$ for every $\deg q\le3$
by integration by parts. Indeed $((1-x^2)q)'$ has degree at most
four, its integral vanishes, and the boundary term is zero. Thus
$Q_7'$ has at least four sign changes in $(-1,1)$,
by testing with the product of its sign-change factors if necessary.
All six roots are now accounted for and simple.

This finite-degree counterexample is independent of the normalization
point used for $Q_7$. It gives no claim of eventual failure along a
fixed sequence of increasing degrees. The [exact arithmetic check](verify.py)
verifies the polynomial identities, moments, inequalities and threshold.
