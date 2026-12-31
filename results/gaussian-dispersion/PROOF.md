# When increasing Gaussian correlation shrinks a quantile interval

**Conjecture 4.3 is false in every dimension $n\ge3$.** Both correlations can be strictly inside the admissible interval, arbitrarily close to its lower endpoint. The comparison does hold in dimension two, and in every dimension if both correlations are nonnegative.

Xuan Leng, Jinsen Zhuang and Taizhong Hu ask in [Conjecture 4.3, p. 152](https://doi.org/10.1017/S0269964815000327) whether the maximum of a normal vector with fixed mean vector $\mu$ and covariance

$$
\Sigma_\rho=(1-\rho)I+\rho\mathbf1\mathbf1^T,\qquad
\rho_*=-1/(n-1)\le\rho\le1,
$$

increases in dispersive order with $\rho$. The two vectors have the **same** $\mu$. Its coordinates need not coincide. Write $F_\rho$ for the distribution function of the maximum and $Q_\rho$ for its quantile function. The conjecture requires that for every $0<p<q<1$ the difference $Q_\rho(q)-Q_\rho(p)$ be nondecreasing in $\rho$.

For a specific counterexample take $n=3$, $\mu=(-150000,0,0)$ and $\rho_j=(-1+j\,10^{-32})/2$ for $j=1,2$. Set $p=F_{\rho_1}((-150000+8/10^5)/3)$ and $q=F_{\rho_1}((-150000+9/10^5)/3)$. At $\rho_2$ the gap is strictly less than $1/300000$, its value at $\rho_1$. [Explicit estimates](EXPLICIT.md) verify these parameters. We first give a separate existence proof that explains the reversal and works in all higher dimensions.

## The speed of a quantile

In the open correlation interval let $f_\rho$ be the joint density. For $j=1,2$ form $B_j(x)$ by choosing $j$ coordinates, setting those coordinates to $x$, integrating $f_\rho$ over the remaining coordinates up to $x$ with ordinary coordinate measure, and summing over all unordered choices. An integral with no free coordinates means evaluation. Then

$$
\partial_x F_\rho(x)=B_1(x)>0,\qquad
\partial_\rho F_\rho(x)=B_2(x).
$$

The first identity follows by differentiating the upper limits. For the second put $K=\Sigma_\rho^{-1}$, $z=u-\mu$ and $H=\mathbf1\mathbf1^T-I$. Differentiating the density gives

$$
\frac{\partial_\rho f_\rho(u)}{f_\rho(u)}
=\tfrac12(z^TKHKz-\mathrm{tr}(KH))
=\sum_{i<j}\big((Kz)_i(Kz)_j-K_{ij}\big)
=\frac{1}{f_\rho(u)}\sum_{i<j}\partial_i\partial_j f_\rho(u).
$$

Integrating each mixed derivative gives its two-coordinate face. All differentiations and integrations are justified locally by polynomial times Gaussian bounds, uniform on compact interior correlation intervals. In particular the derivatives are continuous and the terms at minus infinity vanish.

Define $R_\rho(x)=B_2(x)/B_1(x)$. Implicit differentiation gives

$$
\partial_\rho Q_\rho(p)=-R_\rho(Q_\rho(p)).
$$

Consequently it suffices to find $x_1<x_2$ with $R_\rho(x_1)<R_\rho(x_2)$. The gap at the **fixed** probabilities $F_\rho(x_i)$ then has negative derivative and strictly shrinks for every sufficiently small positive increment. Equivalently, choose $c$ strictly between these ratios. The two derivatives of $F_{\rho+h}(x_i-ch)$ at $h=0$ have signs $-$ and $+$ respectively, trapping the new quantiles strictly inside the translated interval.

## A slice near the lower endpoint

Fix $n\ge3$, put $D=1-\rho_*=n/(n-1)$ and choose a finite parameter $a>0$. Use

$$
\mu=(-Da,0,\ldots,0),\qquad x=x(t)=(-Da+t/a)/n,\qquad t>0.
$$

We first let $\rho\downarrow\rho_*$ with $a$ fixed. Write $d=1-\rho$, $\delta=1+(n-1)\rho$ and take $\rho<0$. On a face with $k=n-j$ free coordinates introduce $y_i=a(x-u_i)$, with all fixed $y_i=0$, and put $s=\sum_i y_i$. Since $K=d^{-1}(I-\rho\mathbf1\mathbf1^T/\delta)$ and $\sum_i z_i=(t-s)/a$, the density times the face measure becomes

$$
C a^{-k}\exp[-\lambda(s-t)^2]\exp[xs/(ad)]
\exp\left[\frac{D}{d}y_1-\frac{\sum_i y_i^2}{2a^2d}\right]\,dy,
\qquad \lambda=\frac{-\rho}{2d\delta a^2}.
$$

Here $C$ depends on $x,a,\rho$ but is identical for every face, and $dy$ uses only the free coordinates. In particular the factor $\exp[xs/(ad)]$ must be retained before taking the limit.

Let $G_{k,a,\rho}(s)$ be the sum over free sets of size $k$ of the integrals of the last exponential on the simplex $y\ge0,\ \sum y_i=s$. Use coordinate measure after eliminating one free coordinate. The change to that measure times $ds$ has Jacobian one. For $k=1$ simply evaluate at the point. Thus

$$
B_j(x)=C a^{-k}\int_0^\infty e^{-\lambda(s-t)^2}e^{xs/(ad)}
G_{k,a,\rho}(s)\,ds .
$$

As $\lambda\to\infty$, multiplying the integral by $\sqrt{\lambda/\pi}$ gives the limit $e^{xt/(aD)}G_{k,a,\rho_*}(t)$. Indeed, scaling the simplex by $s$ gives a factor $s^{k-1}$ and joint continuity near $(t,\rho_*)$. Uniformly near the endpoint the factor after the Gaussian is bounded by $C'(1+s^{n-1})e^{C's}$ for $s\ge0$. After $s=t+v/\sqrt\lambda$ and extension by zero for $s<0$, this yields an integrable majorant against $e^{-v^2}dv$ for $\lambda\ge1$. Since $t>0$, every fixed $v$ is eventually in the integration domain.

The common tilt cancels. Both limiting integrals are positive. Hence

$$
\lim_{\rho\downarrow\rho_*}R_\rho(x(t))/a
=\frac{G_{n-2,a,\rho_*}(t)}{G_{n-1,a,\rho_*}(t)}.
$$

## The ratio turns upward

Next let $a\to\infty$. On each fixed simplex the integrand converges uniformly to $e^{y_1}$. The free sets omitting index $1$ contribute the volume of the simplex each. For a free set containing $1$, the integral is $e^t$ at $k=1$, and each added free coordinate integrates the previous answer from $0$ to $t$. Thus the limiting sums are

$$
g_k(t)=\binom{n-1}{k}\frac{t^{k-1}}{(k-1)!}
+\binom{n-1}{k-1}\left(e^t-\sum_{\ell=0}^{k-2}\frac{t^\ell}{\ell!}\right),
$$

where the sum is empty at $k=1$. The iterated limit of $R_\rho(x(t))/a$ is $r(t)=g_{n-2}(t)/g_{n-1}(t)$.

In dimension three this is $(e^t+2)/(2(e^t-1)+t)$. In particular $r(8)<r(9)$, since the cross difference is $(2e-3)e^8-2>0$.

In general put $m=n-3$, $h=t^m/m!$ and $E=e^t-\sum_{\ell=0}^{m-1}t^\ell/\ell!$. The numerator is $(m+2)h+(m+2)(m+1)E/2$ and the denominator is $th/(m+1)+(m+2)(E-h)$. Subtracting gives

$$
g_{n-2}(t)-\frac{n-2}{2}g_{n-1}(t)
=\frac{t^{n-3}}{2(n-3)!}\big(n(n-1)-t\big).
$$

The ratio tends to $(n-2)/2$ by exponential dominance, but lies strictly below it for $t>n(n-1)$. Choose any such $t_1$, then a finite $t_2>t_1$ with $r(t_2)>r(t_1)$.

The strict inequality persists first for the two endpoint slice ratios with the same sufficiently large **finite** $a$, then for the two face ratios with that $a$ and the same interior $\rho$ sufficiently close to $\rho_*$. Since $x(t_1)<x(t_2)$, the quantile argument above now gives a reversal. Both correlations can be taken in any prescribed right neighborhood of $\rho_*$, with the same mean vector at both. No quantile at probability zero or at a singular covariance was used.

## Two ranges where the order holds

For $n=2$, divide $B_1$ by $B_2=f_\rho(x,x)$. Shifting the one free coordinate down by $y$ on each face gives

$$
\frac{1}{R_\rho(x)}
=\sum_{i=1}^2\int_0^\infty
\exp\left(y[K(x\mathbf1-\mu)]_i-y^2K_{ii}/2\right)\,dy.
$$

This is strictly increasing in $x$ since $K\mathbf1=\mathbf1/(1+\rho)$. So $R_\rho$ decreases and every quantile gap increases.

For arbitrary $n\ge2$ and $0\le\rho<1$, represent the coordinates as $\mu_i+\sqrt d\,Z_i+V$, with independent standard normal $Z_i$ and an independent $V\sim N(0,\rho)$, taking $V=0$ when $\rho=0$. Define

$$
P_i(t)=\Phi((t-\mu_i)/\sqrt d),\qquad
w_i(t)=P_i'(t)/P_i(t),\qquad
A(t)=\Big(\prod_i P_i(t)\Big)\sum_i w_i(t),\qquad
b(t)=\frac{\sum_{i<j}w_i(t)w_j(t)}{\sum_i w_i(t)}.
$$

Each $w_i$ is positive and strictly decreasing. Indeed the derivative of $\phi(z)/\Phi(z)$ is negative since $z\Phi(z)+\phi(z)=\int_{-\infty}^z(z-u)\phi(u)\,du>0$, with $\phi,\Phi$ the standard normal density and CDF. The ratio defining $b$ is strictly increasing in each weight separately. If the other weights have sum $S$ and pair sum $T$, its partial derivative is $(S^2-T)/(\sum_i w_i)^2>0$. Thus $b$ strictly decreases in $t$.

Conditioning on $V$ in the face integrals gives $B_1(x)=\mathbb E A(x-V)$ and $B_2(x)=\mathbb E[A(x-V)b(x-V)]$. At $\rho=0$ this proves the claim directly. Otherwise $R_\rho(x)$ is the average of $b(t)$ under the probability density proportional to $A(t)\exp(-(x-t)^2/(2\rho))$. Increasing $x$ from $x_1$ to $x_2$ multiplies that density by a positive constant times $\exp((x_2-x_1)t/\rho)$. The new density crosses the old one once, from below. Subtract the value of $b$ at the crossing when integrating against their difference. The integral is strictly negative. This proves the required decrease of $R_\rho$ and hence the gap comparison.

Finally the comparisons extend to admissible endpoints by continuity. Coupling by the positive semidefinite square roots of the covariance matrices gives almost sure convergence of the maxima. At every endpoint the maximum has no atom, since each coordinate has a continuous law. Its support is an interval, being the closure of the continuous image of the Gaussian affine support. The CDF therefore increases strictly through every interior probability level, which gives convergence of the corresponding quantiles.
