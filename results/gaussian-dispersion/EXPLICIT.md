# An interior reversal for the maximum

Let $X\sim N((-A,0,0),(1-\rho)I+\rho\mathbf1\mathbf1^T)$, and let
$F_\rho,Q_\rho$ be the CDF and quantile of $\max_i X_i$. Take
$$
 a=10^5,\quad A=3a/2,\qquad \rho_j=(-1+j10^{-32})/2\quad(j=1,2).
$$
Set $x_t=(-A+t/a)/3$ and $p_T=F_{\rho_1}(x_T)$ for $T=8,9$.
Then
$$
 Q_{\rho_2}(p_9)-Q_{\rho_2}(p_8)<x_9-x_8=1/(3a).
$$

Both covariance matrices are positive definite. Throughout the closed interval between them, the everywhere positive density gives $0<p_8<p_9<1$. The [face derivative formulas](PROOF.md) and the implicit function theorem apply.

Write $R=\partial_\rho F_\rho/\partial_x F_\rho$, so $\partial_\rho Q_\rho=-R$
at the quantile. The Gaussian density satisfies
$\partial_\rho f=\sum_{i<j}\partial_i\partial_j f$ (differentiate its Fourier transform).
Thus $R$ is the sum of the three edge integrals divided by the sum of the
three face integrals on $X_i\le x$, using coordinate measures.

Put $d=1-\rho,\ \delta=1+2\rho,\ b=3/(3-\delta),\ c=1/(6a^2\delta)$.
For $y_i=a(x_t-X_i),\ s=\sum y_i$, the centered vector has orthogonal
parts $A(e_1-\mathbf1/3)-(y-s\mathbf1/3)/a$ and
$(t-s)\mathbf1/(3a)$. Up to a constant the density is
$$
 g(s)h(y)=
 \exp[-c(s-t)^2-bs/3+s^2/(6a^2d)]\,
 \exp[by_1-\|y\|^2/(2a^2d)] .
$$
In particular the common tilt includes $-bs/3$.
With $e_i$ the coordinate vectors, set
$$
 N(s)=\sum_i h(se_i),\qquad
 D(s)=s\sum_{i<j}\int_0^1 h(s(ue_i+(1-u)e_j))\,du .
$$
Then $R(x_t,\rho)/a=\int_0^\infty gN/\int_0^\infty gD$.
Replacing $h$ by $e^{y_1}$ at $s=T$ gives
$N_T=e^T+2,\ D_T=2(e^T-1)+T$.

For $\rho_1\le\rho\le\rho_2,\ |t-T|\le10^{-7}$, put $v=s-t$.
On $|v|\le10^{-7}$ each of $N/N_T,D/D_T$ lies between
$e^{\pm5\cdot10^{-7}}$. Indeed, along each unit-simplex ray the absolute
log error, including the possible Jacobian, is at most
$$
 |s-T|+(b-1)s+s^2/(2a^2d)+|\log(s/T)|<5\cdot10^{-7}
$$
since $7<s<10,\ b-1<10^{-31},\ d>1$.
The integral $G$ of $g$ on this strip exceeds $10^{-12}e^{-8}$
by restricting to $0\le v\le10^{-12}$, as $10^{20}<c<10^{22}$.
Off the strip,
$$
 g(N+D)\le3(1+s)e^{2s+s^2-cv^2}
 \le e^{300+5v^2-cv^2}\le e^{-100-|v|}
$$
Indeed, with $w=|v|$ and $s\le10+w$, we have $\log(3(1+s))+2s+s^2\le133+23w+w^2<300+5w^2$. Also $(10^{20}-5)w^2-w>400$ for $w\ge10^{-7}$ by evaluation and monotonicity. Hence the tail is at most $2e^{-100}<10^{-10}G$.
Both integrals divided by their respective $GN_T,GD_T$ are therefore
between $e^{\pm10^{-6}}$, giving
$$
 \left|R/a-L_T\right|<2\cdot10^{-6},\qquad
 L_T=N_T/D_T=\tfrac12-\frac{T-6}{4(e^T-1)+2T}.
$$

Writing $E=e^8$, $5/2<e<3$ gives
$$
 L_9-L_8=\frac{(4e-6)E-4}{(2E+6)(4eE+14)}
 >\frac1{13E}>10^{-5}.
$$
For the first inequality, cross multiplication leaves $(44e-78)E^2-(24e+80)E-84>0$, which follows from $32E^2-152E-84>0$ since $E>6$. For the second, $13\cdot3^8<10^5$.

Finally $t_T(\rho)=a(3Q_\rho(p_T)+A)$ starts at $T$ and has
$|t_T'|=3aR<3a^2$ while in its strip. Since
$3a^2(\rho_2-\rho_1)<10^{-7}$, integration up to a hypothetical first exit gives displacement strictly smaller than the strip width. Neither path can exit.
Thus $R$ is strictly larger at the upper quantile throughout, proving
the claimed contraction by integration.
