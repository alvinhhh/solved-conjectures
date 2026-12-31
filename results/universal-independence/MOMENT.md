# Exact Charlier moments for the central weight

All vectors and products in this section are indexed by the light bins. Let $L_b$ be independent Poisson variables of means $\lambda_b=r_b\Lambda$, where $r_b>0$, and write $X_b=(L_b-\lambda_b)/\sqrt{\lambda_b}$. For a multi-index $j$, put $|j|=\sum_b j_b$, $j!=\prod_b j_b!$ and $v^j=\prod_b v_b^{j_b}$, with zero powers equal to one. Use the normalization
$$
C_k(x;\lambda)=\sum_{i=0}^k(-1)^{k-i}\binom{k}{i}\frac{(x)_i}{\lambda^i},
$$
where $(x)_i$ is the falling factorial.

**Lemma.** Fix $s\ge 1$, $T>0$, $0<\kappa<1$ and $r$. Suppose $\sum_b r_b w_b^2\le 1$ and put
$$
\omega=\frac{(1-\kappa)s!}{T^{2s}\Lambda^s}.
$$
For all sufficiently large $\Lambda$ there is a smooth function $\Phi$ on the entire standardized coordinate space such that $\phi(L)=\Phi(X)$ satisfies
$$
\mathbb E\!\left[\phi(L)\prod_b C_{j_b}(L_b;\lambda_b)\right]
=\mathbf 1_{\{j=0\}}-\omega\prod_b(Tw_b)^{j_b},
\qquad |j|\le 2s.
$$
One can take $\kappa/4\le\Phi\le M$ and $\|\nabla\Phi\|\le M$ with $M$ and the threshold for $\Lambda$ independent of $w$. These bounds and the threshold can also be chosen uniformly over any fixed finite family of $r$. In particular, the central mass is exactly $1-\omega$.

**Proof.** Let $v_b=\sqrt{r_b}\,w_b$, so $\|v\|\le 1$. Define the standardized polynomials
$$
P_{j,\Lambda}(x)=\prod_b\lambda_b^{j_b/2}
 C_{j_b}(\lambda_b+\sqrt{\lambda_b}\,x_b;\lambda_b).
$$
Multiplying the desired equations by $\prod_b\lambda_b^{j_b/2}$ gives the target moments
$$
m_{j,\Lambda}=\mathbf 1_{\{j=0\}}
 -(1-\kappa)s!\,(T\sqrt\Lambda)^{|j|-2s}v^j.
\tag{1}
$$
Thus only degree $2s$ has a nonvanishing limiting correction. Write $\mathrm{He}_k$ for the monic probabilists' Hermite polynomials, defined by
$$
e^{zx-z^2/2}=\sum_{k\ge0}\mathrm{He}_k(x)\frac{z^k}{k!},
\qquad \mathrm{He}_j(x)=\prod_b\mathrm{He}_{j_b}(x_b)
$$
in the multivariate notation. The falling factorial expansion gives
$$
\sum_{k\ge0}\lambda^{k/2}C_k(\lambda+\sqrt\lambda\,x;\lambda)
 \frac{z^k}{k!}
=e^{-\sqrt\lambda z}(1+z/\sqrt\lambda)^{\lambda+\sqrt\lambda\,x}.
$$
The logarithm on the right starts with $xz-z^2/2$, with an additional $-xz^2/(2\sqrt\lambda)$ and coefficients of order $O(\lambda^{-1/2})$ in each fixed higher degree, coefficientwise in $x$. Exponentiating through degree $2s$ gives
$$
P_{j,\Lambda}=\mathrm{He}_j+O(\Lambda^{-1/2})
\tag{2}
$$
coefficientwise in the space of polynomials of degree at most $2s$.

**The one-dimensional defect.** Let $U$ be a standard normal variable. Taking expectations of the product of two Hermite generating functions gives $e^{zt}$ for parameters $z,t$. Hence $\mathbb E[\mathrm{He}_k(U)\mathrm{He}_l(U)]=k!\mathbf 1_{\{k=l\}}$. In particular $\mathrm{He}_s$ is orthogonal to all lower degrees. Its $s$ roots $q_1,\ldots,q_s$ are real and simple. Indeed, if there were fewer than $s$ distinct real sign changes, multiplying by the product of $x-q$ over those sign changes would give a nonzero polynomial of constant sign with zero Gaussian integral.

Let $\ell_i$ be the Lagrange polynomials of degree at most $s-1$ at these roots and put $\pi_i=\mathbb E\ell_i(U)$. Dividing any polynomial $p$ of degree at most $2s-1$ by $\mathrm{He}_s$ gives a quotient of degree at most $s-1$ and a remainder interpolated by $\sum_i p(q_i)\ell_i$. Thus
$$
\mathbb E p(U)=\sum_i\pi_i p(q_i).
$$
Applying this identity to $1$ and $\ell_i^2$ gives $\sum_i\pi_i=1$ and $\pi_i=\mathbb E\ell_i(U)^2>0$. Let $Q$ have masses $\pi_i$ at $q_i$. For any monic $p$ of degree $2s$, the polynomial $p-\mathrm{He}_s^2$ has degree at most $2s-1$. Consequently
$$
\mathbb E p(U)-\mathbb E p(Q)=\mathbb E\mathrm{He}_s(U)^2=s!.
$$
Taking $p=\mathrm{He}_{2s}$ and using exactness in lower degrees yields
$$
\mathbb E e^{zQ-z^2/2}=1-s!\frac{z^{2s}}{(2s)!}+O(z^{2s+1}).
\tag{3}
$$

**A smooth Gaussian weight.** Set
$$
\beta=1-\kappa/2,\qquad
u=\left(\frac{1-\kappa}{\beta}\right)^{1/(2s)}v,
\qquad \delta=1-\|u\|^2.
$$
Here $\delta\ge 1-((1-\kappa)/\beta)^{1/s}>0$. For a standard Gaussian vector $G$ independent of $Q$, consider
$$
V=uQ+(I-uu^{\mathsf T})^{1/2}G.
$$
The density of $V$ relative to the law of $G$ is
$$
R_u(x)=\sum_i\frac{\pi_i}{\sqrt\delta}
 \exp\!\left(\frac{q_i^2}{2}
       -\frac{(u\cdot x-q_i)^2}{2\delta}\right).
\tag{4}
$$
Indeed the conditional covariance has determinant $\delta$ and inverse $I+uu^{\mathsf T}/\delta$, giving (4) by completing the square. This formula gives $R_0=1$ and requires no choice of a unit direction. Every fixed order derivative, including order zero, is uniformly bounded since derivatives of $e^{-y^2/2}$ are bounded and $\delta$ is bounded below. Therefore
$$
\Phi_0(x)=1-\beta+\beta R_u(x)
$$
has the same bounds and is at least $\kappa/2$. Integrating first over the Gaussian part of $V$ gives
$$
\begin{aligned}
\mathbb E\!\left[\Phi_0(G)e^{z\cdot G-\|z\|^2/2}\right]
 &=1-\beta+\beta\,\mathbb E e^{(z\cdot u)Q-(z\cdot u)^2/2}\\
 &=1-(1-\kappa)s!\frac{(z\cdot v)^{2s}}{(2s)!}
   +O(\|z\|^{2s+1})
\end{aligned}
$$
by (3). Comparing coefficients of $z^j/j!$ shows that for $|j|\le 2s$,
$$
\mathbb E[\Phi_0(G)\mathrm{He}_j(G)]
=\mathbf 1_{\{j=0\}}-(1-\kappa)s!\,\mathbf 1_{\{|j|=2s\}}v^j.
\tag{5}
$$

**Correction at finite $\Lambda$.** We give the uniform approximation argument explicitly. The joint moment generating function
$$
\mathbb E e^{z\cdot X}
=\exp\!\left(\sum_b\lambda_b
 (e^{z_b/\sqrt{\lambda_b}}-1-z_b/\sqrt{\lambda_b})\right)
$$
converges to $e^{\|z\|^2/2}$ for every fixed real $z$. Thus $X$ converges in distribution to $G$, and $\mathbb E e^{\|X\|}$ stays bounded by summing the displayed expression over all sign vectors $z$. In particular polynomial tails are uniformly integrable. By (2) and (5),
$$
d_j=m_{j,\Lambda}-\mathbb E[\Phi_0(X)P_{j,\Lambda}(X)]=o(1)
\qquad (|j|\le 2s)
\tag{6}
$$
uniformly in $v$. To see uniformity, from any sequence of admissible $v$ one may extract a convergent subsequence. Along it (4) converges locally uniformly to the formula for the limiting parameter. A continuous cutoff on a large ball then gives convergence of the integrals by weak convergence, with the discarded tails uniformly small by the exponential bound. The right sides of (1) converge along this subsequence to (5) at the limiting parameter, proving (6).

Choose a nonnegative smooth compactly supported function $\chi$ positive on an open ball. Index rows and columns by all multi-indices of degree at most $2s$, including zero, and put
$$
B_{jk}=\mathbb E[\chi(X)P_{j,\Lambda}(X)P_{k,\Lambda}(X)].
$$
By (2) and weak convergence this matrix tends to the Gram matrix of the $\mathrm{He}_j$ under the measure $\chi(x)\,d\mathbb P_G(x)$. The latter is positive definite since the polynomials are linearly independent by their leading monomials and a polynomial vanishing on an open ball vanishes identically. Thus $B^{-1}$ exists and is bounded for all sufficiently large $\Lambda$. With $a=B^{-1}d$, set
$$
\Phi(x)=\Phi_0(x)+\chi(x)\sum_{|k|\le 2s} a_k P_{k,\Lambda}(x).
$$
The correction has supremum norm and gradient supremum norm $o(1)$ uniformly in $v$, by (6), compact support and coefficient convergence. Hence $\Phi\ge\kappa/4$ for large $\Lambda$, with the asserted upper and Lipschitz bounds. Its standardized moments are exactly $m_{j,\Lambda}$ since the correction contributes $(Ba)_j=d_j$. Undoing the scaling proves the lemma. $\square$
