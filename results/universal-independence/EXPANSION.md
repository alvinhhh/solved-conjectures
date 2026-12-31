# Expanding the expected deficit

We use the [moment lemma](MOMENT.md) and the [copy comparison](COPY.md).

Let $\mathcal B$ be the fixed set of light bins, let $m=|\mathcal B|$, and include the heavy bin $h$ as one additional coordinate. Write $\mathbf 1$ for the vector of ones on $\mathcal B\cup\{h\}$. The function $g$, which may depend on $n$, satisfies

$$
|g(k)|\leq 1+|k|_1,\qquad k\in\mathbb N_0^{\mathcal B\cup\{h\}}.
$$

No nonnegativity of $g$ is assumed. Set $\Lambda=n^{1/(s+1)}$, $\varepsilon=\Lambda^{-s}$, and $\lambda_b=r_b\Lambda$. The vectors $r$ range over the fixed finite set from the [rounding step](PROOF.md). Hence there is a fixed $r_->0$ such that $r_b\geq r_-$ for every light bin, including an empty bin. All statements below are for $n$ large enough that $\lambda_b\geq 1$.

Under the baseline law, the $L_b$ are independent $\operatorname{Pois}(\lambda_b)$. For a light multi-index $j$, use

$$
C_k(u;\lambda)=\sum_{a=0}^k(-1)^{k-a}\binom ka\frac{(u)_a}{\lambda^a},
$$

$$
|j|=\sum_bj_b,\qquad j!=\prod_bj_b!,\qquad
\lambda^j=\prod_b\lambda_b^{j_b},\qquad
C_j(L;\lambda)=\prod_b C_{j_b}(L_b;\lambda_b).
$$

The moment weight is a weight $\phi=\phi_n$ with a common bound $\|\phi\|_\infty\leq M$ and

$$
\mathbb E[\phi(L)C_j(L;\lambda)]
=\mathbf 1_{j=0}-\omega\prod_b(Tw_b)^{j_b},
\qquad |j|\leq 2s,
\tag{1}
$$

where

$$
\omega=(1-\kappa)s!\,\frac{\varepsilon}{T^{2s}},\qquad
w_h=0,\qquad w_b\geq0,\qquad \sum_b r_bw_b^2\leq1.
$$

Here and below a zeroth power is one. For fixed parameters the finite family of moment constructions has a common bound $M$. Smoothness and a positive lower bound on $\phi$, needed elsewhere, are not needed for this expansion.

## Shifted comparison and the statement

For a nonnegative vector $x=(x_b)_{b\in\mathcal B\cup\{h\}}$, define

$$
H(z)=\mathbb E\,g\bigl((\operatorname{Pois}(z_b))_{b\in\mathcal B\cup\{h\}}\bigr)
$$

for nonnegative real $z$, with all Poisson variables independent, and define

$$
\Gamma_x(\ell)=\mathbb E\,g\left(
\bigl(\operatorname{Bin}(\ell_b,1/\lambda_b)
       +\operatorname{Pois}(x_b)\bigr)_{b\in\mathcal B},
\operatorname{Pois}(1+x_h)
\right).
\tag{2}
$$

All variables on the right of (2) are independent. Independent extra draw counts $J_b\sim\operatorname{Pois}(d_b)$, added after the baseline counts, give exactly this expression with $x_b=d_b/\lambda_b$: thinning $J_b$ with probability $1/\lambda_b$ gives an independent $\operatorname{Pois}(x_b)$. The weight remains $\phi(L)$, not $\phi(L+J)$. No assumption $d_b=o(1)$ is needed; at $s=1$ the $d_b$ may stay of constant order.

Put $\partial_w=\sum_{b\in\mathcal B}w_b\partial_b$. For every fixed $X<\infty$, uniformly for $x\geq0$ with $|x|_1\leq X$,

$$
\boxed{
\mathbb E[\phi(L)\Gamma_x(L)]
=H(\mathbf1+x)
-\omega\sum_{k=0}^{2s}\frac{T^k}{k!}
                 \partial_w^kH(\mathbf1+x)
+R_n(x),
\qquad
|R_n(x)|\leq C\Lambda^{-s-1/2}.
}
\tag{3}
$$

The constant depends only on $s,m,r_-,X,M$. In particular it is independent of the function $g$, the marginal vector, the sizes of the bins, and the choice of $r$ from its finite set. Dependence on the fixed moment parameters, such as $T$, may enter through $M$.

For the comparison with extra draws, take

$$
l_h=A,\qquad
x_h=\frac{\varepsilon A}{2},\qquad
\eta_n:=\varepsilon^{-1}
\left|x-\frac{\varepsilon}{2}l\right|_1\longrightarrow0,
\tag{4}
$$

where $l$ is the vector of light lower endpoints with the additional coordinate $l_h=A$. Thus (4) includes $x_b=d_b/\lambda_b=(1-o(1))\varepsilon l_b/2$, uniformly over the finitely many light bins. Then

$$
\boxed{
\begin{aligned}
\mathbb E[\phi(L)\Gamma_x(L)]
={}&H(\mathbf1)
+\frac{\varepsilon}{2}
 \left(\sum_{b\in\mathcal B}l_b\partial_bH(\mathbf1)
                    +A\partial_hH(\mathbf1)\right)\\
&-\omega\sum_{k=0}^{2s}\frac{T^k}{k!}\partial_w^kH(\mathbf1)
+\mathcal R_n,\\
|\mathcal R_n|\leq{}&C_T
 \bigl(\Lambda^{-s-1/2}+\varepsilon^2+\varepsilon\eta_n\bigr).
\end{aligned}
}
\tag{5}
$$

The constant in (5) is uniform over the same data, with $s,T,\kappa,A$, the bins, and the bounds on the moment weights fixed. Consequently

$$
\frac{|\mathcal R_n|}{\varepsilon}
\leq C_T\bigl(\Lambda^{-1/2}+\Lambda^{-s}+\eta_n\bigr)
\longrightarrow0.
\tag{6}
$$

If the input bound $\eta_n\to0$ is uniform over the admissible data, (6) is uniform over those data as well. This proves the required $o(\varepsilon)$ estimate also for $s=1$. For reference, the special case with no extra light draws has $x_b=0$ for all light bins and $x_h=\varepsilon A/2$:

$$
\mathbb E[\phi(L)\Gamma(L)]
=H(\mathbf1)+\frac{\varepsilon A}{2}\partial_hH(\mathbf1)
-\omega\sum_{k=0}^{2s}\frac{T^k}{k!}\partial_w^kH(\mathbf1)
+O_T(\Lambda^{-s-1/2}+\varepsilon^2).
\tag{7}
$$

## Proof

The one-coordinate Charlier comparison appears in [the original paper, §7, Step 4, pp. 11–12](https://hexagonmath.org/pdf/2612.07678v1#page=11). We give the product argument and its convergence estimates explicitly, using the linear growth bound from the copy comparison, as in §7, Lemma 15.

For a full multi-index $\alpha$, write $\Delta^\alpha=\prod_b\Delta_b^{\alpha_b}$, where $\Delta_bg(k)=g(k+e_b)-g(k)$. The growth assumption gives

$$
\begin{aligned}
|\Delta^\alpha g(k)|
&\leq\sum_{\beta\leq\alpha}\binom\alpha\beta
                            (1+|k|_1+|\beta|)\\
&=2^{|\alpha|}\left(1+|k|_1+\frac{|\alpha|}{2}\right).
\end{aligned}
\tag{8}
$$

The Poisson series

$$
H(z)=e^{-\sum_bz_b}\sum_{k\geq0}g(k)\frac{z^k}{k!}
\tag{9}
$$

converges absolutely and locally uniformly for complex $z$, by the same linear growth bound. Termwise differentiation, or shifting the Poisson probabilities, therefore gives

$$
\partial^\alpha H(z)=\mathbb E[\Delta^\alpha g(K_z)],
\qquad
|\partial^\alpha H(z)|
\leq 2^{|\alpha|}
       \left(1+|z|_1+\frac{|\alpha|}{2}\right)
\tag{10}
$$

for nonnegative real $z$. In particular all derivatives used below have bounds independent of $g$ and $n$ on the stated compact sets. These facts do not require boundedness of $g$.

The generating function of the normalized Charlier polynomials is

$$
\sum_{j\geq0} C_j(\ell;\lambda)\frac{t^j}{j!}
=e^{-t}(1+t/\lambda)^\ell.
\tag{11}
$$

For $L\sim\operatorname{Pois}(\lambda)$, taking the expectation of the product of two such generating functions gives $\exp(tu/\lambda)$. Independence across bins consequently gives

$$
\mathbb E[C_j(L;\lambda)C_a(L;\lambda)]
=\mathbf1_{j=a}\,j!\lambda^{-j}.
\tag{12}
$$

These polynomials are complete in the product Poisson $L^2$ space. Indeed, if $F\in L^2$ is orthogonal to them all, it is orthogonal to every product of falling factorials. By Cauchy–Schwarz the function

$$
z\longmapsto\mathbb E\left[F(L)\prod_bz_b^{L_b}\right]
$$

is entire: on each compact set its absolute series is bounded by $\|F\|_2(\mathbb E\prod_b|z_b|^{2L_b})^{1/2}$. Its derivatives of all orders at $\mathbf1$ vanish, so it is identically zero. Its coefficients at zero are $F(\ell)\Pr(L=\ell)$, proving $F=0$.

For any function of at most linear growth in the count variables, Poisson summation by parts gives

$$
\mathbb E[C_j(L;\lambda)F(L)]=\mathbb E[\Delta_L^jF(L)].
\tag{13}
$$

To see this directly, use $\mathbb E[(L)_aF(L)]=\lambda^a\mathbb E[F(L+a)]$ in the definition of $C_j$, separately in every coordinate. All expectations are absolutely convergent here.

For brevity put

$$
b_j(x)=\partial_{\mathcal B}^jH(\mathbf1+x),\qquad
B=m+2+X.
$$

Adding one Bernoulli trial in bin $b$ shows that a count difference of $\Gamma_x$ is $1/\lambda_b$ times the corresponding copy difference of $g$. Repeating this identity, using (13), and then thinning each baseline Poisson count yields

$$
\mathbb E[C_j(L;\lambda)\Gamma_x(L)]
=\lambda^{-j}b_j(x).
\tag{14}
$$

The function $\Gamma_x$ belongs to $L^2$; explicitly,

$$
|\Gamma_x(\ell)|\leq2+|x|_1+\sum_b\ell_b/\lambda_b.
$$

Equations (12), (14), and completeness therefore give the Charlier expansion

$$
\Gamma_x(L)=\sum_{j\geq0}\frac{b_j(x)}{j!}C_j(L;\lambda)
\quad\hbox{in }L^2.
\tag{15}
$$

There is also absolute convergence in $L^1$, pointwise at every count vector, and after multiplication by $\phi$. In fact, (10) gives

$$
|b_j(x)|\leq2^{|j|}(B+|j|/2),
\tag{16}
$$

while the definition of $C_j$ and the factorial moments of a Poisson variable give $\mathbb E|C_j(L;\lambda)|\leq2^{|j|}$. Hence

$$
\sum_{j\geq0}\frac{|b_j(x)|}{j!}\mathbb E|C_j(L;\lambda)|
\leq\sum_{j\geq0}\frac{4^{|j|}}{j!}(B+|j|/2)
=e^{4m}(B+2m).
\tag{17}
$$

This bound is uniform in $x$, $g$, and $r$ as specified. Every count vector has positive baseline probability, so the absolute convergence in (17) holds at every such vector. The $L^2$ convergence in (15) likewise implies convergence at each vector, identifying the pointwise sum with $\Gamma_x$. Multiplication by the bounded weight and interchange of expectation and summation are consequently valid.

For the sharper remainder estimate, let $Q=2s+1$ and

$$
V=\sum_{b\in\mathcal B}\lambda_b^{-1}
\leq\frac{m}{r_-\Lambda},\qquad v=4V.
$$

Orthogonality, (16), and the multinomial theorem give

$$
\begin{aligned}
\left\|\Gamma_x-
       \sum_{|j|\leq2s}\frac{b_j(x)}{j!}C_j\right\|_2^2
&=\sum_{|j|\geq Q}\frac{|b_j(x)|^2}{j!\lambda^j}\\
&\leq\sum_{q\geq Q}(B+q/2)^2\frac{v^q}{q!}\\
&\leq\frac{v^Qe^v}{Q!}
 \left[\left(B+\frac Q2+\frac v2\right)^2+\frac v4\right].
\end{aligned}
\tag{18}
$$

For the last inequality write $q=Q+a$, use $(Q+a)!\geq Q!a!$, and sum the first two moments of a $\operatorname{Pois}(v)$ variable. Thus the $L^2$ norm of the tail is $O(\Lambda^{-s-1/2})$, uniformly as asserted. If there are no light bins, the series has only its constant term and the tail is zero. By Cauchy–Schwarz, the weighted expectation of the tail is at most $M$ times the square root of the last line of (18).

Apply (1) to the finite part of (15). It gives

$$
\mathbb E[\phi(L)\Gamma_x(L)]
=b_0(x)-\omega\sum_{|j|\leq2s}
                   \frac{T^{|j|}w^j}{j!}b_j(x)
+O(\Lambda^{-s-1/2}).
$$

Since

$$
\sum_{|j|=k}\frac{w^j}{j!}\partial_{\mathcal B}^j
=\frac{\partial_w^k}{k!},
$$

this is (3).

It remains to expand the small shifts. Put $W=\sum_{b\in\mathcal B}w_b$. The feasibility condition gives the uniform bound

$$
W\leq\left(\sum_b r_bw_b^2\right)^{1/2}
        \left(\sum_b r_b^{-1}\right)^{1/2}
\leq\sqrt{m/r_-}.
\tag{19}
$$

Taylor's formula along the line segment from $\mathbf1$ to $\mathbf1+x$, with (10), gives

$$
\left|H(\mathbf1+x)-H(\mathbf1)
                   -\sum_bx_b\partial_bH(\mathbf1)\right|
\leq2(B+1)|x|_1^2,
\tag{20}
$$

and, for $0\leq k\leq2s$,

$$
|\partial_w^kH(\mathbf1+x)-\partial_w^kH(\mathbf1)|
\leq |x|_1\,2^{k+1}W^k\left(B+\frac{k+1}{2}\right).
\tag{21}
$$

For $k=0$ interpret $W^0$ as one. Combining (3), (20), and (21), the error before replacing the first-order shifts is bounded by the weighted tail bound from (18), plus

$$
2(B+1)|x|_1^2+
\omega|x|_1\sum_{k=0}^{2s}\frac{T^k}{k!}
       2^{k+1}W^k\left(B+\frac{k+1}{2}\right).
\tag{22}
$$

Under (4), $|x|_1=O(\varepsilon)$ and $\omega=O_T(\varepsilon)$, so (22) is $O_T(\varepsilon^2)$. At $\mathbf1$, (10) also gives $|\partial_bH(\mathbf1)|\leq2m+5$ for every coordinate, including $h$. Replacing $x$ by $\varepsilon l/2$ in the first-order term therefore costs at most $(2m+5)\varepsilon\eta_n$. This proves (5)–(7).

For later subsequential limits, if $g_n(k)\to g_\infty(k)$ pointwise with the same linear growth bound, the series (9) and all its derivatives converge locally uniformly to those of $H_\infty$. Indeed, on each complex polydisc their terms are dominated by a constant times $(1+|k|_1)R^{|k|_1}/k!$, with a larger constant for each fixed derivative order, and this is summable. Thus all the finitely many derivatives in (5) pass to a pointwise subsequential limit of $g$ without an additional uniformity assumption. The expansion itself does not require that $g_n$ converge.

## Normalization and order of limits

Equation (1) at $j=0$ says $\mathbb E\phi=1-\omega$. This is why the $k=0$ term in (3) and (5) is $-\omega H$, and it must be retained. In particular, the central measure has mass $1-\omega$.

There is a separate bookkeeping issue when using the expansion for the full probability law. If its remaining branch has mass $\omega$ and its nonnegative payoff is discarded, then, writing $\mathcal C$ for the central measure and using $D=1-f$,

$$
1-\mathbb E_Qf\leq1-\mathbb E_{\mathcal C}f
=\omega+\mathbb E_{\mathcal C}D.
\tag{23}
$$

Thus the copy estimate $\mathbb E_{\mathcal C}D\leq\mathbb E[\phi\Gamma_x]+o(\varepsilon)$ gives a bound on the full deficit with an additional $+\omega$. The $k=0$ Charlier term does not remove this normalization cost. For fixed $T$ this cost is not $o(\varepsilon)$; after division by $\varepsilon$ it is exactly $(1-\kappa)s!/T^{2s}$ and tends to zero in the subsequent limit $T\to\infty$.

For completeness, with $c=s!/(2s)!$, the retained correction in (5) satisfies, uniformly in $g$ and feasible $w$, for $T\geq1$,

$$
-\frac{\omega}{\varepsilon}
  \sum_{k=0}^{2s}\frac{T^k}{k!}\partial_w^kH(\mathbf1)
=-(1-\kappa)c\,\partial_w^{2s}H(\mathbf1)+O(T^{-1}).
\tag{24}
$$

This follows directly from (10) and (19). The cost in (23) is also $O(T^{-1})$ on this scale. Equations (6) and (24) justify taking $n\to\infty$ first with every construction parameter fixed, and only then $T\to\infty$. They do not justify allowing $T$, the number of bins, or the inverse minimum rounding size to grow with $n$.
