# Projections of a dependent Lévy vector

[Weighted independent copies](PROOF.md) · [One copy versus an average](ADDITIVE.md) · [Mixed directions](MIXED.md)

[Liu and Mao, §4 and the conclusion](https://arxiv.org/pdf/2609.25452v2) ask about arbitrary jump directions and infinite variation. In their notation, relation (4) compares the first coordinate with a convex combination. Relation (5) compares two convex combinations ordered by majorization. Proposition 5 gives the projected tail tests in the common-drift bounded-variation setting, and the authors note that the necessity of these tests does not require bounded variation.

Here is a formulation that also specifies the maximal deterministic shift. It uses standard comparison of the characteristics of one-dimensional processes. We give the argument to specify precisely how small jumps and drift enter the diversification tests.

## A pair of projections

Let $X$ be any Lévy process in $\mathbb R^n$ starting at zero. Write $(\gamma,C,\nu)$ for its drift, Gaussian covariance and jump measure relative to $\chi(z)=z\mathbf1_{\{\|z\|\le1\}}$. For a vector $w$ set $Y_w(t)=w\cdot X_t$. For $s,R>0$ define
$$
 P_w(s)=\nu\{w\cdot z>s\},\quad N_w(s)=\nu\{w\cdot z<-s\},\quad
 D_R(w)=w\cdot\gamma+\int [k_R(w\cdot z)-w\cdot\chi(z)]\,\nu(dz),
$$
where $k_R(x)=\max(-R,\min(R,x))$. The integrand is bounded and vanishes near zero. In particular this definition does not integrate two potentially divergent terms separately.

**Criterion.** For any fixed $a,b\in\mathbb R^n$ and $d\in\mathbb R$, the comparison
$$
 Y_a(t)+dt\le_{\rm st}Y_b(t)
$$
holds for every $t>0$ if and only if it holds along some positive times tending to zero, and equivalently if and only if all three tests below hold.
$$
\begin{aligned}
 a^\top Ca &= b^\top Cb,\\
 P_a(s)&\le P_b(s),\quad N_a(s)\ge N_b(s) &&(s>0),\\
 d &\le D_R(b)-D_R(a) &&(R>0).
\end{aligned}
$$
If the first two tests hold, put $G=P_b-P_a+N_a-N_b\ge0$. Then the upper endpoint of the admissible rates is
$$
 d_*=\inf_{R>0}\big(D_R(b)-D_R(a)\big)
     =D_1(b)-D_1(a)-\int_0^1G(s)\,ds. \tag{P}
$$
When this is finite it is attained. A value $-\infty$ means that no real rate works. The formula exposes the obstruction from a nonintegrable gap between small-jump tails.

**Proof.** For the necessity direction, the generator argument of the [main proof](PROOF.md) at the origin gives
$$
\begin{aligned}
 d f'(0)\le{}& (b-a)\cdot\gamma\, f'(0)
  +\tfrac12 (b^\top Cb-a^\top Ca)f''(0)\\
 &+\int\left[f(b\cdot z)-f(a\cdot z)-(b-a)\cdot\chi(z)f'(0)\right]\,\nu(dz).
\end{aligned}
$$
Use the smooth bounded nondecreasing tests with compactly supported derivative described there. For $f_\delta(x)=\delta^2 f(x/\delta)$, $0<\delta\le1$, the compensated integrand tends pointwise to zero, dominated by a constant times $\min(1,\|z\|^2)$. The first-derivative terms vanish in the limit. Nonnegative smooth bumps for $f'$ can have either sign of derivative at zero, so the variances must agree. Ramps outside $[-s,s]$ give the two strict-tail tests, including at atoms. Symmetrically smoothing $k_R$, which leaves it linear near zero, gives the third test. Finally, for $0<r<R$,
$$
 k_R(x)-k_r(x)=\int_r^R(\mathbf1_{\{x>s\}}-\mathbf1_{\{x<-s\}})\,ds .
$$
Consequently the drift difference at $R$ minus that at $r$ is $\int_r^R G(s)\,ds$, which proves (P).

Conversely take an approximating process for each projection consisting of drift $D_R(w)$, Brownian variance $w^\top Cw$ and compound Poisson jumps given by the nonzero images of $\nu$ under
$$
 z\longmapsto w\cdot z-k_R(w\cdot z).
$$
With $u=w\cdot z$ and frequency $\xi$ the jump and drift integrand in its exponent is
$$
 e^{i\xi(u-k_R(u))}-1+i\xi(k_R(u)-w\cdot\chi(z)).
$$
On the unit ball the linear terms cancel to give a bound $\xi^2\|w\|^2\|z\|^2/2$. Outside that ball the displayed expression is bounded by $2+|\xi|$ for $R\le1$. Thus as $R\downarrow0$ the exponent converges by dominated convergence to that of $Y_w$. The approximations have ordered jumps because their positive and negative tails at $s$ are exactly $P_w(s+R)$ and $N_w(s+R)$. Normalize after padding with zero jumps to a common intensity and use common quantiles at the same Poisson times. Use a common Brownian motion as well. The drift test then gives the shifted inequality pathwise for these approximations. Passing to weak limits at each fixed time gives the required comparison.

## Relation to earlier comparison theorems

Padding a finite jump measure with zero jumps is the coupling step in [Bergenthum and Rüschendorf, Lemma 3.2](https://arxiv.org/pdf/math/0703793#page=17). The sufficiency argument also follows from [Criens, Theorems 4.1 and 4.5](https://arxiv.org/pdf/1606.04993#page=14). The link to the latter truncation criterion is useful because a hard cutoff at an arbitrary fixed radius can discard too much deterministic drift.

In fact, use the continuous truncation $k_1$ for both scalar laws. Restrict each projected jump measure to $|x|>\varepsilon$ with $0<\varepsilon<1$. This preserves the two tail inequalities, since below the cutoff one uses the tails at the cutoff and at a larger threshold one takes the original tails. Closed endpoints follow by one-sided limits of the restricted measures. The drift margin for these finite jump measures with shift $d$ is
$$
 D_\varepsilon(b)-D_\varepsilon(a)-d-\varepsilon G(\varepsilon).
$$
Indeed the removed term is the contribution of $k_\varepsilon$ on $|x|>\varepsilon$ to the difference of the two drifts. If $d_*$ is finite then $G$ is integrable near zero. There is a decreasing sequence $\varepsilon_j\downarrow0$ with $\varepsilon_jG(\varepsilon_j)\to0$, since a positive lower bound for $sG(s)$ near zero contradicts integrability. For any $d<d_*$ the drift margins on this sequence are eventually nonnegative. The common Gaussian part and stationary characteristics give the other hypotheses of Theorem 4.5. This proves sufficiency for $d<d_*$, then also at $d_*$ by weak closure. The soft cutoffs above avoid the choice of radii.

The purpose of the pair criterion here is to turn the process comparison into explicit tests for the diversification questions. In particular we do not claim priority for general comparison by Lévy characteristics.

## Applying the criterion

* For (4), set $a=e_1$ and let $b$ range over the simplex. This tests one specified coordinate. For (5), take every pair $a\succeq b$ in the simplex. Use $d=0$ in both cases. Neither procedure requires an orthant restriction.
* For either full family the Gaussian test says $C=\lambda\mathbf1\mathbf1^\top$ with $\lambda\ge0$. Indeed the quadratic form is constant on the simplex, hence $(e_i-e_j)^\top C(e_i-e_j)=0$ by considering midpoints. Positive semidefiniteness gives $C(e_i-e_j)=0$ for every pair. A common Brownian part cancels in comparison.
* In bounded variation $D_R(w)\to w\cdot\gamma_0$ with $\gamma_0=\gamma-\int\chi(z)\,\nu(dz)$, by domination on the unit ball and finite mass outside. With equal deterministic drifts this recovers the tail criterion of Proposition 5. In infinite variation the difference in (P) remains meaningful even when the two drifts taken separately have no finite limit.
* If the three tests hold and the projected jump measures differ, then the two compared laws differ at every positive time. Equality of characteristic functions at a fixed time would give equality of the continuous exponents (their difference vanishes at frequency zero), contradicting uniqueness of the Lévy triplet. This means strict inequality at some threshold, without requiring strictness at every threshold.

These are comparisons of laws. The two projections of the original vector need not be ordered sample by sample.
