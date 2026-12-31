# The limiting equality case

Let $B$ be the set of bins including $h$, with $m=|B|\ge2$.
Use the function $g$ in the [copy comparison](COPY.md) and its Poisson
transform $H(z)=\mathbb E g((\operatorname{Pois}(z_b))_{b\in B})$ with
independent counts. We first prove a finite-bin estimate. Put $l_h=A$,
$w_h=0$, and write $\Delta_B$ for the probability simplex on $B$.

Fix the bins, $\kappa$, and the rounding size for $r$. Pass to a sequence
with the same rounded vector $r$ throughout. Choose any fixed $w\ge0$
with $\sum_b r_b w_b^2\le1$ on the light bins. Then
$$
 \liminf_{n\to\infty}
 \frac{e}{\varepsilon}\bigl(\beta_t(p)-(1-e^{-1})\bigr)
 \ \ge\
 \min_{\theta\in\Delta_B}
 \left(\frac12\sum_{b\in B} l_b\theta_b+
 (1-\kappa)c\,(w\cdot\theta)^{2s}\right). \tag{1}
$$
Here $c=s!/(2s)!$. Each law in the construction is independent of the
objective. An objective used to test it may depend on the entire law.

## What equality forces

By (1) of the copy comparison and differentiation of the Poisson series,
$$
 \frac{d}{du}\left(e^u H(u\mathbf1)\right)
 =e^u\mathbb E\!\left[g(K)+\sum_b\Delta_b g(K)\right]\le0
 \qquad(K_b\text{ independent Poisson of mean }u).
$$
In particular $H(\mathbf1)\le e^{-1}$. Suppose a sequence of objectives
has $H(\mathbf1)\to e^{-1}$. Take a subsequence on which $g(k)$ converges
at every lattice point. Such a subsequence exists by the common bound
$1+|k|_1$. Let $g_0,H_0$ denote the limits. The Poisson series and each
fixed derivative converge locally uniformly, by the same bound.
The displayed derivative for $H_0$ vanishes on $(0,1)$, since the values
of $e^u H_0(u\mathbf1)$ at the endpoints agree. Each lattice point has
positive probability and the integrand has one sign. Thus
$$
 g_0(k)=-\sum_b\Delta_b g_0(k)\ge0,\qquad
 \sum_b g_0(k+e_b)=(m-1)g_0(k). \tag{2}
$$
We also have $g_0(0)=1$ and $g_0(k)\le1$ by monotonicity.

For completeness, assign to each word of length $j$ on $B$ with count
vector $k$ the probability $g_0(k)/(m-1)^j$. These probabilities are
consistent by (2). At length $M\ge j$ condition on the letter counts
$K$. Every arrangement is equally likely. The probability of a specified
initial word is then $\prod_b(K_b)_{k_b}/(M)_j$, with falling factorials.
For fixed $j$ this differs uniformly from $\prod_b(K_b/M)^{k_b}$ by
$O_j(1/M)$, by coupling sampling with and without replacement.
Take a weak subsequential limit of $K/M$ on the compact simplex and let
$Z$ have that law. We get
$$
 g_0(k)=\mathbb E\prod_b ((m-1)Z_b)^{k_b}.
$$
Each $(m-1)Z_b\le1$ almost surely, as all its positive integer moments
are at most one. Hence $\theta_b=1-(m-1)Z_b$ defines a random member of
$\Delta_B$. In particular
$$
 H_0(z)=\mathbb E e^{-z\cdot\theta},\quad
 \partial_b H_0(\mathbf1)=-e^{-1}\mathbb E\theta_b,\quad
 \partial_w^{2s}H_0(\mathbf1)=e^{-1}\mathbb E(w\cdot\theta)^{2s}. \tag{3}
$$

## Using the expansion

Fix $T\ge1$. By (2) of the copy comparison and
[(5), (23) and (24) of the count expansion](EXPANSION.md),
$$
 \begin{aligned}
 \frac{\mathbb E_Q f-(1-e^{-1})}{\varepsilon}
 &\ge\frac{e^{-1}-H(\mathbf1)}{\varepsilon}
 -\frac12\sum_{b\in B}l_b\partial_b H(\mathbf1)\\
 &\qquad +(1-\kappa)c\,\partial_w^{2s}H(\mathbf1)
 -O(1/T)-o_n(1).
 \end{aligned} \tag{4}
$$
The constant in $O(1/T)$ is independent of $T$ and of the normalized
objective. The last term is uniform in the objective for fixed $T$.
The derivatives in (4) are uniformly bounded by the growth bound on $g$.
Take objectives approaching the worst normalized payoff of this $Q$
within $\varepsilon^2$, omitting the trivial case when no normalization
is possible. If the left side has finite liminf, take a subsequence
realizing it. Necessarily $H(\mathbf1)\to e^{-1}$ by (4), so (3) applies
on a further subsequence. Dropping the nonnegative first term and bounding
the resulting expectation below by the minimum over $\Delta_B$ proves
(1) up to $O(1/T)$. We may take $T\to\infty$ since $\beta_t$ is at least
the guarantee of each of the constructed laws. A different limiting
mixture at each $T$ causes no problem. This proves (1).

## Removing the bins

Suppose the empirical laws of the scaled marginals converge to $\nu$ on
$[0,\infty]$. For each fixed partition choose all positive finite bin
endpoints to be continuity points of $\nu$. For every light bin $b$,
$$
 \frac{1}{\Lambda}\sum_{i\in C_b}p_i
 =\frac1n\sum_{i\in C_b}a_i\ \longrightarrow\
 \int_b a\,d\nu(a).
$$
The rounding adds at most one rounding unit per light bin. Because there
are finitely many possible rounded vectors at each fixed partition and
rounding size, (1) applies on subsequences giving the worst bound. For
any continuous nonnegative $w$ supported inside $[0,A)$ and satisfying
$\int w(a)^2 a\,d\nu(a)\le1$, use $w(l_b)$ divided, when necessary, by
its rounded norm if this exceeds one. The rescaling tends to one as we
first let the rounding unit tend to zero, then shrink the mesh. This
follows from uniform continuity of $w$ on $[0,A]$. The change in the
objective in (1) tends uniformly to zero on the varying simplices because
$w$ is bounded. We may also let $\kappa\downarrow0$. Throughout, the
limit in $n$ is taken first.

If $\nu((0,\infty))>0$, choose the function $w_*$ and cutoff $d$ from
the [profile optimization](PROFILE.md), with $A>d$. For every member
$\theta$ of every bin simplex, the tangent to $c y^{2s}$ at $\sqrt V$
gives
$$
 \frac12\sum_b l_b\theta_b+c\left(\sum_b w_*(l_b)\theta_b\right)^{2s}
 \ \ge\ \frac d2-(2s-1)cV^s=F(\nu).
$$
Indeed the coefficient of $\theta_b$ after taking the tangent is
$l_b/2+(d-l_b)_+/2\ge d/2$, including the heavy bin. This proves the
desired lower bound with no moment condition at infinity.

If $\nu$ is supported on the two endpoints, fix any $M>0$. Take
$A>4M$ at a continuity point and $w(a)=K(4M-a)_+$. Its squared norm
against $a\,d\nu$ on the finite interval is zero for every fixed $K$.
For any $\theta$, either $\sum_b l_b\theta_b\ge2M$, or
$\sum_b w(l_b)\theta_b\ge2KM$. Choose $K$ so that $c(2KM)^{2s}\ge M$.
Thus the liminf in (1) is at least $M$. Since $M$ was arbitrary it is
infinite.
