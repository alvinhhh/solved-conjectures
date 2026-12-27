# Which generators satisfy all parts of the conjecture?

Use the notation and limit law of [the weak-convergence theorem](LIMIT.md). Fix an interior point $x$. By a coupling we mean one preserving the iid data law at each sample size. As in the [remark after Conjecture 1](https://arxiv.org/html/2509.26635v1#Thmconj1), the local condition on the correction holds on a possibly random neighborhood. No adaptation or joint Gaussian assumption on the correction and the driving Wiener process is imposed.

**Theorem.** Under these conventions all clauses of the conjecture hold if and only if both of the following conditions hold.

1. The generator has a representative on the circle which is Hölder of some order strictly greater than $1/5$.
2. For this representative, on some interval about $x$ the increments of $f$ have the decomposition (A) below. If $f(x)>0$, the second condition is equivalent to local absolute continuity with locally square-integrable derivative on an interval about $x$.

These conditions are separate. The first is equivalent to the weak limit with the requested power rate. Given this limit, the second is exactly what permits the Wiener representation with a locally Lipschitz remainder. To realize them together, join the two couplings conditionally on the continuous limit process. All the paths and samples one must disintegrate here belong to standard Borel spaces.

## 1. The rate

**For every fixed $0<r<1/6$, an $O_P(n^{-r})$ sup-norm coupling to a fixed limit law exists if and only if the density has a circular $2r$-Hölder representative.** Consequently a rate with some $\alpha>0$ exists exactly for a circular Hölder representative of some order strictly greater than $1/5$. This concerns the rate alone. The local condition on $V$ is separate.

For $r<1/8$ sufficiency follows from (3) and the bridge and scalar couplings, since $\omega_f(Cn^{-1/2})=O(n^{-r})$. For the full range use the finite-scale refinement in §3. For necessity the weak-limit theorem first gives a continuous periodic version and law (1). Put $b=n^{-r}$ and retain the oriented integral in the freezing step instead of replacing the density by a constant. Uniformly on the circle,
$$
 h^{-1}P_nD_t=J_n(t)+O_P(b),\qquad
 J_n(t)=\int dv\, h^{-1}\int_{t-hG_t(v)}^t f(y)\,dy .
$$
Here $f$ is lifted periodically to the real line. Indeed §3 bounds the simultaneous empirical errors and all errors from the thin bands by $O_P(hb)$ before scaling, using boundedness alone. Thus the tie identity gives $B_n(t)=\beta_n(t)+J_n(0)-J_n(t)+O_P(b)$ uniformly, including at 1 by periodicity.

Fix a high-probability event on which $|G_t|\le M_0$ and $|G_t-G_s|\le Cb$ uniformly in $v$ for circular distances at most $h$. These events follow from the marginal grid estimate at the finest scale in §3. In comparing $J_n(t)$ and $J_n(s)$, first change $G_t$ to $G_s$, at cost $O(b)$. For fixed $a=G_s(v)$ the remaining difference of oriented integrals before scaling is
$$
 \int_s^t [f(y)-f(y-ha)]\,dy
$$
using the shorter lift. For $\delta\le h$ its magnitude is at most $\delta\,\omega_f(M_0 h)$ whenever $|t-s|_{\mathbb T}\le\delta$. The modulus of $\beta_n$ at $h$ is $O_P(\sqrt{h\log n}+n^{-1/2}\log n)=o_P(b)$ by the same grid Bernstein argument with interval mass at most $\|f\|_\infty(h+2/n)$, splitting at the cut.

Under the assumed coupling, with probability at least $3/4$ for all sufficiently large $n$, the limit therefore satisfies simultaneously for $0<\delta\le h$
$$
 \omega_B(\delta)\le K h^{2r}+(\delta/h)\omega_f(M_0 h).
$$
One can first establish the bound for the law of $B_n$ and then intersect it with the coupling event. All constants are independent of $\delta,n$. Each fixed increment of $B$ is centered normal with standard deviation at least $\sigma|f(t)-f(s)|$ by (1). Taking the $3/4$ quantile of its absolute value and then a supremum over pairs gives the deterministic inequality
$$
 \omega_f(\delta)\le C h^{2r}+C(\delta/h)\omega_f(M_0 h).
$$
Take $M_0\ge1$, choose a small fixed $a\in(0,1)$ and put $n=\lfloor(a/\delta)^2\rfloor$. For all small $\delta$, $\delta/a\le h\le2\delta/a$. Hence with $D=2M_0/a$,
$$
 \omega_f(\delta)\le C_a\delta^{2r}+Ca\,\omega_f(D\delta).
$$
Choose $a$ so that $CaD^{2r}<1$, possible since $2r<1$. Divide by $\delta^{2r}$ and iterate until $D^k\delta$ reaches a fixed positive scale. Boundedness handles the terminal term, proving the claim. For a proposed exponent $(1+\alpha)/10>1/10$, use any strictly smaller $r$ in $(1/10,1/8)$ if necessary. As a test case, the normalized density proportional to $1+|\sin\pi t|^{1/5}$ has a weak limit and is smooth near each interior point, yet cannot achieve any positive $\alpha$.

## 2. A locally Lipschitz correction

The representation (1) in [the limit proof](LIMIT.md) has a locally Lipschitz correction precisely when $f$ itself is locally Lipschitz at $x$. Indeed $F$ is Lipschitz and $\xi\ne0$ almost surely. The source only asks for the existence of a suitable Wiener process. This allows a weaker condition.

**Criterion.** Given the continuous periodic representative, the limit law admits the required decomposition at $x$ if and only if there is an interval $I$ about $x$ on which
$$
 f(t)-f(s)=\int_s^t p(u)\,du+\int_s^t q(u)\,dF(u)
 \quad(s,t\in I),\qquad p\in L^\infty(I,du),\quad q\in L^2(I,dF). \tag{A}
$$
For $f(x)>0$ one can shrink $I$ so $f$ is bounded away from zero. Then (A) is exactly local absolute continuity with square-integrable derivative.

**Necessity.** Use the continuous version of $B$ and put $V=B-W\circ F$. Even if paths are identified almost everywhere, this version agrees with a locally Lipschitz correction throughout the interior of its Lipschitz neighborhood by continuity. Some fixed closed interval $I$ about $x$ and finite $K$ have positive probability of $V$ being $K$-Lipschitz there, by a countable union. For interval step functions $a$, let $L_z(a)$ be the sum of the coefficients times the corresponding increments of a continuous path $z$. If $L_f$ is unbounded in the norm $\|a\|_{L^1(du)}+\|a\|_{L^2(dF)}$, choose $a_m$ with $L_f(a_m)=1$ and norm tending to zero. Then $L_{W\circ F}(a_m)\to0$ in mean square and $|L_V(a_m)|\le K\|a_m\|_1$ on the positive-probability event. Yet by (1) the laws of $L_B(a_m)$ converge to $N(0,\sigma^2)$, since the bridge variance is at most $\|a_m\|_{L^2(dF)}^2$. A sufficiently small fixed neighborhood of zero gives a contradiction. Therefore $L_f$ is bounded. Extend it by Hahn–Banach from the diagonal step functions $(a,a)$ in $L^1(du)\oplus_1 L^2(dF)$. The dual gives $p,q$ as in (A) by testing interval indicators.

**Sufficiency.** Extend $q$ by zero outside $I$. Let $Q$ be the lower quantile of $F$, $k=q\circ Q\in L^2[0,1]$, so $\int_0^{F(t)}k=\int_0^t q\,dF$. Use a bounded-step-function orthonormal basis $(e_j)$ of $L^2[0,1]$, for example the Haar basis, and put $c_j=\langle k,e_j\rangle$. Partition the coefficients into successive finite blocks whose Euclidean norms are summable, by taking the remaining $\ell^2$ tail norm at most $2^{-m}$ after block $m$.

Conditionally on $\xi$, construct two coefficient sequences $A,C$, each with the iid standard normal law. In each block independently couple $A_{\rm block}-\xi c_{\rm block}$ and $C_{\rm block}$ by matching their common Gaussian density mass and sampling the residuals separately. The mismatch probability is the total variation distance $2\Phi(|\xi|\|c_{\rm block}\|_2/2)-1\le |\xi|\|c_{\rm block}\|_2/\sqrt{2\pi}$, by projection onto the shift direction. Almost surely only finitely many blocks mismatch. Each of $A,C$ separately remains independent of $\xi$.

Use these coefficients against the primitives $\int_0^z e_j$ to form standard Wiener processes $W_0,W$ respectively. Gaussian series at rational times have the Brownian covariance by Parseval and have continuous versions. The coefficient relation gives first at rational and then at all times
$$
 W(z)=W_0(z)-\xi\int_0^z k(u)\,du+R(z),
$$
where $R$ is a random finite sum of primitives of bounded step functions, hence Lipschitz. Realize (1) with $W_0$. Then
$$
 B(t)-W(F(t))=-F(t)W_0(1)+\xi\left[f(0)-f(t)+\int_0^t q\,dF\right]-R(F(t)).
$$
All terms are Lipschitz on $I$ by (A). This construction preserves the Gaussian law of $B$. It does not assert joint Gaussianity with the new $W$. The rate coupling can be joined conditionally on $B$. For example a positive periodic density proportional to $1+|\sin(\pi(t-x))|^{3/4}$ has a non-Lipschitz cusp at $x$ but satisfies (A).

The positivity qualification matters. For a normalized density proportional to $|\sin(\pi(t-x))|^{3/4}$ the derivative is locally square integrable even at the zero $x$. For every bounded $p$, however, $(f'-p)^2/f$ grows as $|t-x|^{-5/4}$ there. This rules out (A).

## 3. The finite-scale estimate



For bounded $f$, both the frozen-integral error $h^{-1}P_n D_t-J_n(t)$ and the scaled tie count are uniformly $O_P(n^{-r})$ for each fixed $0<r<1/6$. This refines the single approximation in §2 of [the limit proof](LIMIT.md).

To check this, take an integer $m$ with $\eta=r/m<1/2-3r$, set $b_j=n^{-j\eta}$ and $L_j=\lceil b_j^{-2}\log n\rceil$ for $1\le j\le m$. Use the marginal grid argument at these finitely many scales. It gives simultaneous sup approximation $O(b_j)$ by the rounded $g_j$ and oscillation $O(b_j)$ for $g$ in the varying coordinate on each $O_M(h)$ strip, since $hL_m\to0$. Set $g_0=0$, $b_0=1$. Use the same endpoint grid of mesh comparable to $hb_m$ at every level.

For each level take differences $D_{t'}^{g_j}-D_{t'}^{g_{j-1}}$. Their selected second moments are $O_M(h b_{j-1})$ because the two displaced floors can differ only in a band of radius $O_M(hb_{j-1})$ about $t'-hG_{t'}(v)$ on each fiber. For $j=1$ use the coarse strip. Before observing the sample, choose $C$ from the fixed good-event bounds. Apply Bernstein only to the finite set of triples $(t',g_j,g_{j-1})$ satisfying $P[(D_{t'}^{g_j}-D_{t'}^{g_{j-1}})^2]\le C h b_{j-1}$. This deterministic set contains the selected triples on the good event. At threshold $hb_m$ the exponent is at least a constant times $n^{1/2-2r+(j-1)\eta}$, dominating the pair log cardinality $O(n^{2j\eta}\log^2 n)$ since $1/2-2r-(j+1)\eta>0$. The final two bands use the same deterministic filter with second moment $O_M(h b_m)$, giving exponent of order $n^{1/2-r}$ against $O(n^{2r}\log^2 n)$. Telescope the finitely many centered differences, then use the final bands and freeze as before. This gives the claimed bound and leaves the density modulus term unchanged. No optimality at $1/6$ is claimed.

## 4. Couplings across sample sizes

A common limit may be sampled first and then each size's data drawn conditionally on that limit. Alternatively, if the observations must be prefixes of one infinite iid sample, condition each coupling on its data to obtain a size-dependent copy of the same limit law.

If **both** one fixed limit and nested samples are required, even convergence in probability to that limit is impossible. Indeed a weak limit first forces the continuous periodic representative. Choose $t$ with $0<F(t)<1$. By (6) in the limit proof, $B_n(t)$ equals the normalized sum of iid scores
$$
 \mathbf1_{\{Y_i\le t\}}-F(t)+(f(0)-f(t))\sum_j\epsilon_j(1/2-U_{ij})
$$
plus $o_P(1)$. The scores have variance $\tau^2\ge F(t)(1-F(t))>0$. For nested samples, split the first $2n$ scores into two independent halves. The central limit theorem gives
$$
 B_{2n}(t)-B_n(t)\ \Rightarrow\ \mathcal N(0,(2-\sqrt2)\tau^2).
$$
The difference would have to vanish in probability for convergence to any one fixed limit. This obstruction already occurs for the ordinary uniform empirical process.
