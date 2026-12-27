# Exactly when wrapped ranks converge on the whole interval

We address the weak-convergence assertion in [Lalancette and Zimmerman, Conjecture 1](https://arxiv.org/html/2509.26635v1#Thmconj1). The right condition for a weak limit is that the generator have a continuous representative **on the circle**. This includes equality across the cut. There is no initial boundedness assumption.

## Notation and results

Fix $d\ge2$ and signs $\epsilon_j=1-2s_j$ from the paper's signature. For a row $u$ write $y(u)=\{\sum_j\epsilon_j u_j\}$, with braces denoting fractional part. Take iid rows $U_i$ with density $f(y(u))$ on the unit cube, where $f$ is any probability density on $[0,1]$ with CDF $F$. Use a Borel version of the density throughout. The coordinates are uniform. Put $Y_i=y(U_i)$ and substitute the coordinatewise ranks divided by $n$ for $U_i$ to obtain $\widehat Y_i$. These are precisely the observations of [equation (31)](https://arxiv.org/html/2509.26635v1#S4.E31). Write
$$
 B_n(t)=\sqrt n\left(n^{-1}\sum_i\mathbf1_{\{\widehat Y_i\le t\}}-F(t)\right),
 \qquad 0\le t\le1.
$$

**Theorem.** The following three assertions are equivalent.

1. Some subsequence of $B_n$ converges in distribution for the supremum norm.
2. There exists $g\in C[0,1]$ with $g(0)=g(1)$ and $f=g$ almost everywhere.
3. The full sequence converges in distribution for the supremum norm.

Under condition 2 use that continuous version. The limit is
$$
 B(t)=W(F(t))-F(t)W(1)+(f(0)-f(t))\,\xi,\qquad
 \xi\sim\mathcal N(0,\sigma^2),\qquad
 \sigma^2=\operatorname{Var}\left(\sum_{j=1}^d\epsilon_j(1/2-U_{1j})\right)>0,       \tag{1}
$$
where $W$ is standard Brownian motion independent of $\xi$. For $d\ge3$, $\sigma^2=d/12$. For $d=2$, $\sigma^2=\int_0^1 y(1-y) f(y)\,dy$. If $f$ is Lipschitz on the circle there are couplings with error $O_{\mathbb P}(n^{-1/8}\log n)$ in supremum norm. In particular this meets the conjecture's polynomial rate for any $0<\alpha<1/4$, and the correction to $W\circ F$ is Lipschitz. By a coupling we mean that the respective data and limit laws are retained for each $n$. One may use one common limit for all $n$ and couple the samples conditionally on it. This does not impose a nested iid sample across $n$.

The equivalence also holds in the space of equivalence classes with the essential supremum norm. Each $B_n$ is right continuous on $[0,1)$, zero at 1 and has finite range as a random element for fixed $n$. The space of bounded functions right continuous on $[0,1)$ and zero at 1 is complete for the sup norm and embeds isometrically as a closed subspace of that quotient. Thus differences of evaluations at fixed interior points are continuous on the relevant subspace, and either weak-convergence convention gives the same conclusion.

## 1. The random displacement

Under the change of variables replacing any one coordinate by $y$, the joint density in the new coordinates is just $f(y)$. Thus $Y_i$ has density $f$, each separate $U_{ij}$ is independent of $Y_i$, and every $d-1$ coordinates of a row are independent uniforms. These facts also follow from the representation in [§2.2 of the paper](https://arxiv.org/html/2509.26635v1#S2.SS2).

Let $P$ be the row law and $P_n$ the empirical measure. Define
$$
 h=n^{-1/2},\quad a_j(x)=\sqrt n\left(P_n\{u_j\le x\}-x\right),\quad
 g(u)=\sum_j\epsilon_j a_j(u_j),\quad
 \xi_n=\sum_j\epsilon_j\int_0^1 a_j(x)\,dx .
$$
Then $\widehat Y_i=\{Y_i+h g(U_i)\}$ exactly, and
$\xi_n=n^{-1/2}\sum_i\sum_j\epsilon_j(1/2-U_{ij})$. Each $a_j$ is zero at both endpoints almost surely, so we can view it periodically. Put
$$
 \beta_n(t)=\sqrt n(P_n\{y\le t\}-F(t)).
$$
The usual iid univariate empirical process theorem and the finite-dimensional central limit theorem give joint convergence of $(\beta_n,\xi_n)$ to $(W\circ F-FW(1),\xi)$. Independence follows from zero cross-covariances by the preceding change of variables. The variance is positive because the row law has a density and the signed affine form is nonconstant. For $d\ge3$ every pair of coordinates is independent. For $d=2$ reflect each negatively signed coordinate. The sum of these two coordinates given $Y=y$ equals $y$ or $1+y$ with respective probabilities $y$ and $1-y$, by the uniform first coordinate. The centered signed score is one minus this sum, giving conditional variance $y(1-y)$. One can work with continuous interpolants of the empirical CDFs differing by at most $1/n$ to avoid measurability issues for the sup norm. A direct quantitative coupling is given in Section 4.

## 2. A local expansion without boundedness

For $t$ on the circle define a signed crossing count
$$
 D_t(u)=\lfloor y(u)+h g(u)-t\rfloor-\lfloor y(u)-t\rfloor .
$$
This counts positive crossings minus negative crossings, with equality assigned by the floor convention. Let $\omega_f$ denote the circular modulus of continuity whenever a continuous periodic version exists. We show that at every fixed interior Lebesgue point of $f$,
$$
 h^{-1}P_n D_t=f(t)\xi_n+o_{\mathbb P}(1),\qquad
 h^{-1}P_n\{\{y+hg\}=t\}=o_{\mathbb P}(1).                   \tag{2}
$$
For a continuous periodic $f$, both remainders are uniform in $t$, including 0. In that case they are bounded in probability by a constant times
$$
 n^{-1/8}\log n+\omega_f(Cn^{-1/2})                            \tag{3}
$$
on events of arbitrarily high probability, with $C$ chosen for the desired probability.

Here are details addressing the use of the same observations in both ranks and counts. For each fixed large $M$ restrict first to $\max_j\|a_j\|_\infty\le M$. The probability of the complement can be made arbitrarily small uniformly in $n$ by the univariate empirical distribution bound. Let $L=\lceil n^{1/4}\rceil$ and $b=n^{-1/8}\log n$. With probability tending to one, each $a_j$ oscillates by at most $C_d b$ on every circular interval of length $2/L$. Indeed on a grid of mesh $1/n$ each increment is a centered interval count divided by $\sqrt n$. Bernstein's inequality and a union bound over $O(d n^2)$ grid intervals of length at most $2/L+2/n$ give a bound of order $\sqrt{(\log n)/L}+(\log n)/\sqrt n$ with probability tending to one. Bracket arbitrary intervals by inner and outer grid intervals, incurring at most $2/\sqrt n$ for the centering, and split at zero if necessary.

For a fixed test endpoint $t$ use the exact endpoint throughout. For a uniform assertion with bounded $f$, replace $t$ by a grid point $t'$ on a circle of mesh at most $h b$ and at least $hb/2$ between consecutive grid points. Approximate each $a_j$ on the $L$ equal subintervals by its left-endpoint value rounded to a multiple of $b$. Extend the approximants periodically using the value at zero for the right endpoint. Denote the resulting signed sum by $g'$. The total number of deterministic choices of $(g',t')$ has logarithm $O_{M,d}(L\log n)$. On the event just described, $\|g-g'\|_\infty\le C_d' b$.

For each choice use the corresponding signed floor difference with $g',t'$ in place of $g,t$. It is bounded by one in absolute value for large $n$ and supported within circular distance $(dM+2)h$ of $t'$ in the $y$ coordinate. Include also the two indicators of closed bands of width $C' h b$ about $t'$ for $y$ and for $\{y+hg'\}$, choosing $C'$ larger than the approximation constants. The sum of these indicators bounds the absolute approximation error in the signed difference and each endpoint tie indicator of interest. Circular distance handles a change of representative of $t$ by an integer since the two floors shift together.

All three functions have second moment $O(h)$ for fixed $M$. For the fixed-endpoint argument this uses only that $t$ is a Lebesgue point. For the uniform argument use boundedness of $f$. Bernstein's inequality at threshold $C'' h b$, with the union bound over these deterministic choices, yields
$$
 |(P_n-P)D_{t'}^{\,g'}|\le C''hb
$$
and the analogous bounds for both indicators, simultaneously with probability tending to one. Indeed $nh b^2=n^{1/4}(\log n)^2$ dominates the logarithm of the number of choices. The superscript denotes the displacement used in the signed difference.

It remains to integrate these functions under the population law with the displacement held fixed. Parameterize a row by $v=(u_1,\ldots,u_{d-1})$ and $y$, so $u_d$ is a signed translate of $y$ modulo one and the volume element is $dv\,dy$. Write $u(v,y)$ for this inverse map. On the support strip of width $O_M(h)$ around $t$, replace either displacement $g'(u(v,y))$ or $g(u(v,y))$ by $G_t(v)=g(u(v,t))$. This costs $O_d(b)$ in the displacement by the oscillation bound, since $O_M(h)<1/L$ eventually. Consequently for each $v$ both kinds of error bands are contained in intervals of total length $O_{M,d}(h b)$ near $t$ or $t-hG_t(v)$, on the circle. In particular the population mass of either band is $O_{M,d,f}(hb)$ for bounded $f$ and $O_{M,d}(hb)f(t)+o(h)$ at a fixed Lebesgue point. The latter follows by bounding the error by the integral of $|f(y)-f(t)|$ over the entire strip. This argument estimates the population bands for the selected approximants, which suffices because the empirical error estimates above are simultaneous.

After freezing the displacement at $G_t(v)$ the integrated signed count against constant density $f(t)$ is exactly $h f(t)G_t(v)$ by translation on the circle. Replacing $f(y)$ by $f(t)$ on the strip costs $o(h)$ at every fixed Lebesgue point and $O_M(h\omega_f(C_Mh))$ in the continuous periodic case. Finally
$$
 \int_{[0,1]^{d-1}}G_t(v)\,dv=\xi_n ,
$$
since under this parametrization every individual coordinate on the fiber has a uniform marginal, including the last one for $d=2$. This proves (2) and (3). The proof of the tie bound alone uses no continuity when $f$ is bounded and then works uniformly over the whole circle. In the fixed-endpoint case $M$ can be taken arbitrarily large after taking the limit in $n$.

## 3. Necessity and sufficiency

For fixed Lebesgue points $0<s<t<1$, use the identity
$\mathbf1_{[s,t)}(\{z\})=\lfloor z-s\rfloor-\lfloor z-t\rfloor$.
Changing $[s,t)$ to $(s,t]$ adds $\mathbf1_{\{t\}}-\mathbf1_{\{s\}}$ to the indicator. The same formula applies at $s=0$, and at $t=1$ a fractional part never equals the right endpoint. Equation (2) gives
$$
 B_n(t)-B_n(s)
 =\beta_n(t)-\beta_n(s)+(f(s)-f(t))\xi_n+o_{\mathbb P}(1).       \tag{4}
$$
Thus the limiting increment is centered normal with variance
$$
 [F(t)-F(s)]\,[1-F(t)+F(s)]+\sigma^2(f(t)-f(s))^2.             \tag{5}
$$

Assume now that a weakly converging subsequence exists and denote its limit by $B$. At every such pair of points the increment of $B$ has the variance (5) and the indicated Gaussian law. These variances are uniformly bounded. Otherwise a sequence of these centered normals would fail tightness, whereas every increment is bounded by the same almost surely finite variable $2\|B\|_\infty$. Fixing one Lebesgue point shows that $f$ is essentially bounded.

Choose a bounded Borel version, which leaves the row law and the values at Lebesgue points unchanged. The uniform tie estimate now applies. Each jump of the empirical rank CDF has size $o_{\mathbb P}(n^{-1/2})$ uniformly, including its mass at zero. All rank values belong to the grid of multiples of $1/n$ and none equals 1. Interpolate $B_n$ linearly on that grid, setting the interpolant to zero at both endpoints. The maximal difference is at most the largest scaled atom, plus $O(\|f\|_\infty/\sqrt n)$ from $F$. Thus the limit is supported on continuous functions vanishing at both endpoints, since these form a closed subspace. In particular every sequence of increments of $B$ over arcs whose circular lengths tend to zero tends to zero almost surely. By (5), for any such sequence of pairs of Lebesgue points, the difference of the two density values tends to zero. This is uniform continuity on a dense full-measure subset of the circle. Its unique continuous extension is the required version of $f$.

Conversely, for a continuous periodic version apply (2) uniformly to the arcs $[0,t)$. The true $Y_i$ are almost surely distinct, so changing their endpoint convention introduces at most $2/\sqrt n$ uniformly on the process scale. Hence
$$
 B_n(t)=\beta_n(t)+(f(0)-f(t))\xi_n+o_{\mathbb P}(1)             \tag{6}
$$
uniformly, with remainder bounded as in (3). The assertion at $t=1$ also holds identically. This proves weak convergence and (1). For instance $f(t)=2t$ has no continuous periodic representative, even though it is smooth on the ordinary interval. This explains the counterexample.

## 4. A quantitative coupling

The [univariate empirical CDF coupling of Komlós, Major and Tusnády](https://www.stat.yale.edu/~pollard/Books/UGMTP/Asrep.pdf#page=16), also cited in the [remark after Conjecture 1](https://arxiv.org/html/2509.26635v1#Thmconj1), couples $\beta_n$ to a standard Brownian bridge evaluated at $F$ with error $O_{\mathbb P}(n^{-1/2}\log n)$ in sup norm. Apply it to uniforms and generate the $Y_i$ using the quantile of $F$. To add the scalar correction without changing the bridge, let $Z_i=\sum_j\epsilon_j(1/2-U_{ij})$. Conditional on the $Y_i$, these variables are independent, centered and uniformly bounded. Their average conditional variance
$$
 v_n=n^{-1}\sum_i\mathbb E(Z_i^2\mid Y_i)
$$
is $\sigma^2+O_{\mathbb P}(n^{-1/2})$ by the iid variance bound. On $v_n\ge\sigma^2/2$ the [Berry–Esseen inequality for independent summands](https://link.springer.com/content/pdf/10.1007/s10958-024-07052-w.pdf#page=9) applied conditionally gives a uniform CDF error $O(n^{-1/2})$ between $\xi_n$ and $\mathcal N(0,v_n)$.

Take a fresh uniform variable independent of the joint pair consisting of the bridge and the $Y$-sample, and use it to couple $\xi_n$ by conditional quantiles to a standard normal scaled by $\sigma$. The error is $O_{\mathbb P}(n^{-1/2})$: on any fixed closed subinterval of $(0,1)$ the normal quantile is Lipschitz, so the CDF sandwich and variance estimate imply the claim there. The complement has arbitrarily small probability. Sample the remaining row data conditionally on the $Y_i$ and $\xi_n$ using their original conditional law, which exists on these standard Borel spaces. This restores the original joint law of all rows. The coupled normal is independent of the bridge. Adding an independent linear Gaussian term to the bridge realizes $W$ in (1). Equation (3) now proves the claimed rate for Lipschitz $f$.

More generally if the generator is circular Hölder of exponent $\lambda>1/5$, the same proof gives error $O_{\mathbb P}(n^{-1/8}\log n+n^{-\lambda/2})$. The correction term in (1) is locally Lipschitz at every point where $f$ is locally Lipschitz.

## Relation to previous work

Lalancette and Zimmerman report preliminary joint work with Bücher, Segers and Volgushev on set-indexed empirical copula processes in the remark following their conjecture. They anticipate a scalar normal correction involving $f$. Our proof uses the special conditional structure of the wrapped coordinates. With rank CDFs anchored at zero the correction in (6) contains the value of $f$ at the cut. For a constant density the scalar term cancels, leaving an ordinary Brownian bridge. The distinction between a continuous interval density and a continuous periodic version is essential here.
