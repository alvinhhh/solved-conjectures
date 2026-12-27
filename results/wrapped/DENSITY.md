# The interior density estimator without Conjecture 1

We prove the conclusion of [Lalancette and Zimmerman, Proposition 12](https://arxiv.org/html/2509.26635v1#Thmprop12) directly. The conjecture used there can fail. No behavior of the generator near the wrap point is required for this calculation.

Take iid rows with a fixed true signature in dimension $d\ge2$ with uniform margins and copula density $f(\{\sum_j\epsilon_j u_j\})$, where $\epsilon_j=1-2s_j\in\{-1,1\}$, $\{z\}=z-\lfloor z\rfloor$, and $f$ is a probability density on $[0,1]$. For continuous original margins one may first transform to uniform margins, since the ranks remain unchanged almost surely. Write
$$
 Y_i=\left\{\sum_j\epsilon_j U_{ij}\right\},\quad
 \widehat Y_i=\left\{\sum_j\epsilon_j R_{ij}/n\right\},\qquad
 \widehat f_n(x)=\frac1{nh}\sum_i K((x-\widehat Y_i)/h).
$$
Here $R_{ij}$ is the rank of $U_{ij}$ in its column. This is [equation (31)](https://arxiv.org/html/2509.26635v1#S4.E31) since reflection adds an integer to the signed sum.

**Theorem.** Fix $0<x<1$ where $f(x)>0$ and $f(x+v)=f(x)+f'(x)v+O(v^2)$. Let $K$ be an even unimodal twice differentiable probability density with bounded first and second derivatives. For some $\beta>0$, assume
$$
 K(z)=O(|z|^{-3-\beta}),\qquad K''(z)=O(|z|^{-\beta})
 \quad (|z|\to\infty).
$$
For deterministic bandwidths $h=h_n>0$, if $nh^5\to0$ and $nh^{5-2\beta/(1+\beta)}\to\infty$, then
$$
 \sqrt{nh}\,(\widehat f_n(x)-f(x))
 \ \Rightarrow\ \mathcal N\left(0,f(x)\int_{\mathbb R}K^2\right).
$$
In particular the bandwidth condition uses no unknown coupling exponent. We impose no separate tail assumption on $K'$ and no global bound on $f$. Put $a=\beta/(1+\beta)$. In the source the lower bandwidth exponent $\gamma$ is at least $5-2a$, so the original conditions imply the ones above.

**Proof.** Integrate out any one coordinate in a row using the circular change of variables to $Y_i$. The joint law of $Y_i$ and the remaining $d-1$ coordinates has density $f(y)$ times the uniform product density. In particular, for each fixed $j$, the entire sample of true $Y_i$ is independent of the entire $j$th column of observations. This is a separate independence for each column. It does not hold jointly across all columns.

Put $D_{ij}=R_{ij}/n-U_{ij}$ and $\Delta_i=\sum_j\epsilon_jD_{ij}$. The univariate empirical CDF bound gives $\max_{i,j}|D_{ij}|=O_{\mathbb P}(n^{-1/2})$ and likewise for $\max_i|\Delta_i|$. Also $\widehat Y_i=\{Y_i+\Delta_i\}$. Choose $c>0$ so small that $[x-2c,x+2c]\subset(0,1)$ and the expansion and a bound for $f$ hold there. On the event $\max_i|\Delta_i|<c/2$, of probability tending to one, we may discard all indices with $|Y_i-x|>c$ in both estimators, true and ranked. Each such kernel argument is at least $c/(2h)$ in absolute value even if wrapping occurs. The discarded terms on the scale $\sqrt{nh}$ are bounded by $O(\sqrt{nh^5}\,h^\beta)=o(1)$. On the retained rows no wrapping occurs.

In the Taylor expansion of the ranked estimator about the true one, put $Z_i=(x-Y_i)/h$, $I_i=\mathbf1_{\{|Y_i-x|\le c\}}$. The first-order term, after multiplication by $\sqrt{nh}$, is
$$
 -\frac{\sqrt{nh}}{nh^2}\sum_j\epsilon_j \sum_i D_{ij} I_i K'(Z_i).
$$
Write $L_i=I_iK'(Z_i)$. These linear terms are defined on the entire sample space. We use the no-wrap event only for the Taylor comparison. The mean of $L_i$ is $O(h^2)$. The constant part of $f$ integrates to zero against the odd derivative on the symmetric interval, the remainder is bounded by a constant times $h|Z_i|$, and $\int |zK'(z)|\,dz<\infty$ by unimodality and integration by parts. Also $\mathbb E L_i^2=O(h)$ since $K'$ is bounded and integrable. Conditional on column $j$, the $L_i$ remain iid with these moments. The resulting conditional mean of that column's contribution is $O_{\mathbb P}(\sqrt h)$ using $\sum_i |D_{ij}|=O_{\mathbb P}(\sqrt n)$. Its conditional variance is $O_{\mathbb P}(1/(nh^2))$ using $\sum_i D_{ij}^2=O_{\mathbb P}(1)$. Thus every contribution is $o_{\mathbb P}(1)$ by conditional Chebyshev, and there are only finitely many. In this step one averages the conditional probability bound truncated at one, which tends to zero in probability and is bounded.

The fraction of rows within $h^a$ of $x$ is $O_{\mathbb P}(h^a)$ by the local bound on $f$ and Markov's inequality. For these rows use boundedness of $K''$. On the other retained rows every intermediate Taylor argument has magnitude at least $h^{a-1}/2$ with probability tending to one, since $\max_i|\Delta_i|=o_{\mathbb P}(h^a)$. Here $K''=O(h^{(1-a)\beta})=O(h^a)$. The total scaled remainder is therefore
$$
 O_{\mathbb P}\left(\frac{\sqrt{nh}}{h^3}\max_i\Delta_i^2\, h^a\right)
 =O_{\mathbb P}\big((nh^{5-2a})^{-1/2}\big)=o_{\mathbb P}(1).
$$

For completeness the ordinary iid estimator using $Y_i$ has bias $O(h^2)$ by the expansion at $x$, symmetry and the finite second moment of $K$. The omitted kernel tail in the mass integral is $O(h^{2+\beta})$. Also $h^{-1}\mathbb E K(Z_i)^2\to f(x)\int K^2$ by local dominated convergence and the kernel decay outside the fixed neighborhood. Each centered summand in the scaled average is $O(1/\sqrt{nh})$, so the triangular-array central limit theorem applies. The bias vanishes on the same scale, and the negligible difference proved above transfers this limit to the ranked estimator. $\square$

The argument is unchanged with divisor $n+1$. In that case use $D_{ij}=R_{ij}/(n+1)-U_{ij}$, which differs by at most $1/n$ and is still a function of just one column.
