# Stochastic order of weighted Lévy increments

[Liu and Mao, conclusion, p. 22](https://arxiv.org/pdf/2609.25452v2#page=22) ask for a characterization allowing infinite variation. Their Proposition 1(ii) already gives the two shape restrictions on the jump tails in the absence of a Gaussian part. The additional condition below compares the two tails at zero through their limiting slopes. It also determines the exact shift that works simultaneously at every time. The [one-copy variant](ADDITIVE.md) treats their relation (1). The [projection test](PROJECTIONS.md) addresses their multidimensional question, with [two distinct sharp thresholds](MIXED.md) for a dependent family.

[Chen, Hu, Shneer and Zou, §5](https://arxiv.org/pdf/2505.01739#page=20) ask for a sufficient condition for their relation (SD) without a lower bound on the variables. The following gives one on the whole real line. It becomes an equivalence if the property is required along a convolution semigroup.

Let $L$ be any real Lévy process starting at zero with Gaussian variance coefficient $\sigma^2$, arbitrary drift and Lévy measure $\nu$. A probability vector here is finite and may have zero entries. Write $a\succeq b$ if $a$ majorizes $b$, so $a$ is the more concentrated vector. For independent copies $L_i$ let
$$
 S_w(t)=\sum_i w_i L_i(t),\qquad H(w)=-\sum_i w_i\log w_i,\qquad 0\log0=0 .
$$
Weights with any common positive total reduce to this case by rescaling. A common total of zero gives equality. Define
$$
 T_+(s)=\nu((s,\infty)),\qquad T_-(s)=\nu((-\infty,-s)),\qquad
 h_\pm(u)=T_\pm(1/u)\quad(s,u>0),\qquad h_\pm(0)=0.
$$

## Theorem

The following three conditions are equivalent.

1. $S_a(t)\le_{\rm st} S_b(t)$ for every $t>0$ and every $a\succeq b$ in every dimension.
2. For each $q\in[0,1]$, along some positive times tending to zero, possibly depending on $q$,
   $S_{(q,1-q)}(t)\le_{\rm st} S_{(1/2,1/2)}(t)$.
3. $\sigma^2=0$, $h_+$ is concave, $h_-$ is convex on $[0,\infty)$, and $h_+\ge h_-$.

Under these conditions the two limits
$$
 c_\pm=\lim_{u\to\infty} h_\pm(u)/u
$$
are finite. For each $a\succeq b$ the **largest** constant $d$ such that
$$
 S_a(t)+dt\le_{\rm st} S_b(t)\qquad\text{for every }t>0
$$
is
$$
 \boxed{d=(c_+-c_-)\big(H(b)-H(a)\big).} \tag{1}
$$
Even if an inequality with some $d$ is required only along one sequence of times tending to zero, that $d$ cannot exceed (1).

The shape requirements make $h_+(u)/u$ nonincreasing and $h_-(u)/u$ nondecreasing, by comparison of chords from zero. Consequently the last inequality in condition 3 is equivalent to $c_+\ge c_-$ with both limits finite. No condition is imposed on the drift of $L$.

## Small-time tests

Use the truncation $k_R(z)=\max(-R,\min(R,z))$. For a fixed pair of probability vectors define
$$
 \Delta f(z)=\sum_i\big(f(b_i z)-f(a_i z)\big).
$$
If $S_a(t)+dt\le_{\rm st}S_b(t)$ along positive times tending to zero, then every increasing smooth bounded $f$ whose derivative is compactly supported satisfies
$$
 d f'(0)\le
 \frac{\sigma^2}{2}\Big(\sum_i b_i^2-\sum_i a_i^2\Big)f''(0)
       +\int \Delta f(z)\,\nu(dz). \tag{2}
$$
Indeed apply the Lévy generator at zero. Both the linear drift and the linear compensation terms cancel because the weights have equal sum. The integral converges absolutely by the quadratic Taylor bound near zero.

Here is a justification for this test class. For a compactly supported smooth test, differentiating the Fourier multiplier $\exp(t\Psi(\xi))$ for the process gives
$P_t f-f=\int_0^t P_s A f\,ds$, with $A$ given by the Lévy–Khintchine formula. This follows by Fourier inversion since $\Re\Psi\le0$ and $|\Psi(\xi)|=O(1+\xi^2)$. Multiply the bounded test by a smooth cutoff equal to one on $[-R,R]$, obtained by scaling a fixed cutoff with $R\ge1$. These products and their first two derivatives are uniformly bounded and converge pointwise. Taylor's bound on small jumps and finite mass on large jumps permit dominated convergence in $A$ and in the integrated identity. The resulting $Af$ is bounded and continuous by the same estimates. Stochastic continuity now gives the derivative at zero. Apply this separately to the two sums, including the drift $d$ on the first.

Assume 2. In (2) take $d=0$, $a=(1,0)$ and $b=(1/2,1/2)$. Choose $f$ of the test class with $f''(0)>0$, for instance by taking $f'$ to be a nonnegative smooth bump increasing at zero. Replace $f$ by $\varepsilon^2 f(\,\cdot\,/\varepsilon)$. The second derivative at zero is unchanged, while the jump integral tends to zero. Its integrand converges pointwise to zero and is bounded by $C\min(z^2,1)$ for $0<\varepsilon\le1$. Since the Gaussian coefficient in (2) is $-\sigma^2/4$, we obtain $\sigma^2=0$.

For arbitrary $a=(q,1-q)$ and $b=(1/2,1/2)$ approximate $\mathbf1_{(s,\infty)}$ and $-\mathbf1_{(-\infty,-s)}$ by increasing smooth tests, using transitions outside $[-s,s]$ and value zero at the inner endpoints. Dominated convergence uses only the finite mass of $|z|\ge s$. We get
$$
 2h_+(1/(2s))\ge h_+(q/s)+h_+((1-q)/s)
$$
and the reverse inequality for $h_-$. Taking $s=1/(x+y)$ and $q=x/(x+y)$ gives the midpoint inequalities on the entire nonnegative half-line. The tails are nondecreasing and locally bounded in this coordinate, and tend to zero at the origin because the mass outside $[-s,s]$ tends to zero as $s\to\infty$. Dyadic interpolation followed by monotone squeezing gives the full concavity and convexity.

Use $a=(1,0)$ again and take $f=k_R$ in (2). This is legitimate by smoothing with a symmetric compactly supported mollifier of radius less than $R/2$, then taking its radius to zero. The smoothed test is exactly linear on $[-R/2,R/2]$, so the difference there vanishes. Since $2k_R(z/2)=k_{2R}(z)$, we obtain
$$
 0\le \int_R^{2R}\big(T_+(s)-T_-(s)\big)\,ds . \tag{3}
$$
The difference $h_+-h_-$ is concave and zero at zero. If negative at $u>0$, it would be strictly negative on $[u,\infty)$ by the chord inequality, contradicting (3) for $2R<1/u$. This proves 3.

## The drift left by clipping

Assume condition 3 from now on. Write $T=T_+-T_-$ and $c=c_+-c_-$. For a probability vector $w$ put
$$
 B_\varepsilon(w)=
 \int\sum_i\big(k_\varepsilon(w_i z)-w_i k_\varepsilon(z)\big)\,\nu(dz).
$$
The integrand vanishes for $|z|\le\varepsilon$. For $w_i>0$ use $k_\varepsilon(w_i z)=w_i k_{\varepsilon/w_i}(z)$ and integrate the indicator of the intervening interval to get
$$
 B_\varepsilon(w)=\sum_{i:w_i>0} w_i\int_\varepsilon^{\varepsilon/w_i}T(s)\,ds
 \ \longrightarrow\ c H(w). \tag{4}
$$
For an individual positive weight $v$, the error before multiplying by $v$ is at most
$$
 \log(1/v)\sup_{\varepsilon\le s\le\varepsilon/v}|sT(s)-c|,
$$
which tends to zero. There are only finitely many terms. Formula (2) with $f=k_\varepsilon$, justified by the same smoothing as for (3), therefore gives
$d\le\lim_{\varepsilon\downarrow0}(B_\varepsilon(b)-B_\varepsilon(a))$, the upper bound in (1).

## Sufficiency and sharpness

Assume 3. Write $\gamma$ for the drift of $L$ relative to $k_1$. Approximate $S_w$ by a drift plus a compound Poisson process. The jumps of the latter are the nonzero images
$$
 w_i z-k_\varepsilon(w_i z)
$$
of the independent jump measures, each of intensity $\nu(dz)$ per unit time. Use drift
$$
 D_\varepsilon(w)=\gamma+
  \int\sum_i\big(k_\varepsilon(w_i z)-w_i k_1(z)\big)\,\nu(dz).
$$
These intensities are finite after removing zero jumps. The characteristic exponents converge to those of $S_w$: in the integral for each coordinate, set $u=w_i z$ and combine terms as
$$
 e^{i\xi(u-k_\varepsilon(u))}-1-i\xi(u-k_\varepsilon(u))
       +i\xi(u-w_i k_1(z)).
$$
For $|z|\le1$ the last term vanishes and the first three terms are bounded in absolute value by $\xi^2 z^2/2$. For $|z|>1$ use the unexpanded expression $e^{i\xi(u-k_\varepsilon(u))}-1+i\xi(k_\varepsilon(u)-w_i k_1(z))$, bounded by $2+2|\xi|$ for $\varepsilon\le1$. Dominated convergence and the continuity theorem give weak convergence at each time.

For $s>0$ the positive and reflected negative jump tails of the approximant are
$$
 \sum_i h_\pm(w_i/(s+\varepsilon)).
$$
By majorization the positive tail increases from $a$ to $b$ and the negative one decreases. Pad the two finite jump measures with mass at zero to a common positive total. After normalization their jump laws are stochastically ordered, including at zero by taking limits. Use the same Poisson clock and the same uniform variates in their quantile functions. The jump sum for $a$ is then at most that for $b$ at every time.

The drift difference is exactly $D_\varepsilon(b)-D_\varepsilon(a)=B_\varepsilon(b)-B_\varepsilon(a)$. Thus the approximant for $a$ plus this difference times $t$ is dominated by that for $b$. Taking weak limits and using (4) proves (1) with equality in the rate. As $c\ge0$ and entropy is Schur concave, condition 1 follows. Condition 1 implies 2 immediately.

## Examples and scope

* With finite jump intensity and no negative jumps, the condition reduces to inverted concavity of the positive jump law, in agreement with the compound Poisson result in [Chen et al.](https://arxiv.org/pdf/2505.01739). A bounded nonnegative convex $h_-$ vanishing at zero must vanish identically. Thus finite negative jump activity is impossible unless there are no negative jumps.
* Linear functions $h_\pm(u)=c_\pm u$ give the familiar index-one stable comparison. In that case the two jump laws after summing weights coincide, and the entropy correction accounts for the entire translation.
* A full-support nonstable example with a strictly positive correction for every genuine averaging is
  $h_+(u)=2u$ and $h_-(u)=u^2/(1+u)$. Its tails are $2/s$ and $1/(s(1+s))$, both valid Lévy tails. The latter function in $u$ has second derivative $2/(1+u)^3$. Here $c_+=2$ and $c_-=1$. The law has full support at every positive time because the Lévy measure charges every nonempty interval on each side of zero. More explicitly, split off the compound Poisson jumps of absolute size greater than one. One positive and one negative such jump have a sum with full support, an event of positive probability independent of the remaining summand. The unequal, nonproportional tails exclude stability.

The criterion is sufficient for the law at time one without any support restriction. Necessity concerns the semigroup requirement. We make no necessity or optimal-shift claim for an isolated time.
