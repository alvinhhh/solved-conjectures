# Testing a distribution by its powers

[Question](README.md) · [Which sets of powers occur?](SETS.md) · [Lean](../../lean/PowersConstant.lean)

Write $H(t)=\Pr(\log X\le t)$ and, for $h>0$, write
$$
 M_h(t)=H(t+h)-H(t)=\Pr(t<\log X\le t+h).
$$
No density is assumed. A distribution is unimodal if its CDF is convex up to some point and concave thereafter. We include the mode in both intervals. Right continuity gives the concave endpoint inequality. On the left, raising the endpoint from the left limit to the value at the mode preserves convexity. An atom at the mode is allowed. For a nonnegative function, log-concavity means its positive set is an interval and its logarithm is concave on that interval.

**Theorem.** If $X>0$ almost surely and $E\subseteq\mathbb R$ is dense, then the following are equivalent.

1. $X^r$ is unimodal for every nonzero $r\in E$.
2. Each $M_h$ is log-concave.
3. $X^r$ is unimodal for all real $r$.
4. The distribution of $\log X$ is a log-concave probability measure.

Lean proves the equivalence of the first three tests, including the zero power in item 3. The identification with item 4 is given below in writing. The direct proof of Simon’s density condition works independently of that identification. For a nonconstant variable the fourth assertion says that $\log X$ admits a log-concave density. A point mass also satisfies all four assertions in the measure formulation.

## From powers to interval probabilities

Fix $r\ne0$. Use the increasing coordinate
$$
 V(t)=\operatorname{sgn}(r)\exp(rt).
$$
Thus $V(\log X)$ has the law of $X^r$ or its reflection. Reflection preserves unimodality. In detail, the reflected CDF is $1-F((-x)-)$, using the left limit of the original CDF. Away from the mode the CDF is continuous, and at the mode the only possible jump is upwards. The reflected CDF is convex before the reflected mode, concave afterwards and right-continuous. Increasing the final value of the convex part preserves its convexity. This also explains the choice of half-open intervals in $M_h$.

Consider the secant average
$$
 Q_h(t)=\frac{H(t+h)-H(t)}{V(t+h)-V(t)}.
$$
For a unimodal law in the $V$ coordinate, $Q_h$ cannot have a strict dip. That is, for every $x<y<z$ we have $Q_h(y)\ge\min(Q_h(x),Q_h(z))$.

Here are the details, including overlapping intervals. If the whole window lies to the left of the mode, increasing both endpoints increases the secant slope by convexity. To the right, both moves decrease it. Suppose the middle window straddles a mode $V(m)$. Replace $x$ by $\max(x,m-h)$ and $z$ by $\min(z,m)$. Neither change lowers the corresponding outer average. For $m-h\le t\le m$ the numerator is concave as a function of $u=V(t)$, because the two terms are a concave CDF evaluated at $e^{rh}u$ and the negative of a convex CDF evaluated at $u$. Its denominator $(e^{rh}-1)u$ is positive and affine. A quotient of this form has interval superlevel sets, by subtracting a multiple of the denominator. This proves the assertion. A mode outside the open coordinate range leaves just one monotone part.

The next step is the one-dimensional linear perturbation criterion for convexity, credited to Crouzeix by [Khanh and Lassonde](https://arxiv.org/pdf/1502.03897#page=1). We spell it out for interval probabilities, including zero masses and a dense set of tested exponents.

Since $V(t+h)-V(t)=|e^{rh}-1|e^{rt}$, the same no-dip inequality holds for $M_h(t)e^{-rt}$. For positive outer masses at $x,z$, any tested exponent forces a positive middle mass. If log-concavity fails, the open interval
$$
 \left(\frac{\log M_h(y)-\log M_h(x)}{y-x},
       \frac{\log M_h(z)-\log M_h(y)}{z-y}\right)
$$
is nonempty. Every exponent inside makes the middle tilted value strictly smaller than both outer values. Density supplies a nonzero tested exponent inside, a contradiction. This proves $1\Rightarrow2$.

## From interval probabilities back to powers

Suppose 2 holds. The tilt $M_h(t)e^{-rt}$ is log-concave for every real $r$. When $r\ne0$ this gives the no-dip inequality for $Q_h$. We give the direct CDF proof to account for atom and endpoint conventions.

Write $s(a,b)=(H(b)-H(a))/(V(b)-V(a))$ for $a<b$. There cannot be
$$
 a<b<c\le d<e<f,\qquad s(a,b)>s(b,c),\qquad s(d,e)<s(e,f).
 \tag{1}
$$
Indeed, take $k$ strictly between the first two slopes. The function $G=H-kV$ increases strictly in value from $a$ to $b$ and decreases strictly in value from $b$ to $c$. For every sufficiently small $h>0$, some step starting at $x\in[a,b)$ has $G(x+h)>G(x)$. Starting at $a$, step by $h$ until reaching or passing $b$. The final value exceeds $G(a)$ by right continuity at $b$. The same reasoning from $b$ to $c$ gives a step at $y\in[b,c)$ with $Q_h(y)<k<Q_h(x)$. Applying this argument to the last two slopes, with a separate threshold, gives $z\in[d,e)$ and $w\in[e,f)$ with $Q_h(z)<Q_h(w)$ for the very same $h$. The no-dip inequality at $x,y,z$ forces $Q_h(z)\le Q_h(y)$, and the inequality at $x,z,w$ is then impossible.

The absence of (1) gives the required shape. Take the infimum $m$ of the right endpoints $c$ of triples with a strict decrease in consecutive slopes. Before $m$ all slopes are ordered for convexity. After $m$ a strict increase would follow a strict decrease, contrary to (1). These inequalities extend to $m$ by monotonicity of $H$ from the left and right continuity from the right. If there are no such endpoints the convex part is the whole range. If their infimum is $-\infty$, the concave part is the whole range.

For completeness, this argument applies on the full output line. Write $F$ for the CDF of $V(\log X)$, so $F(V(t))=H(t)$. In any putative pattern (1) on that line with ordinary secants of $F$, one must have $F(b)>0$ and $F(e)<1$. Thus $b,c,d,e$ are in the open range of $V$. If $a$ is outside that range, replace it by an interior point approaching the lower endpoint. The first slope stays strictly above the second, since $F$ tends to zero there and the distance to $b$ can only shrink in the limit. Likewise an exterior $f$ can be moved to the upper endpoint from inside, where $F$ tends to one. This would give (1) in our coordinates. Finally a nonconstant bounded CDF cannot be convex on all of $\mathbb R$ or concave on all of $\mathbb R$, by extrapolating any positive secant. This proves $2\Rightarrow3$, and $3\Rightarrow1$ is immediate.

## Standard identification of the measure condition

A log-concave measure assigns log-concave masses to translates of any interval, since the Minkowski interpolation of two translates is the corresponding translate. Conversely suppose all $M_h$ are log-concave. If $U$ is uniform on $[0,1]$ independent of $Z=\log X$, then $Z-hU$ has a density $M_h/h$ by conditioning on $Z$. A choice of half-open ends in the uniform density gives exactly this version, even for atomic $Z$. These log-concave laws converge weakly to the law of $Z$ as $h\downarrow0$. Thus 2 is equivalent to 4 by [Saumard and Wellner, Proposition 3.6](https://arxiv.org/pdf/1404.5886#page=18) and the density characterization [Theorem 2.7](https://arxiv.org/pdf/1404.5886#page=6).

If $X$ is nonconstant, the affine hull of the support of $Z$ is the real line. A log-concave density $g$ of $Z$ corresponds to a density $f$ of $X$ with $f(e^t)=e^{-t}g(t)$. The exponential factor adds only a linear term to the log density. Hence 4 is precisely Simon's condition (1.1) in the nonconstant case.

## A direct proof of the density criterion

The following argument gives a density without a weak-limit theorem. Assume 2 and take a nonconstant $X$. Choose two intervals $(a,b]$ and $(c,d]$ of positive log-law mass with $b<c$. Such intervals exist around any two distinct support points. Put $D=(c-b)/8$.

**A uniform bound.** For $0<h\le1$, on each interval there is a starting point $t$ with $M_h(t)\ge mh$, for a constant $m>0$ independent of $h$. Indeed, from the left endpoint take steps of length $h$ until passing the right endpoint. The window masses telescope to at least the interval mass. There are at most $1+\ell/h$ steps for an interval of length $\ell$, so one may take $m$ to be the smaller of the two ratios of mass to $1+\ell$.

Fix $x$ and choose $t$ from the farther interval, so $|t-x|\ge4D$. Between distances $D$ and $2D$ from $x$ towards $t$, some $s$ has $M_h(s)\le h/D$. Indeed, start at the left endpoint of this strip and take $\lfloor D/h\rfloor+1$ steps. Their masses sum to at most one. If $M_h(x)>h/D$, log-concavity and $|s-x|\le|t-s|$ give
$$
 M_h(x)\,mh\le M_h(x)M_h(t)\le M_h(s)^2\le h^2/D^2.
$$
For the middle inequality, the log value at $s$ lies above the chord and is strictly smaller than the value at $x$. Thus the chord decreases towards $t$, and its value at $s$ is at least its midpoint value. For $h\ge1$ the bound $M_h(x)\le1$ suffices. We obtain $M_h(x)\le C h$ for all $x,h$ with $h>0$.

**The density.** Now $H$ is Lipschitz. Since 2 implies 3, the CDF of $X$ is convex or concave on some right neighbourhood of each $e^x$, with the left endpoint included. Its right secants
$$
 \frac{M_h(x)}{e^{x+h}-e^x}
$$
are monotone there as functions of $h$ and bounded by $C e^{-x}$. Consequently $g(x)=\lim_{h\downarrow0}M_h(x)/h$ exists everywhere. It agrees almost everywhere with $H'$, and absolute continuity gives $H(b)-H(a)=\int_a^b g(t)\,dt$. Passing the multiplicative log-concavity inequality to the pointwise limit shows that $g$ is log-concave, including at support endpoints. Substituting $y=e^t$ gives the required density $f(y)=g(\log y)/y$ for $y>0$, extended by zero elsewhere.

**The converse.** Given Simon’s density $f$, take $g(t)=e^t f(e^t)$. For $r\ne0$, each secant $s(a,b)$ above is the average of $g(t)/(|r|e^{rt})$ with positive weight $|r|e^{rt}$ on $(a,b)$. The averaged function is log-concave. If (1) held, one could choose a point in each of its four successive open intervals so that the first value exceeds the second and the third is less than the fourth. To do so, put a threshold strictly between the two averages of each pair. Each interval must contain a point strictly on its side of that threshold. The smaller of the two middle values would then be strictly below both outer values, which is impossible. The CDF argument above gives unimodality. The zero power is identically one.

Finally, a positive constant has a point mass for every power and has no Lebesgue density. This is the only exception to the literal density equivalence.
