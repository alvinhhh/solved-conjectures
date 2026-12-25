# Relation to earlier stable-density results

There are two useful routes through earlier work. Neither is needed in the [proof](PROOF.md).

* [Fourati, Theorems 4.1 and 5.1(1)](https://arxiv.org/pdf/1604.07705#page=7) would give a short argument for the single positive stable variable. Write $\beta=a/(1-a)$ and let $G$ be the density of $Z_a^{-\beta}$. For $1/2<a<1$, taking the asserted decrease of $\theta$ from $a$ to $1/2$ as given, differentiation and integration by parts give
  $$
  T(z)=-zG'(z)/G(z)=\delta z+a-\int_0^\infty\frac z{z+t}\,(-d\theta(t)).
  $$
  This is strictly convex in $z>0$ since the positive measure has mass $a-1/2$. With $z=e^{-\beta x}$ the log-density score $-f'_{a,1}(x)/f_{a,1}(x)$ equals $\beta(1-T(z))$. Thus it crosses each level at most twice. See also [Fourati, Remark 10.1](https://arxiv.org/pdf/1309.1045v2#page=6).

  We keep the implication conditional. In the 2016 preprint the increase stated in Lemma 5.2(2) appears to fail as printed. For $a=2/3$, put $u=rt$ in (4.2) and $R=r^{1-a}$. Then
  $$
  -r^a\Re G(-r+i0)=\frac1{2\pi\beta R}\Im\int_0^\infty \exp(-u+R e^{2\pi i/3}u^a)\,du .
  $$
  The limit as $R\downarrow0$ is $\Gamma(1+a)\sin(2\pi/3)/(2\pi\beta)>0$, by differentiating at zero. The absolute value is at most $1/(2\pi\beta R)$, hence tends to zero at infinity. This observation concerns the supporting lemma and leaves the monotonicity of $\theta$ itself undecided here.

* [Kwaśnicki, Theorem 1.1](https://arxiv.org/pdf/1710.11023) and [Kwaśnicki–Simon, Corollary 1.9](https://arxiv.org/pdf/1910.07752#page=5) supply a general factorization behind the two-variable argument. In their Fourier convention the level function is $\lfloor s/a\rfloor-\lfloor s\rfloor$ for $s>0$ and the negative of the corresponding expression with $b$ at $-s$ for $s<0$. This follows by expanding the gamma factors by Euler's product. On the positive half it equals either $\lfloor s(1/a-1)\rfloor$ or that integer plus one, so it crosses every integer level at most once. Thus one can start from their convolution of an AM-CM measure and a Pólya frequency law. The tilted difference in §2 has the required sign restriction on the AM-CM factor, and convolution with one-sided exponentials preserves it. For a singular factor, truncate its two exponential mixtures to bounded rates and replace any atom at zero by a right exponential of rate tending to infinity. Approximate the Pólya frequency law by translated finite convolutions of one-sided exponentials. Weak convergence suffices because three strict signs for the continuous limiting difference would persist on integration against three nonnegative continuous functions supported in disjoint ordered intervals. This gives another route to the turn bound. The endpoint analysis, threshold and stationary-point claims require additional arguments.

## A log-slope question

The result also verifies the shape suggested immediately after [(12) in Simon, *Total positivity in stable semigroups*](https://arxiv.org/pdf/1412.0132#page=14). If $p_a$ is the density of $Z_a$ and $1/2<a<1$, then $t p_a'(t)/p_a(t)$ strictly decreases to one minimum and then strictly increases.

Indeed this expression equals $-1-S(\log t)$ with $S=-f'_{a,1}/f_{a,1}$. For positive levels the strict superlevel sets of $S$ are intervals by §2, by inserting an intermediate level if equality occurs at the middle point. For $v\le0$, $e^{vx} f_{a,1}(x)$ rises and then falls by reflection and the $a=1$ case of §4 (for $v=0$, use §2 and decay at both ends). Hence $S$ cannot cross any such level downwards, and an intermediate level again rules out a disconnected strict superlevel set. By §3, $S$ is nonpositive far to the left and approaches $a$ from above on the right. Thus its maximum is attained in the interior. The interval property yields monotonicity on either side of a maximum, and analyticity excludes any flat interval. Simon's Proposition 4 established the decrease up to the mode of $p_a$.
