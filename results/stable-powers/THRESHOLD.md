# The movement of the threshold

These are written refinements of the [classification](PROOF.md). Use its notation and the [stationary point result](STATIONARY.md). Let $S_{a,b}=-f'_{a,b}/f_{a,b}$. For $1/2<a<1$ the unique point of maximum is denoted by $x_{a,b}$.

We will repeatedly use a simple localization principle. Every positive superlevel set of $S_{a,b}$ is an interval. If an interior sample beats the two endpoints of a compact interval and is positive, the global maximum lies in that interval. Indeed any equally high value outside it would force the intervening endpoint to be at least as high. This works also after monotone changes of the spatial coordinate and increasing affine changes of score, provided the winning original score is positive.

## Dependence on the parameters

For fixed $b$, $R$ is strictly increasing in $a$ on $(0,1)$. For fixed $a>1/2$ it is strictly increasing in $b$ on $(0,1]$. For $a\le1/2$ it is just $a$. Indeed, when $a_1<a_2$ the first log-ratio is the second plus an independent $\log Z_{a_1/a_2}/a_2$, by (1). Decreasing $b$ similarly adds the negative of such an independent variable. Since the densities and their derivatives are bounded, differentiating the convolution shows that the output score is a weighted average of translates of the input score, with weights proportional to the input density. Each average is strictly below the finite input supremum by positivity of the added noise density and nonconstancy of the score. Evaluate at the maximizing point of the output whenever its first parameter exceeds $1/2$. The remaining claims follow from the known value below and at $1/2$.

In the open region $1/2<a<1$, $0<b<1$, both $x_{a,b}$ and $R(a,b)$ are smooth. Differentiation of (1) in the parameters to any finite order is justified locally by uniform exponential decay with polynomial and logarithmic factors, by Stirling's formula and its differentiated versions. The maximum of the score has strictly negative second derivative by the double zero in the stationary point result. Apply the implicit function theorem and the localization principle in a small closed interval about the maximum. There is continuity also at $b=1$ by the same reasoning. At $a=1/2$ continuity follows from $a\le R(a,b)\le R(a,1)$ and the expansion below.

## The onset at one half

For fixed $0<b\le1$ and $\varepsilon=a-1/2\downarrow0$,

$$
 R(a,b)=a+
 \frac{3\pi^2\Gamma(1+1/b)^2}
 {8\Gamma(1+1/(2b))\Gamma(1+3/(2b))}\,\varepsilon^2
 +o(\varepsilon^2). \tag{4}
$$

In particular $R(a,1)=a+\pi\varepsilon^2+o(\varepsilon^2)$.

Take the first three terms in (3) of the main proof, shifting to $d=7/4$ for all sufficiently small $\varepsilon$. Stirling's bound is uniform here. Put $e^{-ax}=\varepsilon u$ for $u$ in any compact subinterval of $(0,\infty)$. Since $d>3a$ by a uniform margin, the remainder in $e^{ax}f$ and in its derivative is $o(\varepsilon^2)$. Write
$$
 A=\Gamma(1+1/(2b))/\pi,\quad B=\Gamma(1+1/b),\quad C=\Gamma(1+3/(2b))/(6\pi).
$$
Then $A_1\to A$, $A_2\sim B\varepsilon$, $A_3\to-C$. Uniformly on these compact sets,

$$
 \frac{S_{a,b}(x)-a}{\varepsilon^2}
 \longrightarrow \frac{Bu-2Cu^2}{2A}.
$$

Bracket the positive vertex $u=B/(4C)$ between two fixed positive numbers. Localization and uniform convergence give (4), and $e^{-a x_{a,b}}\sim\varepsilon B/(4C)$.

## Sending the reflected index to zero

Fix $1/2<a<1$. Define
$$
 F(s)=\frac{\Gamma(1-s/a)\sin(\pi s)}{\pi s},\quad
 B(s)=(s-a)F(s),\quad A=\frac{\sin(\pi a)}{\pi},\quad
 u_0=1+\frac{B''(1)}{2B'(1)} .
$$
Here $B(1)=0$, $B'(1)=-(1-a)\Gamma(1-1/a)>0$. As $b\downarrow0$,

$$
 R(a,b)-a\sim
 \frac{B'(1)\exp[-1-(1-a)u_0]}{(1-a)A\sqrt{2\pi a}}\,
 b^{3/2}\exp\!\left[-\frac{1-a+a\log a}{b}\right]. \tag{5}
$$

To prove this, shift the contour in (1) to $\Re s=1$. We cross only the first pole, since $a<1<2a$. Put $L=b^{-1}\log(1/b)$, $x=L+u$, and set
$$
 J_b(P)=\frac1{2\pi}\int_{\mathbb R}e^{-itx}
  \frac{\Gamma(1+(1+it)/b)}{\Gamma(1+1/b)}P(1+it)\,dt ,
 \qquad D_b=e^{-(1-a)x}\Gamma(1+1/b).
$$
With $g_a=e^{ax}f_{a,b}$ this gives the exact identities
$$
 g_a=A\Gamma(1+a/b)+D_b J_b(F),\qquad -g_a'=D_b J_b(B).
$$

For $P=F,B$ the quadratic Taylor polynomial at $1$ can replace $P$ inside $J_b$ with an absolute error $O(b^2)$, uniformly in $u$. Indeed the squared modulus of the gamma ratio equals
$$
 \prod_{k\ge1}\left(1+\frac{t^2}{(1+kb)^2}\right)^{-1}.
$$
For $|t|\le1$ use the first $\lfloor1/b\rfloor$ factors to bound the modulus by $\exp(-c t^2/b)$. For $|t|\ge1$ use the first $\lfloor |t|/b\rfloor$ to get $\exp(-c|t|/b)$, with an absolute $c>0$ for all small $b$. The Taylor error on the first range is bounded by a constant times $|t|^3$. On the second, Stirling's formula bounds $P$ by a polynomial times a fixed exponential, absorbed by the gamma ratio.

The inverse transform $J_b(1)$ is the density of $b^{-1}\log T$ for $T$ gamma distributed with shape $1+1/b$ and unit rate. Write this density as
$$
 j(x)=\frac{b\exp((1+b)x-e^{bx})}{\Gamma(1+1/b)} .
$$
The integrals of $it$ and $(it)^2$ against the same Fourier kernel are $-j'$ and $j''$. At $L+u$ for bounded $u$ we have uniformly
$$
 j\sim\sqrt{b/(2\pi)},\qquad j'/j=1+b-e^{bu}=b(1-u)+O(b^2),\qquad
 j''/j=-b+O(b^2).
$$
Consequently $J_b(F)=O(b^{3/2})$ and
$$
 J_b(B)=\frac{b^{3/2}}{\sqrt{2\pi}}B'(1)(u-u_0)+o(b^{3/2}).
$$
Stirling's formula also gives
$$
 \frac{D_b}{\Gamma(1+a/b)}\sim
 a^{-1/2}\exp[-(1-a+a\log a)/b-(1-a)u].
$$
The rate $1-a+a\log a$ is positive. Divide $-g_a'$ by $g_a$ to obtain $S_{a,b}-a$. On removing the common positive scale from this difference the limiting profile is proportional to $(u-u_0)e^{-(1-a)u}$. Its strict positive maximum occurs at $u_*=u_0+1/(1-a)$. Bracket that point with fixed endpoints and use localization. This proves (5) and $x_{a,b}=L+u_*+o(1)$.

## Approaching one without a reflected factor

With $b=1$ and $\delta=1/a-1\downarrow0$ we have
$$
 \delta R(a,1)\longrightarrow C,\qquad
 C=\max_{x\in\mathbb R}\frac{-u'(x)}{u(x)}, \tag{6}
$$
where $u$ is the density with characteristic function $\exp[-it\log(-it)]$ in the principal branch, taking value one at $t=0$. Thus the limit is a definite positive finite constant. This gives an equivalent in the regime where the original theorem bounds $R(a,1)$ above and below by constant multiples of $(1-a)^{-1}$.

Indeed the characteristic function of $W/\delta-\log\delta$ is
$$
 \delta^{-it}\frac{\Gamma(1-it/\delta-it)}{\Gamma(1-it/\delta)} .
$$
At each fixed $t\ne0$, the gamma ratio asymptotic gives the displayed limiting characteristic function, continuous at zero. The squared modulus of the approximating characteristic function is
$$
 (1+\delta)\frac{\sinh(\pi |t|/\delta)}
 {\sinh((1+\delta)\pi |t|/\delta)}
 \le (1+\delta)e^{-\pi |t|}.
$$
Hence the densities and their first derivatives converge uniformly by inversion. The limit density is real analytic, and its derivative still excludes $-,+,-$. The positivity argument in §3 of the main proof gives $u>0$. The rescaled scores, whose suprema are $\delta R(a,1)$, converge locally uniformly to $-u'/u$.

It remains to exclude escape of the maximum. For the limiting random variable $U$, $\mathbb E e^{-U}<\infty$ by weak convergence and truncation, since the corresponding expectation before passage to the limit is exactly $\delta\Gamma(2+1/\delta)/\Gamma(1+1/\delta)=1+\delta$. Yet $\mathbb E|U|=\infty$ since its characteristic function is not differentiable at zero. In particular the right tail cannot have a finite exponential bound. The score of $u$ has a positive value, preceded by a negative value, by the mean value theorem applied on the two sides of a positive density value. There must be some later value below that positive sample, for a uniform positive lower bound there would imply exponential decay by integration. The three points thus bracket the global maximum of every sufficiently close rescaled score. Local uniform convergence proves (6), including attainment and positivity. The interval property of strict superlevel sets passes to the limit by testing a slightly higher level, so analyticity also gives uniqueness of the maximum.

## Approaching one with a fixed reflected factor

For $0<b<1$ fixed, set $\kappa=b/(1-b)$. The growth is different:
$$
 R(a,b)\sim \kappa \log\frac1{1-a}\qquad (a\uparrow1). \tag{7}
$$

Let $\varepsilon=1-a$, $H=\log(1/\varepsilon)$ and $f_0=f_{1,b}$. On the Fourier axis the transform (1) and its first two derivatives in $\varepsilon$ near zero have uniform exponential decay up to polynomial factors. This follows from the strictly positive contribution $1/b-1$ to the decay rate and Stirling's formula. Taylor expansion under the integral, also with the multiplier $-it$, gives
$$
 f_{a,b}=f_0+\varepsilon K+O(\varepsilon^2)
$$
uniformly on the whole line, including first spatial derivatives. The derivative transform defining $K$ is
$$
 -s\psi(1-s)\,\frac{\Gamma(1+s/b)}{\Gamma(1+s)},
$$
where $\psi=\Gamma'/\Gamma$. Move this contour to any fixed $1<d<2$. The pole at $s=1$ has residue $-\Gamma(1+1/b)$. Therefore, writing $B=\Gamma(1+1/b)$, we have
$$
 K(x)=B e^{-x}+O(e^{-dx}),\qquad K'(x)=-B e^{-x}+O(e^{-dx}).
$$

For completeness the needed saddle estimate for $f_0$ is
$$
 \sigma=b^{1/(1-b)}e^{\kappa x},\qquad
 f_0(x)\sim\sqrt{\frac{\kappa\sigma}{2\pi b}}e^{-\sigma/\kappa},
 \qquad -f_0'(x)/f_0(x)\sim\sigma\qquad(x\to\infty).
$$
In the inverse Mellin integral shift to $s=\sigma+it$, crossing no pole. Stirling's formula uniformly in the right half-plane gives
$$
 e^{-sx}\frac{\Gamma(1+s/b)}{\Gamma(1+s)}
 =b^{-1/2}e^{-\sigma/\kappa}
 \exp\!\left(\frac{s\log(s/\sigma)-(s-\sigma)}{\kappa}\right)
 (1+O(1/\sigma)).
$$
The real part in the exponential is $-\sigma J(t/\sigma)/\kappa$, where
$J(v)=v\arctan v-\tfrac12\log(1+v^2)$. It is bounded above by $-c_b\min(t^2/\sigma,|t|)$ since $J'(v)=\arctan v$. Set $t=\sqrt{\kappa\sigma}\,w$. The exponential converges to $e^{-w^2/2}$ and is bounded for $\sigma\ge1$ by an integrable multiple of $\exp(-c'_b\min(w^2,|w|))$. Inserting $s/\sigma$ adds at most a linear factor in $|w|$ and gives the same limit. This proves both saddle estimates.

Choose $\sigma=\kappa\theta H$. Uniformly for $\theta$ in a compact subinterval of $(0,\infty)$, $\varepsilon K$ is positive of order $\varepsilon H^{-1/\kappa}$ and the Taylor errors are negligible compared to it. Meanwhile $f_0$ is of order $\sqrt H\,\varepsilon^\theta$. Thus for each fixed $\theta<1$ the score divided by $H$ tends to $\kappa\theta$, whereas for $\theta>1$ it tends to zero. On the whole compact interval it is bounded above by $\kappa\theta+o(1)$ uniformly, by expressing the score of $f_0+\varepsilon K$ as a convex combination of the scores of its two positive terms and using the uniform derivative error. Take any $0<\eta<1/2$. Samples at $1-2\eta,1-\eta,1+\eta$ bracket the maximum for small $\varepsilon$. The middle value gives a lower limit of at least $\kappa(1-\eta)$ and the uniform bound gives an upper limit of at most $\kappa(1+\eta)$. Let $\eta\downarrow0$ to prove (7).
