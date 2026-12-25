# Exactly two modes for the exceptional powers of positive stable laws

Write $Z_a$ for the law with Laplace transform $\exp(-t^a)$, $0<a\le1$, so $Z_1=1$. Take independent factors and set

$$
 W=\log Z_a-\log Z'_b,\qquad 0<a,b\le1,\qquad (a,b)\ne(1,1).
$$

Let $f=f_{a,b}$ denote its density. We prove below that it is strictly positive and real analytic. For $a<1$ define

$$
 R(a,b)=\sup_{x\in\mathbb R}\frac{-f'(x)}{f(x)}.
$$

This number can be defined without any density inversion ambiguity by the absolutely convergent integrals in (1) below.

## The classification

For $c>0$ consider $Y=\exp(-cW)$. There are three possible shapes for the density on $(0,\infty)$, with all monotonicities strict.

* If $a=1$, the density increases and then decreases for every $c$.
* If $a<1$, then $a\le R(a,b)<\infty$, with equality on the left exactly when $a\le1/2$.
  * For $c<a$, and also for $c=a<R(a,b)$, the density increases and then decreases.
  * For $a<c<R(a,b)$, it decreases from infinity, increases, then decreases to zero. Thus it has exactly two modes, one at the boundary zero and one in the interior, with just one valley between them.
  * For $c\ge R(a,b)$, the density decreases throughout.

Here the mode at zero uses the one-sided limit, as in the question. Stationary points without a change of monotonicity do not count as additional modes. Reversing the sign of the exponent interchanges $a$ and $b$. A zero exponent gives the point mass at one.

With $b=1$ this proves the bimodality conjecture on p. 3 of [Simon, arXiv:1002.3813v3](https://arxiv.org/pdf/1002.3813v3#page=3). Indeed, his threshold for monotonicity in Theorem (c) must coincide with $R(a,1)$ for $a>1/2$, and his exceptional domain is exactly $a<-r<R(a,1)$. The theorem there already determines which powers are unimodal. What needs proof here is the upper bound on the number of turns.

The nearby question about stable laws conditioned to be positive has the following answer for the strictly stable family. Use the normalization of [Simon, §7, Proposition 7, equation (7.1)](https://arxiv.org/pdf/1310.1888v2#page=24). Here $0<\alpha\le2$, $0<\rho\le1$, $1-1/\alpha\le\rho\le 1/\alpha$, and the positive branch is

$$
 X_+(\alpha,\rho)\ \overset d=\ (Z_{\alpha\rho}/Z'_\rho)^\rho .
$$

For its $r$th power use $(a,b,c)=(\alpha\rho,\rho,-\rho r)$ if $r<0$, and $(\rho,\alpha\rho,\rho r)$ if $r>0$. This gives the preceding classification, including both threshold cases. The deterministic pair $(1,1)$ is separate. A positive scale factor has no effect on the number of modes. The scope is precisely the family in that factorization, without arbitrary location shifts or the extra logarithmic skew term of a general index-one stable law.

## 1. Exponential approximations

Mellin transformation gives

$$
 M(s)=\frac{\Gamma(1-s/a)\Gamma(1+s/b)}
 {\Gamma(1-s)\Gamma(1+s)},\qquad
 f(x)=\frac1{2\pi}\int_{\mathbb R}e^{-itx} M(it)\,dt. \tag{1}
$$

Indeed, integrating the Laplace transform against $t^{u-1}/\Gamma(u)$ yields $\mathbb E Z_a^{-u}=\Gamma(1+u/a)/\Gamma(1+u)$ for $\Re u>0$. Taking boundary values is justified by domination by $1+Z_a^{-1}$ when $0\le\Re u\le1$. Thus $M(it)$ is the characteristic function of $W$. On bounded vertical strips, as $|t|\to\infty$, Stirling's estimate bounds $|M(\sigma+it)|$ by a polynomial in $1+|t|$ times
$\exp[-\pi |t|(1/a+1/b-2)/2]$. The coefficient of $-|t|$ is positive. Fourier inversion gives a real analytic density tending to zero at both ends, and $f'$ is given by inserting $-it$ in the integral.

For $a<1$ take $N\ge1$, $K=\lfloor N/a\rfloor+1$. Euler's product with these two truncation lengths gives, for $s=it$,

$$
 M_{a,N}(s)=
 e^{s(\log N-(\log K)/a)}
 \frac{\prod_{j=1}^N(1-s/j)}{\prod_{k=1}^K(1-s/(ak))}
 \longrightarrow \frac{\Gamma(1-s/a)}{\Gamma(1-s)}. \tag{2}
$$

Select $p_j=a\lfloor j/a\rfloor$ for $1\le j\le N$ and $p_{N+1}=aK$. These are distinct poles of the denominator before cancellation. Crucially,

$$
 j-1<p_j\le j<p_{j+1}\quad(1\le j\le N).
$$

The quotient using just the selected poles is a mixture of exponential transforms

$$
 \frac{\prod_{j=1}^N(1-s/j)}
 {\prod_{k=1}^{N+1}(1-s/p_k)}
 =\sum_{i=1}^{N+1}\frac{w_i}{1-s/p_i},\qquad
 w_i=\frac{\prod_{j=1}^N(1-p_i/j)}{\prod_{k\ne i}(1-p_i/p_k)}.
$$

The two products in the weight each have $i-1$ negative factors unless the numerator vanishes. Thus all weights are nonnegative. Multiplication by the common denominator and evaluation at its $N+1$ roots proves the identity, including cancellations. Setting $s=0$ gives total weight one. The extra pole above $N$ keeps the mixture free of atoms. The other poles in (2) give independent exponential summands, and the exponential prefactor translates their sum. For $a=1$ simply omit this entire side.

For $b$ perform the same construction reflected about zero. We have obtained probability densities $f_N$ for the product of transforms $M_{a,N}(it)M_{b,N}(-it)$, taking omitted factors as one. We specify their versions below. On any nontrivial side there are at least two fixed omitted indices for all sufficiently large $N$. Indeed the increasing sequence $\lfloor j/a\rfloor$ omits infinitely many integers since $\lfloor j/a\rfloor-j\to\infty$, and the final index $K$ goes to infinity. If their rates are $\lambda_1,\lambda_2$, the absolute transforms are eventually bounded by
$\prod_{i=1}^2(1+t^2/\lambda_i^2)^{-1/2}$, an integrable majorant. Fourier inversion and dominated convergence now give uniform convergence to $f$ for the continuous versions of $f_N$.

## 2. The sign restriction

For any $c\ge0$ and $h>0$ write $Dq(x)=e^{ch}q(x+h)-q(x)$. We claim that **$Df$ never has the three strict signs $-,+,-$ in that order**. Zeros may intervene.

Start with just the two selected mixtures, subtracting the independent second variable from the first. An exponential pair of rates $p,q$ gives density $pq/(p+q)$ times $e^{-px}$ on $x\ge0$ and $e^{qx}$ on $x<0$. Thus each side is a finite nonnegative mixture of exponentials of the corresponding sign. The same description works for just one mixture, taking the missing side to be zero. At a jump use the right-hand value. Call this density $u$.

* For $x<-h$, $Du(x)\ge0$ by monotonicity on the left and $c\ge0$.
* On $[-h,0)$ the first term is nonincreasing and the subtracted term nondecreasing.
* On $[0,\infty)$, a strictly positive value of $Du$ cannot be followed by a negative one. Indeed for $0\le y\le z$,
  $u(y+h)u(z)\le u(y)u(z+h)$ by log-convexity of a positive sum of exponentials (or both sides vanish). For example, pair the two terms of rates $p\le q$ in the product difference. The contribution to the right minus left is a nonnegative coefficient times
  $(e^{-ph}-e^{-qh})(e^{-qy-pz}-e^{-py-qz})$.

These facts rule out $-,+,-$ for $Du$. Every remaining operation preserves this restriction. Translation is immediate. For convolution with an exponential of rate $p>0$, $D$ commutes with convolution, and the new difference is

$$
 p e^{-px}\int_{-\infty}^x e^{pt}D u(t)\,dt.
$$

If the three signs occurred at $x<y<z$, the integrals over $(-\infty,x],(x,y],(y,z]$ would have those same strict signs. There would be three ordered points of those signs in the input. For a reflected exponential use the upper integral with weight $e^{-pt}$ and intervals $(x,y],(y,z],(z,\infty)$. These formulas give continuous versions after the first such convolution, so for all sufficiently large $N$ they give precisely the continuous Fourier versions above. This proves the restriction for $Df_N$. Strict signs at three fixed points of the limit would hold eventually for the approximants as well, proving the claim.

Put $g_c(x)=e^{cx}f(x)$. Since
$$
 \frac{g_c(x+h)-g_c(x)}h=\frac{e^{cx}}h Df(x),
$$
another limit gives the same restriction for **$g_c'$**, for every $c\ge0$. No bound on the number of tangential zeros is needed.

## 3. Tail behavior and the threshold

First, $f>0$. Otherwise, near a zero of the nonnegative analytic density there are positive values on each side, and $f(+\infty)=0$. The mean value theorem gives $-,+,-$ for $f'$, a contradiction. Also $f'$ has a positive value followed by a negative one because $f$ tends to zero at both ends. It follows that $f'\ge0$ sufficiently far to the left.

For $a=1$ the transform in (1) has no positive poles. Shifting the contour to $\Re s=d$ for any $d>0$ gives $f(x)=O(e^{-dx})$ as $x\to+\infty$. If $a<1$ choose $2a<d<3a$. Shifting to this line gives

$$
 f(x)= A_1 e^{-ax}+A_2 e^{-2ax}+O(e^{-dx}),\qquad
 A_n=\frac{(-1)^{n-1}\Gamma(1+na/b)\sin(\pi na)}{n!\,\pi} . \tag{3}
$$

Indeed the contributions are minus the residues of $M(s)e^{-sx}$ at $s=na$, using $\Gamma(1-z)\Gamma(1+z)=\pi z/\sin(\pi z)$. If a pole cancels its term vanishes. The same expansion can be differentiated with a remainder of the same order, by moving the contour for $-sM(s)$. The strip estimate after (1) kills the horizontal integrals in both computations.

Thus $A_1>0$ and $-f'/f\to a$ on the right. Together with the left derivative bound and positivity on compacts, this proves $a\le R(a,b)<\infty$. For $a>1/2$, $A_2>0$ and
$g_a'(x)=-a A_2 e^{-ax}+o(e^{-ax})<0$ eventually. Hence $R(a,b)>a$.

For $a\le1/2$ the very first pole $a$ is never selected because $\lfloor1/a\rfloor\ge2$. Use this exponential as the last convolution in every approximation. If $\nu_N$ is the law of the other summands including the shift, then
$$
 e^{ax} f_N(x)=a\int_{(-\infty,x]}e^{at}\,d\nu_N(t)
$$
is nondecreasing. The limit has the same property. Therefore $R(a,b)=a$.

## 4. Counting the turns

In every case $g_c$ is positive, analytic, nonconstant and tends to zero on the left. Whenever $g_c'$ has a negative value, it has a positive value somewhere earlier. A negative value followed by a positive one precludes any later negative value. Equivalently, between any two points of negative derivative the derivative is nonpositive.

If $a=1$ or $c<a$, the right limit of $g_c$ is zero. A negative derivative must occur, and a subsequent positive derivative would force a later negative one. This gives one rise followed by one fall. The same argument applies to $a<1$ and $c=a<R(a,b)$, since the derivative is eventually negative by (3). If $c\ge R(a,b)$ with $a<1$, then $g_c'\ge0$ everywhere by definition.

Finally let $a<c<R(a,b)$. Equation (3) implies $g_c(+\infty)=\infty$. There is a negative derivative by the strict inequality $c<R(a,b)$. The set where $g_c'<0$ is open, nonempty and bounded, since there are positive derivatives before and after any chosen negative derivative and the three signs are forbidden. Between its infimum and supremum the derivative is nonpositive, and outside it is nonnegative. These three monotonicities are strict because a nonconstant analytic function has no flat interval. This same argument for strictness applies in the preceding cases.

At $y=e^{-cx}$ the density of $Y$ is $g_c(x)/c$. Reversing the direction of traversal gives exactly the shapes stated above, including the infinite boundary mode and the unique interior one in the exceptional region.
