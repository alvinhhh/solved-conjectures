# The critical direction of a two-component exponential maximum

[Question and sources](README.md) · [Formal classification](../../lean/DirectionStationary.lean) · [Numerical supplement](DECIMALS.md) · [Fixed-size allocation criterion](allocation/PROOF.md)

Take independent exponentials of positive rates $\lambda_1<\lambda_2$, and let $f_\lambda$ be the density of their maximum. For which real $c$ is $f_\lambda/f_\mu$ nondecreasing at positive times for **every** admissible change
$$
 \mu=\lambda+h(1,c), \qquad h>0,\qquad \mu_1\le\mu_2?
$$
Both new rates are positive because $\mu_2\ge\mu_1>\lambda_1$.

**Theorem.** The answer is the closed interval $[-1,c_*]$. Every one of these comparisons is strictly increasing. To specify $c_*$ by equations on a compact rectangle, set
$$
 F(z)=\frac{e^z-1}{z},\quad
 A(x,y)=(y-x)F'(x)F(y)+(F(x)+F(y))F(y)+2F'(x),
$$
$$
 W_c(x,s)=A(x,x+s)+c A(x+s,x),\qquad
 K=[1/100,10^6]\times[1,16].
$$
Then $c_*$ is the **least positive** $c$ for which
$$
 W_c(x,s)=\partial_x W_c(x,s)=\partial_s W_c(x,s)=0,\qquad (x,s)\in K.
$$
In particular there is a solution at that slope. Equivalently,
$$
 c_*=\left(\max_{(x,s)\in K}\frac{-A(x+s,x)}{A(x,x+s)}\right)^{-1}.
$$
We prove $1<c_*<10.663648278537377690$ and give an explicit finite comparison violating monotonicity at this last rational slope. The proof here uses no interval subdivision. The [separate numerical argument](DECIMALS.md) gives the matching lower bound within $10^{-18}$ and uniqueness in a smaller rectangle.

## Density and direction

Following [Wang and Cheng, p. 2](https://www.columbia.edu/~bc2159/LRO2.pdf#page=2), differentiate the CDF
$(1-e^{-\lambda_1 t})(1-e^{-\lambda_2 t})$. Its derivative is positive for $t>0$, and
$$
 -t\,f'_\lambda(t)/f_\lambda(t)=\Phi(t\lambda_1,t\lambda_2),\qquad
 \Phi(x,y)=\frac{yF(x)+xF(y)-2}{F(x)+F(y)}.
$$
Hence the sign of the derivative of the density ratio is the sign of
$\Phi(t\mu_1,t\mu_2)-\Phi(t\lambda_1,t\lambda_2)$. At $y=x+s$ we have
$$
 (\partial_1+c\partial_2)\Phi(x,y)
 =\frac{W_c(x,s)}{(F(x)+F(y))^2}.
$$
The partial derivatives on the left are taken in the original rates.

The required universal comparison holds exactly when $W_c(x,s)\ge0$ for all $x,s>0$. Indeed, integrate the directional derivative on the segment from $t\lambda$ to $t\mu$. Its rates are strictly ordered except possibly at the far endpoint. Conversely, if the universal comparison holds, its derivative at time 1 is nonnegative. Use $\lambda=(x,x+s)$ and take the right difference quotient for $\Phi$ as $h$ decreases to zero. Every sufficiently small positive $h$ is admissible.

For $z>0$ the representation $F(z)=\int_0^1e^{zt}\,dt$ shows that $F>1$, $F'>0$, and $F-F'$ is strictly increasing. In particular $A(x,y)>0$ when $0<x\le y$. At $c=-1$ we get
$$
\begin{aligned}
 W_{-1}(x,s)={}&s(F'(x)F(y)+F'(y)F(x))\\
 &+(F(x)+F(y)-2)(F(y)-F(x))\\
 &+2\big((F-F')(y)-(F-F')(x)\big)>0.
\end{aligned}
$$
For $c<-1$ the value at $s=0$ is $(1+c)A(x,x)<0$, so the sign persists for small $s>0$.

## A finite obstruction

Let $\beta=10.663648278537377690$. Use
$$
 \lambda=(6.3297662772,9.09516672787),\qquad h=10^{-11},\qquad
 \mu=\lambda+h(1,\beta).
$$
All decimals in the proof denote exact rationals. The four exponentials in this comparison give
$$
 -1478\cdot10^{-34}<\Phi(\mu_1,\mu_2)-\Phi(\lambda_1,\lambda_2)<-1477\cdot10^{-34}.
$$
For reproducibility, [DirectionFinite](../../lean/DirectionFinite.lean) reduces each exponent $z$ to $w=z/2^{210}$. Start with $1+w\le e^w\le 1/(1-w)$ and square 210 times with outward rounding. Rational bounds in the formula for $\Phi$ prove the displayed inequalities by kernel reduction. Thus the density ratio has negative derivative at time 1. This supplies an upper bound without assuming a numerical optimizer.

## Localizing the obstruction

Write $u=1/F(x)$, $v=1/F(y)$, $R=F(y)/F(x)$, $d=F'(x)/F(x)$ and $g=F'(y)/F(y)$. The normalized numerator is
$$
 V_c=\frac{W_c}{F(x)F(y)}=1+R+d(s+2v)+c(1+1/R-g(s-2u)).
$$
The logarithmic derivative $F'/F$ increases from $1/2$ and is bounded above by 1. Indeed it is the mean of $t$ under the weight $e^{zt}$ on $[0,1]$, with derivative the variance. Thus $e^{s/2}\le R\le e^s$ by integration. For $c\ge0$,
$$
 V_c\ge 1+R+s/2+c(1-s).
$$
At $c=1$ this is strictly positive by $e^{s/2}\ge 1+s/2$.

Set $C=107/10>\beta$. We prove $V_C>0$ off $K$ with the following estimates.

* **Small or large gap.** For $s\le1$ the preceding inequality suffices. For $s\ge16$ use $e^{s/2}\ge e^8(1+s/2-8)\ge16s$.
* **Small starting rate.** Suppose $x\le1/100$ and $s\le16$. Since $e^{-x}\ge1-x$, we have $F(x)\le100/99$. Also $F(y)\ge10.8y-32$. For $y\le2$ this is immediate. Otherwise square the positive tangent bound $e^{y/2-2}\ge y/2-1$ and use $e^4>54$. The difference $54(y/2-1)^2-1-y(10.8y-32)$ is a strictly positive quadratic. If $s\le 2u$, every term grouped in $V_C$ is positive. Otherwise
  $$
  V_C\ge 1+0.99(10.8s-32)+C(1+1.98-s)>0.
  $$
* **Large starting rate.** Suppose $x\ge10^6$ and $s\le16$. Directly from $F$,
  $d\ge1-10^{-6}$ and $R\ge (x/y)e^s\ge(1-1/50000)e^s$.
  Write $a=\log C<2.4$, where $e^{2.4}\ge(2.718)^2(1.1)^4>C$. Apply the tangent bounds $e^s\ge C(1+s-a)$ and $Ce^{-s}\ge1+a-s$ to obtain
  $$
    V_C\ge 2+2C-(C-1)a-\frac{s}{10^6}-\frac{C}{50000}(1+s-a)>0.
  $$

By affinity in $c$ and positivity at $c=0$, every $0\le c\le C$ is therefore safe outside $K$.

## The first stationary slope

The continuous function $G(x,s)=-A(x+s,x)/A(x,x+s)$ has a maximum $M$ on $K$. On this rectangle $W_c=A(x,x+s)(1-cG)$. Since the comparison fails at $\beta$, some interior point has $W_\beta<0$. In particular $M>1/\beta$. Also $M<1$ by strict positivity at slope 1 and attainment.

Set $c_*=1/M$. At $c_*$ the numerator is nonnegative everywhere and vanishes at a maximizer of $G$. Every larger slope gives strict negativity there. Interpolating with $W_{-1}>0$ proves the complete closed interval. As the maximizing point has $x,s>0$ and $W_{c_*}$ has a global minimum there on the open positive quadrant, both partial derivatives vanish. For any positive $c<c_*$ strict positivity of $W_c$ rules out a stationary zero. This proves the characterization by three equations without any uniqueness assumption on the maximizing point.

## Strictness at the endpoint

For $-1\le c<c_*$ the positive numerator already gives strict increase along every admissible segment. At $c=c_*$, suppose the nondecreasing function $z\mapsto\Phi(x+z,y+c_* z)$ takes equal values at the ends of such a segment. It is then constant on a nonempty open interval. Both rates stay positive for all $z>0$, even if one ignores the ordering restriction. Real analyticity would make this function constant throughout $(0,\infty)$. That is impossible since $\Phi$ is a weighted average of the two rates minus $2/(F(x+z)+F(y+c_*z))\le1$, and both rates tend to infinity.

Consequently the ratio derivative is strictly positive at every positive time, including at the limiting slope. The failing positive slopes form $(c_*,\infty)$ and have no smallest element.


The same classification holds when the original rates may tie, as in the
[2019 formulation](https://doi.org/10.22436/jmcs.019.04.05). For such a tie,
the two scaled rates change from $(x,x)$ to $(u,v)$ with $x<u\le v$.
Since $F$ increases,
$$
 \Phi(u,v)\ge u-\frac{2}{F(u)+F(v)}
 \ge u-\frac1{F(x)} > \Phi(x,x).
$$
All counterexamples with strictly ordered starting rates remain available.
[DirectionEqual](../../lean/DirectionEqual.lean) proves this extension.

## Formal scope

[DirectionStationary](../../lean/DirectionStationary.lean) proves the exact stationary characterization and the classification for both orders. [DirectionCompact](../../lean/DirectionCompact.lean) proves attainment on $K$. [DirectionAnswer](../../lean/DirectionAnswer.lean) proves endpoint strictness and identifies the infimum of failing positive slopes. The Lean quantity `L c x y` equals $W_c(x,y-x)$, while `scaled c x y` equals $V_c$. Only positive inputs of $F$ occur here.

[Rebuild instructions](../../lean/README.md) · [Declaration list](../../lean/proofs.json)
