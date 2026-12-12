# Reproducing the common-increment bound

The notation is from [the proof](PROOF.md). The four scripts below use the Python standard library. They write their answers to standard output. No precomputed data or network access is used. Each test terminates with an error if an inequality cannot be certified. Run these commands from the directory containing [bound.py](bound.py).

```sh
python3 -IBO bound.py
python3 -IBO crosscheck.py
python3 -IBO witness.py
python3 -IBO direct.py
```

Run `python3 -IBO test_certificates.py` for eight further checks, including comparison with the saved outputs.

## First certificate

The [first program](bound.py) uses $R=43/100,\ C=31/115,\ K=40$. Its closed intervals have endpoints in units of $10^{-36}$. It takes the floor of every lower product or quotient and the ceiling of every upper one. With $x\le75$, it divides by 128, evaluates the Taylor polynomial of degree 32 for the exponential by Horner's rule, adds $2/33!$ to the upper bound for the tail since $x/128<1$, and squares the interval seven times.

At a finite positive endpoint the three functions needed are
$$
 u=x/(e^x-1),\qquad d=1+(u-1)/x,\qquad d'=[1-u(x+u)]/x^2 .
$$
The limits at zero are $1,1/2,1/12$ by the integral in §1. At infinity the limits are $0,1,0$. We use the following monotonicities.

* $u$ decreases and $d$ increases. Also $d'$ decreases. To see this, set $y=x/2$. Differentiating $d'=1/x^2-1/(4\sinh^2 y)$ reduces $d''<0$ to $\sinh^3 y>y^3\cosh y$. The logarithm of the ratio of the two sides tends to zero at zero. The numerator of its derivative over $y\sinh y\cosh y$ is $y(3+2\sinh^2y)-3\sinh y\cosh y$. This vanishes at zero and has positive derivative $4\sinh y(y\cosh y-\sinh y)$.
* $u$ is convex. For $x>0$, $u''=e^x[(x-2)e^x+x+2]/(e^x-1)^3>0$, as the bracket and its derivative vanish at zero and its second derivative is $xe^x$.
* $w=u(a)-u(a+b)$ and $e=d(a+b)-d(a)$ decrease in $a$ and increase in $b$. The quantity $E=b-w$ increases in both variables. The fraction $p$ decreases in each variable since the logarithmic derivatives of $v/U$ are $-e$ and $-h$.
* The formula for $p$ evaluated at finite corners away from the origin is
$$
 p=\frac{N(a+b)}{N(a+b)+a e^b+(e^b-1)u(a)}.
$$
At the origin $p=N/(1+N)$. At $a=\infty$, $p=N/(N+e^b)$. These formulas avoid division by a vanishing $U$.

The program starts with $[0,50]\times[0,25]$ and the strip $a\ge50,\ 0\le b\le25$. It encloses every variable using the appropriate corners. The infinite strip uses only monotone endpoint bounds. A finite box with both sides at most one may also be tested by the mean value theorem. In the order $a,b$, the partial derivatives are
$$
 \begin{split}
 U'&=(-Ug,0),&v'&=(-vh,-vh),\\
 g'&=(d'(a),0),&h'&=(d'(a+b),d'(a+b)),\\
 p'&=-p(1-p)(e,h),&E'&=(0,1)-(U'-v').
 \end{split}
$$
For $s=U\beta$, (5) reads $1+p h w+s(g+y)-(1-p)yE-10Z^2$. The function `slope` differentiates this expression by the product rule using $y=pe$ and $Z=C-y-(pE+s)/40$.

For a box $D$, choose a point $q$ with each coordinate equal to the appropriate endpoint if the corresponding partial derivative has a fixed sign on the whole box, or the midpoint otherwise. The interval
$$
 \Phi(q)+\partial_a\Phi(D)(D_a-q_a)+\partial_b\Phi(D)(D_b-q_b)
$$
contains $\Phi(D)$ by integrating along segments from $q$. A box is bisected if no applicable test certifies positivity. No box can be silently discarded. The program checks both pieces and throws on an unresolved depth limit. [The recorded output](boxes.json) gives 84 direct tests and 838 derivative tests at accepted leaves, with maximum depth 35. Its least accepted lower bound is greater than $6.58\,10^{-9}$. This bound is conservative and is not a numerical minimization.

## Second certificate

[The second program](crosscheck.py) uses $R=43/100,\ C=2847/10000,\ K=36$, so $\theta$ remains positive for $L<28$. Equation (4) applies without modification. This time the program directly forms the constant and linear coefficients of the quadratic in $L$. With $\tau=g+C,\ X=U(1+2R),\ Y=UR^2$, they are
$$
 A_0=(1-p)(1-\tau Y)+p[1+h w+(\tau-h)E+\tau X],\qquad
 A_1=(1-p)(Y/K-C)+p[h-\tau-(E+X)/K].
$$
The leading coefficient is $1/K$, so the desired inequality is $A_0-9A_1^2>0$.

Two tails are elementary.

* For $b\ge25$ or $p=0$, the estimates of §4 now give $\Phi\ge1-R^2-1/180-9(C+R^2/36)^2>0$.
* For $a\ge32,\ 0\le b\le25$, $0<U<1/1000$, $0\le e\le 1/a\le1/32$ and $|\beta|<2$. Also $pE\le18$. For $b\le18$ this follows from $E\le b$, and above 18 it follows from $N b^2/(e^b-1)\le N\cdot18^2/(e^{18}-1)<18$. A degree-57 lower sum gives $e^{18}>60\,000\,000$, which also yields the claimed upper bound on $U$. Hence $-0.29< C-1/32-(18+0.002)/36 \le Z\le C+0.002/36<0.29$. Since $\beta\ge-R^2$, equation (5) gives $\Phi>1-1/1000-25/128-9(0.29)^2>0$.

On the remaining compact rectangle the second calculation uses the integrals
$$
 J_i(x)=\int_0^1 s^i e^{xs}\,ds
       =\sum_{j\ge0}\frac{x^j}{j!(j+i+1)},\quad i=0,1,2 .
$$
From these, $u=1/J_0,\ d=J_1/J_0,\ d'=J_2/J_0-d^2$. Both $J_1/J_0$ and $J_2/J_0$ increase because their derivatives are covariances of increasing functions of $s$ under the tilted distribution. This follows as well by taking half the expected product of the differences on two independent draws. No monotonicity of $d'$ is needed for this implementation. The weights use $p=NJ_0(a)/(NJ_0(a)+J_0(a+b))$.

The series is summed from degree 0 to 279 in units of $2^{-124}$. For $x\le57$ the tail is bounded by $2\cdot57^{280}/280!<2^{-124}$, checked by integer multiplication. The implementation uses midpoint and radius arithmetic. In a product the radius includes the two linear contributions, the product of both radii and the rounding error of the center. The two partial derivatives are propagated by the product rule through the quadratic coefficients. Endpoint or midpoint evaluation plus the slope bounds gives the second test. [Its output](crosscheck.json) records 351 direct tests and 880 derivative tests, maximum depth 33. Its least accepted lower bound exceeds $1.73\,10^{-9}$.

## Sign of the first counterexample

At time $t=10^{-8}$ let $a,b$ denote the two original rates and $m$ the multiplicity of $b$. In [witness.py](witness.py), $P=a/(e^{at}-1)$ and $Q=b/(e^{bt}-1)$. It encloses
$$
 J=P+mQ-\frac{P(a+P)+mQ(b+Q)}{P+mQ}.
$$
The positive series for $e^x-1$, through degree 100, has tail bounded by $2x^{101}/101!$ because $0<x<18$. All operations use rational numerators and denominators. [The resulting sign](failure.json) also includes a check with $m-1$.

[The direct check](direct.py) starts from $p=e^{-at},q=e^{-bt}$ and $F=(1-p)(1-q)^m$. Taylor polynomials of odd degree 159 and even degree 160 give a lower and an upper bound by the sign of the Taylor remainder. The two endpoints are rounded outwards in units of $10^{-70}$. Set
$$
 D=a p(1-q)+m b q(1-p),\qquad
 D'=(m+1)abpq-a^2p(1-q)-mb^2q(1-p).
$$
After cancellation of the common positive factor $(1-q)^{m-2}$, the two derivatives $F',F''$ become $(1-q)D$ and $(m-1)bqD+(1-q)D'$. [Integer cross multiplication](direct.json) then proves (6), using positive first derivatives and negative second derivatives in this example. The two checks give the same floor to twelve decimal places.
