# Locating the critical direction to 18 decimal places

**🟢 Partial Lean verification with a computer-assisted proof · Unrefereed**

The [exact characterization](PROOF.md) uses a compact rectangle and the least stationary slope.
Here we localize the attaining point much more closely and prove uniqueness.
The lower decimal bound and uniqueness use integer interval arithmetic outside Lean.
This supplement writes $L_c$ for the normalized numerator $V_c$ of the main proof.

[Source and scope](README.md) · [Interval certificate](critical.py) · [Refined bound](enclose_direction.py)

Let $T(\lambda)$ be the maximum of two independent exponential lifetimes with positive rates $\lambda_1<\lambda_2$. Take positive $\mu_1\le\mu_2$ with $\mu-\lambda=h(1,c)$ for some $h>0$. We ask when the ratio of the two densities $f_\lambda(t)/f_\mu(t)$ is nondecreasing on $t>0$ for **every** such pair.

**Theorem.** The exact set of slopes is $[-1,c_*]$. Section 2 defines the upper endpoint uniquely by three equations. In particular
$$
 10.663648278537377689<c_*<10.663648278537377690.
$$
The endpoint works. In fact the ratio is strictly increasing throughout the asserted range.

## 1. Reduction to two variables

Put $F(z)=(e^z-1)/z$, with $F(0)=1$. As in [Wang and Cheng, p. 2](https://www.columbia.edu/~bc2159/LRO2.pdf#page=2), differentiating the product of the two exponential CDFs gives
$$
 f_\lambda(t)=\lambda_1 e^{-\lambda_1 t}+\lambda_2 e^{-\lambda_2 t}
 -(\lambda_1+\lambda_2)e^{-(\lambda_1+\lambda_2)t},\qquad
 t\,f'_\lambda(t)/f_\lambda(t)=-\Phi(t\lambda_1,t\lambda_2),
$$
where $\Phi(x,y)=(yF(x)+xF(y)-2)/(F(x)+F(y))$. Both densities are positive at positive times.

The comparison is equivalent to $\partial_1\Phi+c\,\partial_2\Phi\ge0$ at every $0<x<y$. Indeed, integrate that directional derivative along the segment from $t\lambda$ to $t\mu$, strictly ordered except possibly at its final point. This gives a nonnegative derivative of the log density ratio. Conversely, at a negative directional derivative take $\lambda=(x,y)$ and a sufficiently short positive step in the given direction. Positivity and strict ordering persist. The log ratio then has negative derivative at $t=1$.

Write $y=x+s$, $u=1/F(x)$, $v=1/F(x+s)$, $d=F'(x)/F(x)$, $g=F'(x+s)/F(x+s)$ and $R=u/v$. Differentiate in the original pair of coordinates before substituting $y=x+s$. Multiplying the derivative by $(F(x)+F(y))^2/(F(x)F(y))$ gives
$$
 L_c(x,s)=N-cD,\qquad
 N=1+R+d(s+2v),\qquad D=g(s-2u)-1-1/R.
$$

Since $F(z)=\int_0^1 e^{zt}\,dt$, its logarithmic derivative is the mean of $t$ under the density proportional to $e^{zt}$ on $[0,1]$. Its derivative is the variance, positive and at most $1/4$ since $(t-1/2)^2\le1/4$. Thus $1/2\le d\le g<1$ and $0\le g-d\le s/4$. Also $u,v\le1$, $u-v\le sg$ by integrating $-(1/F)'$, and $\log R\ge sd$. In particular
$$
 L_{-1}=R-1/R+s(d+g)-2[(g-d)u+d(u-v)]
 \ \ge\ s(3d+g-1/2-2dg)\ \ge\ s.
$$
Here $R-1/R\ge2\log R$, and the last factor is minimized at $d=1/2$ for fixed $g$. If $c<-1$, setting $s=0$ gives $L_c=(1+c)N<0$, so the sign persists for small positive $s$.

## 2. A unique stationary zero

Define $B=[6,6.75]\times[2.65,2.9]$ and $J=[10.660,10.664]$. The equations specifying the endpoint are
$$
 L_c(x,s)=0,\qquad \partial_x L_c(x,s)=0,\qquad \partial_s L_c(x,s)=0,
 \qquad (x,s,c)\in B\times J.
$$
In these derivatives $x,s$ are independent variables. Section 3 verifies the following facts.

1. $L_{10.664}>0$ outside the interior of $B$ for all $x,s\ge0$.
2. On $B$, $D>0$ and the Hessian of $L_c$ in $x,s$ is positive definite for every $c\in J$.
3. Writing $\alpha,\beta$ for the strict lower and upper bounds in the theorem, $L_\alpha>0$ throughout $B$ and $L_\beta<0$ at one interior point.

Let $m=\min_B N/D$, which exists by compactness. Fact 3 gives $\alpha<m<\beta$. The minimum is interior by fact 1. Outside the interior of $B$, $L_m>0$ by fact 1 when $D>0$, and by $N>0$ when $D\le0$. On $B$, $L_m\ge0$ with equality at the minimum. Therefore the minimum gives a stationary zero. Conversely any stationary zero in the stated domain is the unique minimum of $L_c$ on $B$ by strict convexity. Dividing by $D$ then forces $c=m$, proving uniqueness of the triple.

Set $c_*=m$. Linearity in $c$ gives the required sign between $-1$ and $c_*$. Even at $c_*$ the directional derivative vanishes at only one ordered pair, so its integral is strictly positive over any nontrivial admissible segment. Every larger slope fails at the minimizing pair because $D>0$ there.

## 3. Exact interval proof of the three facts

Run the following command from this directory with Python 3.10 or later.

```sh
python3 -B enclose_direction.py
```

The [main certificate](critical.py) uses integers in units of $10^{-30}$. All division rounds outwards using floor and negated floor. Products of intervals use all four endpoint products. To enclose $e^z$ for $0\le z\le135$, evaluate the degree 29 exponential polynomial at $z/256$ by Horner's rule, enlarge the upper endpoint by $2/30!$ rounded up, and square eight times with outward rounding. The series tail fits since the first omitted term is at most $1/30!$ and subsequent ratios are below $1/31$. Compute $F$, its reciprocal $u$ and $d=1+(u-1)/z$ at positive arguments, using $1,1,1/2$ at zero. To avoid subtraction near zero the routine handles $0<z\le10^{-9}$ using $1\le F\le e^z$, $1-z\le u\le1$ and $1/2\le d\le1/2+z/4$. These inequalities follow from the integral and variance bounds above.

**Exterior.** For $s\le1$, $D<0$. For $s\ge7$, $R\ge F(s)>10.664s$ since $(e^s-1)/s^2$ increases there and $e^7>(5/2)^7>1+10.664\cdot49$. This suffices as $N>R$ and $D<s$. The monotonicity of $R$ in both arguments follows from the partials $g-d,g$ of $\log R$.

For $1\le s\le7$, partition at the edges of $B$ and additional cut points in $x$ ending in $[128,\infty)$. Omit only the central box, retaining its edges on the surrounding boxes. On any rectangle $[a,A]\times[b,B']$ use lower bounds for $R,d$ at the lower corner and for $u,v$ at the upper corner. Thus $1+R_{\rm lo}+d_{\rm lo}(b+2v_{\rm lo})$ bounds $N$ below. Bound $D$ above by $g_{\rm hi}\max(0,B'-2u_{\rm lo})-1-(1/R)_{\rm lo}$, using the upper corner for $g$ and $1/R$. For $A=\infty$ use $u,v\ge0$, $g\le1$ and $1/R\ge e^{-B'}$ by integration of $g\le1$. Accept only a strictly positive lower bound on $N-10.664D$. Otherwise bisect one interval into closed subintervals and require both to pass, splitting only $s$ on the unbounded strip. The proof finishes with 38,776 accepted rectangles at maximum depth 19.

**Interior.** For $z>0$ put $r=1/(e^z-1)$ and $d(z)=F'(z)/F(z)$. The derivative rules used in the certificate are
$$
 d'(z)=1/z^2-r(1+r),\qquad d''(z)=-2/z^3+r(1+r)(1+2r).
$$
Also $(1/F)'=-d/F$ and $(1/F)''=(d^2-d')/F$. For clarity, put $w=\log R$. Then $\nabla w=(g-d,g)$ and its Hessian has entries $g'-d',g',g'$ in order $xx,xs,ss$, with primes evaluated at the corresponding arguments. The Hessian contribution of $R+c/R$ is
$$
 (R+c/R)\nabla w\nabla w^{\mathsf T}+(R-c/R)\nabla^2 w.
$$
Add the product-rule derivatives of $s(d-cg)+2dv+2cgu$ to obtain the remaining nonconstant terms of $L_c$. The function `bounds` encloses these expressions directly. On each subrectangle of $B$ it uses the entire interval $J$ for $c$. Require strictly positive lower bounds on $D$, the $xx$ entry and the Hessian determinant. Split an unresolved rectangle into four closed children. All checks finish with 22 accepted rectangles at maximum depth 3. Both subdivisions reject unresolved boxes at their depth limits.

**Endpoint enclosure.** The [refinement](enclose_direction.py) uses the exact test point
$$
 p=(6.329766277200386302418286227294,\ 2.765400450674146138703641622835).
$$
At $c=\alpha$ evaluate the affine tangent $L_\alpha(p)+\nabla L_\alpha(p)\cdot(z-p)$ over the entire rectangle $z\in B$. Its lower bound is $1030567319400\cdot10^{-30}>0$. Convexity makes this a lower bound on $L_\alpha$ everywhere on $B$. The upper bound for $L_\beta(p)$ is $-207587894132\cdot10^{-30}$. No assumption that $p$ is a stationary point is needed.

An [independent integer calculation](independent.py) uses units of $10^{-38}$, a degree 36 exponential series and seven squarings. It checks the same exterior using 4,818 rectangles, with the unbounded strip starting at $x=96$. On small finite rectangles it may also use the value at the midpoint and a gradient enclosure along the segment to an arbitrary point for a sharper lower bound. It checks the interior with 12 rectangles and verifies both endpoint signs. Run `python3 -B independent.py` with assertions enabled.
