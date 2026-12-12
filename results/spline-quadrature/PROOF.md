# The alternating interpolant can underestimate the weight norm

[Question and sources](README.md) · [Lean, identity map](../../lean/SplineAffine.lean) · [Lean, nonlinear map](../../lean/SplineMapped.lean) · [Exact arithmetic](verify.py)

Voet and Sande's [Conjecture 4.20](https://arxiv.org/html/2510.13510v2#S4.Thmdefinition20) has two inequalities. Exactness on constants always gives the first one, $I(1)=\sum_i w_i\le \sum_i|w_i|$. The second fails even for cubic polynomials on $[0,1]$ with Lebesgue measure.

## 1. A single ordinary cubic element

Use the open knot vector $(0,0,0,0,1,1,1,1)$. Its space is $\mathcal P_3$, the polynomials of degree at most three, with the cubic Bernstein basis. Choose
$$
(x_0,x_1,x_2,x_3)=(0,1/6,5/6,1).
$$
These distinct nodes include both endpoints and determine every cubic uniquely. Indeed, interpolation is given by the four cardinal polynomials $\ell_i(x)=\prod_{j\ne i}(x-x_j)/(x_i-x_j)$, and the difference of two interpolants has four roots. The $i$th Bernstein function $\binom3i x^i(1-x)^{3-i}$ is positive at $x_i$, as required by the Schoenberg–Whitney condition.

Put $y=2x-1$. The four $y$ coordinates are $-1,-2/3,2/3,1$. The weights
$$
w=(-1/10,\;3/5,\;3/5,\;-1/10)
$$
have sum one, vanish on odd powers of $y$ by symmetry, and give $-1/5+(6/5)(4/9)=1/3$ on $y^2$. These are the moments of the uniform probability measure on $[-1,1]$. The rule is exact on the whole space. Any exact rule on these nodes must give each $\ell_i$ its integral, so these are the unique weights.

The alternating interpolant is
$$
c(x)=\frac{7y-9y^3}{2}.
$$
Substitution gives $(1,-1,1,-1)$. Reversing all signs leaves its norm unchanged. The identity
$$
\frac{343}{243}-c(x)^2
=\frac{(27y^2-7)^2\bigl(1+27(1-y^2)\bigr)}{972}
$$
has a nonnegative right side on the interval, vanishing at $y^2=7/27$. Hence
$$
\boxed{\ \|c\|_\infty I(1)=\frac{7\sqrt{21}}{27}<\frac75=\|w\|_1\ } .
$$
For the strict comparison it suffices to square and use $25\cdot21<27^2$. This settles the conjecture.

## 2. Negative weights at mapped Demko nodes

The paper also discusses the special case where the alternating interpolant has norm one. In that case the proposed upper bound would force every weight to be nonnegative. We keep the physical interval and density fixed, and vary only the map from the reference element to that interval.

For $0<\varepsilon<1/10$ take
$$
F(t)=\frac{t^3+3\varepsilon t}{1+3\varepsilon},\qquad
F'(t)=\frac{3(t^2+\varepsilon)}{1+3\varepsilon}.
$$
This cubic fixes the endpoints and has positive derivative throughout $[0,1]$. Its Bernstein coefficients are $0,\varepsilon/(1+3\varepsilon),2\varepsilon/(1+3\varepsilon),1$. Thus the geometry belongs to the same reference space. In the physical coordinate $x=F(t)$ the trial functions are the functions $p\circ F^{-1}$ with $p\in\mathcal P_3$, as in [§2 and §4.1 of the paper](https://arxiv.org/html/2510.13510v2#S4.SS1).

The reference nodes $\tau=(0,1/4,3/4,1)$ are the extrema of the degree-three Chebyshev polynomial shifted to $[0,1]$. Indeed, for $y=2t-1$ the polynomial $s(t)=3y-4y^3$ alternates $1,-1,1,-1$ there. Since
$$
1-s(t)=2t(4t-3)^2,\qquad 1+s(t)=2(1-t)(4t-1)^2,
$$
its uniform norm is one. These are the Demko points of a single cubic span. The physical nodes are $F(\tau_i)$. They inherit unisolvence and the Bernstein positivity check by pullback. Their alternating interpolant $s\circ F^{-1}$ also has norm one, by surjectivity.

Let $\ell_i$ now denote the reference cardinal polynomials at $\tau$. With physical density one, the actual weights are
$$
w_i=\int_0^1\ell_i(F^{-1}(x))\,dx
=\int_0^1\ell_i(t)F'(t)\,dt.
$$
Using $F'$ at the nodes to rescale a preexisting reference rule would give a different formula. The change of variables puts $F'$ **inside** the integral. For example,
$$
\ell_0(t)=1-\frac{19}3t+\frac{32}3t^2-\frac{16}3t^3,\quad
\int_0^1\ell_0(t)\,dt=\frac1{18},\quad
\int_0^1 t^2\ell_0(t)\,dt=-\frac1{180}.
$$
Thus $w_0=(10\varepsilon-1)/(60(1+3\varepsilon))<0$. Exactness on constants and this one negative weight already give $\|w\|_1>1$.

For $\varepsilon=1/20$ the map is $(20t^3+3t)/23$, and the complete rule is
$$
x=(0,17/368,171/368,1),\qquad
w=\frac1{138}(-1,24,88,27).
$$
One can check the four reference moments directly. For $k=0,1,2,3$ the sum $\sum_i w_i\tau_i^k$ equals $(60/(k+3)+3/(k+1))/23$, the integral of $t^kF'(t)$. This proves exactness, and again the cardinal functions prove uniqueness. Here
$$
\boxed{\ \|w\|_1=\frac{70}{69}>1=\|s\circ F^{-1}\|_\infty I(1)\ } .
$$
The example leaves open the separate question of positivity for Demko points with identity geometry and constant density on general spline meshes.

## 3. An ordinary spline with an interior knot

A second identity-map example has degree two and knots $(0,0,0,1/2,1,1,1)$. In $y=2x-1$ the space has basis $1,y,y^2,y|y|$. Indeed the constant and linear coefficients agree across the knot by $C^1$ matching, and the two quadratic coefficients are free.

Use $x=(0,1/8,7/8,1)$, corresponding to $y=\pm1,\pm3/4$. The even part of an interpolant is linear in $y^2$, and its odd part divided by $y$ is linear in $|y|$. Both are determined by their two values at the positive radii, so interpolation is unisolvent. The nodes lie in the positivity intervals of the corresponding open B-splines, including the two clamped endpoints.

The rule $w=(-11/42,16/21,16/21,-11/42)$ has sum one, zero moments on $y$ and $y|y|$, and $y^2$ moment $-11/21+(32/21)(9/16)=1/3$. The alternating spline $c=(25y-28y|y|)/3$ is odd. On $0\le y\le1$ it equals $625/336-(28/3)(y-25/56)^2$, with endpoint values $0,-1$. Therefore
$$
\|w\|_1-\|c\|_\infty I(1)=43/21-625/336=3/16>0 .
$$

The two fixed cubic rules in §§1–2 have full Lean proofs. The family in §2 and the quadratic in §3 are supplementary algebraic arguments. The [rational checker](verify.py) checks all three examples and both coefficient rows for the family.
