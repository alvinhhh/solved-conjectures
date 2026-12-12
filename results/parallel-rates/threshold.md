# The exact dimension threshold for the likelihood-ratio implication

In [Wang and Cheng, pp. 2–3, equation (2)](https://www.columbia.edu/~bc2159/LR5.pdf#page=2), the implication for **all** pairs of positive nondecreasing rate vectors in dimension $n$ holds precisely for $1\le n\le20$. The authors proved the range through five and reported simulations through ten. This proof of the positive range uses a two-variable inequality with a rational interval certificate. [The explicit counterexample](twenty-one.md) handles all larger dimensions. The [common-increment restriction](uniform/PROOF.md) holds through dimension $1\,166\,904$ and fails from the next dimension on.

## 1. A gradient at fixed time

A basic $l$-vector starts with 1, has entries in $\{0,1,-1\}$, has all positive entries before all negative entries, and has at least as many positive as negative entries. The hypothesis is that $\mu-\lambda$ is a nonnegative combination of such vectors. We need $f_\lambda(t)/f_\mu(t)$ nondecreasing for positive $t$, where $f$ is the density of the maximum of independent exponentials.

Define, for $x>0$,
$$
 u(x)=\frac{x}{e^x-1},\quad h(x)=x+u(x),\quad
 d(x)=-\frac{u'(x)}{u(x)}=1+\frac{u(x)-1}{x}.
$$
We use the continuous values $u(0)=1$ and $d(0)=1/2$. The function $d$ increases to 1, because
$$
 d'(x)=\frac1{x^2}-\frac1{4\sinh^2(x/2)}>0.
$$
The function $u$ decreases strictly and is convex. Indeed
$$
 u''(x)=\frac{e^x[(x-2)e^x+x+2]}{(e^x-1)^3}>0
$$
since the bracket and its derivative vanish at zero and its second derivative is $xe^x$. Thus $-1/2<u'(x)<0$, so $h$ and $x+2u(x)$ are increasing.

At a fixed $t>0$ put $x_i=t\lambda_i$, $u_i=u(x_i)$ and
$$
 S=\sum_i u_i,\qquad W=\sum_i u_i h(x_i),\qquad H=S-W/S,\qquad T=S+W/S.
$$
Differentiating the product CDF as in [the counterexample](twenty-one.md) gives $t f_\lambda'(t)/f_\lambda(t)=H(x)$. The rate-gradient calculation is
$$
 G_i=S\,\partial_{x_i}H
     =u_i\{d(x_i)[x_i+2u_i-T]-1\}. \tag{1}
$$
Indeed $\partial_i W=u_i+u_i'(x_i+2u_i)$.

For fixed $T$ the right side equals $(-u'(x))(x+2u(x)-T-1/d(x))$. The first factor is positive and decreasing, the second strictly increasing. Hence the negative values occur first in the sorted vector and are nondecreasing there.

If a basic vector has any minus sign at an index with $G_i<0$, pair each such minus sign with a distinct preceding plus sign. Each pair contributes a nonpositive amount to its dot product with $G$. All unused plus signs are also in the negative part, and the remaining minus signs contribute nonpositively. If there is no such minus sign, an upper bound is
$$
 G_1+\sum_{i:G_i>0} G_i
$$
since $G_1$ is negative and the first sign is required. We now prove this bound is nonpositive for $2\le n\le20$.

## 2. A bound on the whole positive part

Write $a=x_1$, $U=u(a)$, and $P=T-h(a)-U$. Then
$$
 P=S-U+\sum_i u_i(h(x_i)-h(a))/S>0,\qquad G_1=-U(1+d(a)P).
$$
For $x=a+b$, $b\ge0$, let
$$
 v=u(a+b),\qquad D=U/v-1,\qquad E=b+v-U=h(a+b)-h(a).
$$
Both $D,E$ are nonnegative. The scalar lemma in Section 3 is
$$
 20P\{d(a+b)(b+2v-2U-P)-1\}
 \le (1+d(a)P)(PD+E). \tag{2}
$$
Apply it to $b=x_i-a$ and multiply by $u_i$. The left side becomes $20P G_i$. The weights on the right sum exactly to
$$
 \sum_i u_i(PD_i+E_i)
 =P(nU-S)+S(P+U-S)=nUP-S(S-U)\le nUP.
$$
All summands on the right are nonnegative, so (2) bounds the sum over just the positive $G_i$ by $nU(1+d(a)P)/20$. This proves the required sign.

Every point of the segment between the positive sorted vectors $t\lambda$ and $t\mu$ is positive and sorted. At each point the directional derivative of $H$ along that segment is nonpositive by (1) and linearity in the basic vectors. Thus $H(t\lambda)\ge H(t\mu)$, the log density ratio has nonnegative derivative, and the likelihood-ratio order follows. When $n=1$ the density is a single exponential, and the conclusion is immediate from $\mu_1\ge\lambda_1$.

## 3. Scalar lemma

Inequality (2) holds for all $a,b,P\ge0$. Write $g=d(a+b)$, $d_0=d(a)$, $L=g(b+2v-2U)-1$. The right side minus the left side is
$$
 (d_0 D+20g)P^2+(D+d_0 E-20 L)P+E. \tag{3}
$$
If $b\le1$, then $L\le0$. For $b\ge7$, the logarithm of $1+D$ equals $\int_a^{a+b}d(s)\,ds$ and is increasing in $a$ and $b$. Thus
$$
 D\ge\frac{e^b-1}{b}-1.
$$
Dividing this lower bound by $b$ gives a power series with nonnegative coefficients. At seven its value exceeds 20, since $\sum_{i=0}^{21}7^i/i!>988=1+7(1+20\cdot7)$. Therefore $D\ge20b\ge20 L$. This leaves $1\le b\le7$.

Use the rectangle $0\le z\le1$, $1\le b\le7$, with $a=1/z-1$ and $z=0$ interpreted by limits. For a box let the induced bounds on $a,b$ be $a_0\le a\le a_1$ and $b_0\le b\le b_1$. We bound $d_0,g,D,E$ below at $(a_0,b_0)$ and $L$ above at $(a_1,b_1)$. The endpoint choices hold because

- $D$ is increasing in both arguments by the integral above,
- $E=h(a+b)-h(a)$ is increasing in both because $h$ is increasing and convex,
- $b+2v-2U$ is the increment of the increasing convex function $x+2u(x)$, so it is nonnegative and increasing in both arguments. Its product with $g$ is increasing too.

For the lower bound on $D$ use the identity
$$
 D=\frac{a e^b+(e^b-1)u(a)}{a+b}-1.
$$
The lower endpoint $a_0$ is always finite. At $a_1=\infty$ use $u=0,d=1$ for the upper bound on $L$.

Denote the lower bounds on the quadratic, linear and constant coefficients in (3) by $A,B,C$. The check requires $A>0,C>0$ and either $B\ge0$ or $B^2<4AC$. This suffices for every $P\ge0$. If it fails to certify the box, split both intervals at their midpoints and check all four children. The recursion starts at the entire rectangle and rejects any unresolved box at depth 16. It finishes with 2,683 accepted boxes and maximum depth 9. The children cover their closed parent, so this is an exhaustive certificate.

## 4. Reproduction

Run `python3 -IB certificate.py`. No floating-point comparisons or outside libraries are used. To enclose $e^x$ for $0\le x\le50$, sum the Taylor polynomial through degree 15 at $x/64$ exactly by Horner's rule. Its tail is bounded above by $2/16!$ because the argument is below one. Round outward to multiples of $10^{-14}$, then square six times rounding outward after each square. Use monotonicity in the denominator for $u$, and the formula for $d$. When $x\ge50$ the bounds $0\le u(x)\le10^{-14}$ follow from $e>5/2$ and $50\cdot10^{14}<(5/2)^{50}-1$. At zero and infinity the values are explicit. The bound on each coefficient follows by multiplying nonnegative lower factors and subtracting the upper bound on $20L$.

Run `python3 -IB witness.py` separately for the 21-component failure. These files support a written, computer-assisted proof of the threshold. They do not by themselves constitute a Lean proof of the classification.
