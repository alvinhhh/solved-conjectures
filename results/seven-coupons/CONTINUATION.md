# A lower bound for covering three points

**Claim.** Let each iid draw be a nonempty subset of three points, with total probabilities $s,p,h$ for sizes 1, 2, 3. The mean number $M$ of draws to cover all three satisfies
$$
 M\ge 2l-l^2D,\qquad
 D=\tfrac4{25}s+\tfrac59p+h=1-\tfrac{21}{25}s-\tfrac49p,
 \qquad 0\le l\le \tfrac{11}4.
$$
This supplies the three-point step in the [mean bound](DRAWN.md).

## Units and the bonus

Write $k$ for the number of new points in one original draw and $w=\Pr(k>0)$. Condition on a nonempty hit to define $s,p,h$. For finite mean, $w>0$. The original continuation mean is $M/w$ by geometric waiting times. For $a$ as in the mean bound, with $t=1/a$, $l=tw$, the bracket $0.370<a<0.371$ gives $l<100/37<11/4$. Since $R$ on hit counts $0,1,2,3$ takes values $0,2/9,5/9,1$, division of the claim by $w$ yields
$$
 \frac Mw\ge 2t-t^2\mathbb E R+
 \frac{14}{225a^2}\Pr(k=1).
$$
Here $\Pr(k=1)=ws$ is unconditional, and $14/225>(9/20)(371/1000)^2$. Thus the coefficient exceeds 0.45.

## Proof for small l

Assume finite mean throughout, since otherwise the claim is immediate. The first three terms in the tail sum give $M\ge 1+s+p+s^2$, since two singleton draws cannot cover three points. Hence
$$
 M-2l+l^2D\ge (l-1)^2+(1-21l^2/25)s+s^2+(1-4l^2/9)p.
$$
For $0\le l\le1$ all terms are nonnegative. For $1\le l\le3/2$, the coefficient of $p$ stays nonnegative and $1-21l^2/25\ge-2(l-1)$ by concavity of $2l-1-21l^2/25$ and its endpoint values. The remaining terms dominate $(s-(l-1))^2$.

## Reduction for 3/2 ≤ l ≤ 11/4

Write $x_i$ for the probability of singleton $i$, and $y_i$ for the probability of the pair missing $i$. The hit probability of point $i$ is $d_i=1-s+x_i-y_i$. Inclusion-exclusion over uncovered points, summed over times starting at zero, gives
$$
 M=1+\sum_i\frac1{d_i}-\sum_i\frac1{1-x_i}. \tag{1}
$$
The constant 1 is the contribution from all three points being uncovered at time zero.

### Case s ≥ p

We first reduce to $x=(A,b,b)$, $y=(p,0,0)$ without increasing (1), preserving $s,p,h$.

* Put $z_i=x_i-y_i$. If $z_i<0<z_j$, move $\min(-z_i,z_j)$ of pair mass from $y_i$ to $y_j$. This moves the two hit probabilities toward equality without crossing, decreasing their reciprocal sum while leaving $x$ fixed. Each step eliminates a nonzero coordinate of $z$. Since $\sum z_i=s-p\ge0$, we finish with all $z_i\ge0$.
* Order $z_1\ge z_2\ge z_3$. Holding $z$ fixed, put all the mass $p$ of $y$ on index 1 and set $x=z+y$. The new $x=(z_1+p,z_2,z_3)$ majorizes the old one, since its largest entry is at least as large and its smallest at most as large. Thus convexity increases or preserves $\sum 1/(1-x_i)$, with the $d_i$ unchanged. If $s=1$, then $p=0$ and this step changes nothing.
* For $x=(A,B,C)$ now, the terms in (1) for indices 2 and 3 sum to $f(B)+f(C)$ with $f(v)=1/(1-A-v)-1/(1-v)$. This is convex since $A\ge0$, so both entries may be replaced by $b=(B+C)/2$.

Consequently
$$
 M\ge 1+\frac1{1-2b-p}-\frac1{1-A}+\frac2{1-A-b}-\frac2{1-b}.
$$
Use $1/d\ge4l/3-(4l^2/9)d$ at $d=1-2b-p$. This cancels the $p$ term in $M-2l+l^2D$. With $u=A+b<1$ the resulting lower bound is
$$
 1-\frac{2l}3+l^2\left(\frac59-\frac{21}{25}u+\frac{11}{225}b\right)
 +\frac2{1-u}-\frac1{1-u+b}-\frac2{1-b}.
$$
For fixed $u$ this is concave in $b$. Since $A\ge b$, enlarge the interval to $0\le b\le u/2$ and check its endpoints. With $r=1-u\in(0,1]$, the two bounds to prove are
$$
 F_0(r,l)= -1-\frac{2l}3+\frac1r+
 l^2\left(\frac{21}{25}r-\frac{64}{225}\right)\ge0,\tag{2}
$$
$$
 F_1(r,l)=1-\frac{2l}3+\frac2r-\frac6{1+r}
 +l^2\frac{367r-117}{450}\ge0.\tag{3}
$$

### Case p ≥ s

Put $d=1-(2s+p)/3$, the average hit probability. Jensen's inequality on the positive sum in (1) and concentration of all singleton mass on one index to bound the negative sum give
$$
 M-2l+l^2D\ge \frac3d-1-\frac1{1-s}-2l
 +l^2\left(-\frac13+\frac{11}{225}s+\frac43d\right).
$$
At fixed $d$ this is concave in $s$, with $0\le s\le1-d$ because $p\ge s$. At $s=0$, the bound is at least $2l-l^2/3-2$ by $3/d+4l^2d/3\ge4l$. This is positive at both endpoints of the specified large-$l$ interval and concave. At $s=1-d$, use $1/d\ge4l/3-(4l^2/9)d$ on one of the two remaining copies of $1/d$. The result is exactly $F_0(d,l)$.

## Endpoint inequalities

For (2), $1/r+(21/25)l^2r\ge 2(91/100)l$ since $(91/100)^2<21/25$. The resulting concave quadratic in $l$ takes values $9/100$ and $37/1800$ at $3/2$ and $11/4$.

For (3), first check the two endpoint values of $l$. Multiply by $450r(1+r)$ to get
$$
 P_l(r)=900-(1350+300l+117l^2)r+
 (450-300l+250l^2)r^2+367l^2r^3.
$$
This polynomial is convex on $[0,1]$. The table gives the values at 0 and 1 of the tangent line at $x$, namely $P_l(x)+(r-x)P_l'(x)$. Positivity of both values proves the endpoint bounds.

| $l$ | $x$ | tangent at 0 | tangent at 1 |
|---|---|---|---|
| $3/2$ | $5/7$ | $3825/343$ | $5274/343$ |
| $11/4$ | $9/20$ | $5584797/64000$ | $4965807/64000$ |

Finally, for fixed $r$ an interior minimum in $l$ requires $367r-117>0$ and $l=150/(367r-117)$. The allowed $l$ interval then implies $9/20\le r\le3/5$. Substitution into (3) gives
$$
 \frac{(1-r)(2-r)}{r(1+r)}-\frac{50}{367r-117}.
$$
After clearing the positive denominators its numerator is
$$
 G(r)=(1-r)(2-r)(367r-117)-50r(1+r).
$$
Here $G''(r)=2202r-2536<0$, and the two endpoint values are $67383/8000$ and $1224/125$. This proves (3) and completes the continuation estimate.
