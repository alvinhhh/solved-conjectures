# Three fifths at every prefix

**Theorem.** Consider any finite approval election with positive voter masses and at least one voter. There exists a ranking satisfying justified representation at every prefix such that at each prefix, every fractional committee of the same size gives at least one voter a utility gain of at most $3/5$. For explicit ballots and positive rational voter masses a ranking with this guarantee can be found in deterministic polynomial bit time.

We retain the coverage test of [Becker and Frank](https://arxiv.org/pdf/2612.35194v1#page=8) for their [question on p. 18](https://arxiv.org/pdf/2612.35194v1#page=18). This improves the [five-eighths estimate](FIVE.md). The new observation is that as each voter is represented, both the remaining mass and its excess approval probability fall together. Charging for the two changes simultaneously gives a larger saving. A second clock makes the saving explicit, even in steps where the ranking is well ahead of its coverage requirement.

## 1. Reduction to a sequence of steps

Normalize the masses $\mu_i$ to sum to one. A fractional committee has entries in $[0,1]$ summing to its size. Utility is the sum of entries of approved candidates. A voter is represented when a selected candidate is approved. Justified representation (JR) at size $j>0$ means that the unrepresented supporters of any candidate have total mass strictly less than $1/j$.

Use §§1–2 of [the five-eighths proof](FIVE.md) with
$$
 E=\beta=3/5,\qquad c=2/5,\qquad b=c\beta,\qquad x_0=1000/1001.
$$
An empty ballot certifies the gain bound by itself, and choosing the most new mass at every step suffices for JR. Otherwise use the maximizing lottery of that proof, with approval probabilities $p_i$, minimum $a>0$ and
$$
 t_i=p_i/a-1,\quad x_i=\min(Et_i,1),\qquad
 g_i=g(t_i)=\begin{cases}
 \beta& x_i\le c,\\
 b/x_i&c<x_i\le x_0,\\
 b(1-x_i)/(x_0(1-x_0))&x_i>x_0 .
 \end{cases}
$$
Indeed $(1+t_i)g_i\le(1+c/E)\beta=1$, $Et_i g_i=x_i g_i\le b$, and the integral of $g$ on the positive half-line is at most $\beta/E=1$. Thus $A=1-\sum_i\mu_i(1+t_i)g_i\ge0$ and $D=\sum_i\mu_i t_i g_i\le c$. Taking a right derivative at the maximizer and applying finite minimax still provides nonnegative voter weights $A\rho_i+\mu_i g_i$ summing to $1-D$, giving every candidate score at most $a$ and each support candidate score exactly $a$. If $A=0$ the derivative already gives the required bound on each candidate.

After $j$ selections, let $r$ be represented mass and put
$$
 u=1-r,\qquad B=\sum_{\rm unseen}\mu_i x_i/E,\qquad z=1/(1+B).
$$
Write $H$ for the largest new mass of any available candidate. If $jH>r$, choose one with new mass $H$ (coverage). Otherwise choose a maximum-score candidate with the most new mass among ties (score). Both kinds of step give new mass
$$
 h\ge a(u+B) \tag{1}
$$
by averaging over the lottery. This gives JR as in the five-eighths proof. Let $X$ add $a-\sum_{\rm new}\mu_i g_i$ at coverage steps and zero at score steps, starting at zero. The increments are nonnegative. Comparing to the top scores at each prefix gives a weighted gain at most $X$ for any fractional challenger. We will show that at full representation
$$
 X+ED<599/1000 . \tag{2}
$$
There are only score steps afterwards. This proves the theorem for existence. The proof of (2) also allows the same reduced positive cost in (1) and $X$ with the voter data fixed. Only the final value of this reduced-cost sum is used.

## 2. A clock that runs at least as fast

Write $B_0$ and $z_0$ for initial values. Interpolate in represented mass $r$ up to full representation, processing the new voters in any order within each step. At a voter with $x=x_i$ we have
$$
 B'=-x/E,\qquad z'=z^2x/E,\qquad E(B_0-B)\le r,\qquad EB\le u.
$$
Primes denote differentiation in $r$. The actual clock has value $ja$ after $j$ steps and constant slope $a/h$ on the next step. By (1) its slope is at most $f=1/(u+B)$ at the start of the step. This function is nondecreasing.

Start a second clock $T$ at zero. Write $\theta=T/r$, with initial value $z_0$. On a score step give $T$ the constant slope $\tau=\max(a/h,\theta_{\rm start})$, and on a coverage step give it slope $\tau=\theta_{\rm start}$. Then throughout each step
$$
 T\ge\text{actual clock},\qquad z_0\le\theta\le\tau\le f,
 \qquad\theta\text{ is nondecreasing}.
$$
Indeed the first step is a score step with $\tau=z_0$. On coverage steps $a/h<ja/r$ at the start by the test, so the asserted domination continues. The ratio on a step is a weighted average of its starting value and $\tau$. This proves all claims inductively. Until full representation, $h>0$ by (1). Thus even the final step has a finite constant slope, and there are only finitely many steps.

Let $s$ be the running maximum of $(\theta-z)_+$ starting at zero, and set
$$
 Y=z+s,\qquad w=T/Y,\qquad L=E(1+B_0),\qquad p=z_0/z .
$$
We have $\theta\ge z_0+s$ by monotonicity of $\theta$ and $z$. Consequently
$$
 rp\le w\le r,\qquad 0\le1-p=\frac{B_0-B}{1+B_0}\le r/L. \tag{3}
$$
Define $v$ by
$$
 H_0(v)=-\log(1-r)-w,\qquad H_0(v)=-\log(1-v)-v .
$$
Equivalently $H_0(v)-H_0(r)=r-w$, with $r\le v<1$ for $r<1$. Set $v=1$ at $r=1$. For $0<r<1$ put $d=1-w/r$. Integrating $H_0'(t)=t/(1-t)$ from $r$ to $v$ gives both
$$
 d\ge(v-r)/u,\qquad
 \frac{v^2-r^2}{2u}\le rd\le r^2/L.
$$
In particular
$$
 1\le v/r\le\sqrt{1+2u/L}\le1+u/L. \tag{4}
$$
These estimates are the benefit of using the faster clock.

## 3. Two savings estimates

Write $y=B$, $e(y)=E\min(y,1)$ and
$$
 N=v-r+w(1-v)/v,\qquad A_y=\frac{E\beta}{cz}=\frac9{10}(1+y).
$$
We claim that for $0<r<1$
$$
 N+\frac{Ey\,r(1-v)}{uv}\ge Ey,\qquad N+A_y d\ge e(y). \tag{5}
$$

For the first bound, $p=E(1+y)/L\ge Ey/L$. Thus $(p+Ey/u)r/v\ge Ey/u$ by (4). Substituting $w\ge rp$ gives at least $v-r+(1-v)Ey/u\ge Ey$ because $Ey\le u$.

For the second, if $A_y<r(1-v)/v$, use $w=r(1-d)$ to get $N+A_y d\ge A_y\ge e(y)$. Otherwise the coefficient of $d$ is nonnegative. Substituting $d\ge(v-r)/u$ gives
$$
 N+A_y d\ge u-\frac{1-r/v}{u}\big(1-(1+A_y)v\big)
 \ge W(y),
$$
where by (4) and $L\ge E(1+y)$ we may take
$$
 W(y)=u-\frac1u\left(1-\sqrt{\frac{E(1+y)}{E(1+y)+2u}}\right)
                     \big(1-(1+A_y)r\big)_+ .
$$
At fixed $r$, the two factors after $1/u$ are nonnegative, nonincreasing and convex functions of $y$. For the first, the fraction under the square root is increasing and concave. The product is nonincreasing and convex, as follows by the convexity inequality for each factor and their common direction of monotonicity. Thus $W$ is nondecreasing and concave. It suffices to check $W(y)\ge Ey$ at $y=0$ and $y=\min(1,u/E)$. If $y>1$, the bound at $1$ suffices by monotonicity of $W$ and constancy of $e$ on that range.

* At zero the positive part vanishes unless $u>9/19$. In the latter case $\sqrt{3/(3+10u)}\ge1-u$, since $(1-u)^2(3+10u)$ is decreasing there and below $3$ at $9/19$. The positive part is at most $u$, which proves $W(0)\ge0$.
* At $y=u/E\le1$ we have $(1+A_y)r=(19/10+9y/10)(1-3y/5)\ge1$ by concavity and the two endpoints. Hence $W(y)=u$.
* At $y=1$ with $u\ge3/5$ we need only consider $(14u-9)/5>0$. We have $\sqrt{3/(3+5u)}\ge(81-20u)/100$, since $(3+5u)(81-20u)^2$ has maximum $29791$ on $[0,1]$ at $u=19/20$. Now
$$
 u(u-3/5)-\frac{14u-9}{5}\frac{19+20u}{100}
 =\frac{220u^2-386u+171}{500}>0
$$
by the negative discriminant. This gives $W(1)\ge3/5$.

## 4. Continuous accounting

Take $C=\min(B_0,1)$, $V=EC$ and $U=1-V$. Use the reserve from §3 of [the five-eighths proof](FIVE.md). Thus $q(s)$ is the inverse of the decreasing function
$$
 q\longmapsto\sup_{V\le l<1}\frac{l(\beta-q/(1-l))}{1-q},
 \qquad 0\le q\le\beta U,
$$
extended by $q(s)=0$ for $s>\beta$. Put $Q(s)=\int_s^\infty q(t)\,dt$. The same argument there applies because $r\ge E(C-B)$ and $c/E\ge\beta$. It gives
$$
 r(\beta u-cB-q(s))\le s(1+B)(u+B)(1-q(s)). \tag{6}
$$
Set
$$
 F=su+Q(s)-cY(v-r).
$$
We prove
$$
 F'+c z'e(B)\ \le\
 \begin{cases}
 cz&\text{on score steps},\\
 z-\tau&\text{on coverage steps}.
 \end{cases} \tag{7}
$$
The clock is piecewise linear. Within each individual voter interval, $\theta$ is constant or has the form $a_1-a_2/r$ with $a_2\ge0$, and $z$ is convex. Thus $\theta-z$ is concave there, and its running maximum has finitely many smooth pieces. All quantities in $F$ are continuous at both endpoints, with $v(0)=0$ and $v(1)=1$. It suffices to differentiate on the open pieces, then use continuity.

**Fixed $s$.** Holding $Y$ temporarily fixed, write $v_*'=(1-v)(1/u-\tau/Y)/v$. The full derivative is
$$
 F'=-s+cY(1-v_*')-cz'N.
$$
This follows by differentiating $H_0(v)=-\log(1-r)-T/Y$, including the contribution of $Y'=z'$.

On score steps $\tau/Y\le f/z=1/(1-rz)$. Hence
$$
 Yv_*'\ge z\,\frac{1-v}{v}\frac{r(1-z)}{u(1-rz)}
 \ge z'\frac{EB\,r(1-v)}{uv},
$$
using $z'\le z^2/E$ and $1-z=Bz$. The first bound in (5) now gives (7) since $-s+cY\le cz$.

On coverage steps $\tau=\theta$, $d=1-\tau/Y$ and $v-r\le ud$. Thus
$$
 1-v_*'=\frac{v-r}{uv}-\frac{1-v}{v}d\le d .
$$
Consequently $F'+\tau\le z-\beta Yd-cz'N$. As $\beta Y\ge\beta z\ge cz'A_B$, the second bound in (5) gives (7).

**Increasing $s$.** This requires a score step. We have $Y=\theta$, $v=r$, and
$$
 s'=(\tau-z-s)/r-z'\le z/(u+B)-s/r-z',
 \qquad F'=(u-q(s))s'-s.
$$
If $q(s)\le\beta u$, retain the saving $(u-q(s))z'\ge cu z'$ and use (6) to obtain
$$
 F'+cu z'\le z\frac{u-q(s)}{u+B}-\frac{s(1-q(s))}{r}\le cz.
$$
If $q(s)>\beta u$, use $s'>0$ to get $F'\le cu s'-s\le cz-cu z'$ directly. Both imply (7) since $e(B)\le u$.

## 5. Rational upper bound

Interpolate $X$ within a voter interval at rate $a/h-g_i$ for coverage and zero for score, and let $D_R$ accumulate the represented voters' contributions to $D$ at rate $t_i g_i$. Put
$$
 k(z)=E\left[\frac{1001}{1000}(z-c)_+ +\frac{(z-c-b)_+^2}{4b}\right].
$$
Inequality (7) of [the five-eighths proof](FIVE.md) gives
$$
 \max(z-c-g_i,cz-c)+x_i g_i\le x_i k(z)/E.
$$
Indeed its proof only uses $x_i,g_i,c,\beta,b,x_0$ and the ratio $k/E$, all with the same relations as there. Since $a/h\le\tau$, (7) above proves
$$
 (X+ED_R+F-cr)'\le(-B')\big[k(z)-cz^2 e(B)\big].
$$
Initially $F=Q(0)$ and finally $F=Q(s)\ge0$. Write $R(C)=Q(0)$ and
$$
 K(y)=k(1/(1+y))-\frac{c e(y)}{(1+y)^2}.
$$
Integration gives $X+ED\le c+R(C)+\int_0^{B_0}K(y)\,dy$.

For $y\ge1$ put $z=1/(1+y)\le1/2$. We have $z-c-cz^2\le0$, so $K(y)\le E/10000$ whether or not $z\ge c$. Since $B_0\le1/E$, the integral beyond $1$ contributes at most $1/25000$. For $0\le y\le1$,
$$
 K(y)=E\left[\frac{601}{1000}z+cz^2-\frac{1001}{1000}c+
                         \frac{(z-c-b)_+^2}{4b}\right].
$$
This is convex by composition and is nonnegative by its value at $z=1/2$ and monotonicity in $z$.

Here is the finite arithmetic for (2), reproduced in [three.py](three.py). Use $y_j=j/32$ for $0\le j\le32$. Since $R$ is nonincreasing, for $y_j\le C\le y_{j+1}$ we have
$$
 X+ED\le c+\overline R(y_j)+\frac1{64}\sum_{i=0}^{j}
       (K(y_i)+K(y_{i+1}))+\frac1{25000}. \tag{8}
$$
The sum is the upper trapezoid estimate. For $\overline R$ use the same geometric majorant as in §6 of [the five-eighths proof](FIVE.md). Explicitly, take $V=E y_j$, $U=1-V$ and put
$$
 J_i=\beta^{i+2}\left[
 2\left(\frac{U^{2i+2}}{2i+2}-2\frac{U^{2i+3}}{2i+3}+
                  \frac{U^{2i+4}}{2i+4}\right)
 +V\left(\frac{U^{i+1}}{(i+1)(i+2)}
       -\frac{U^{2i+2}}{i+1}+\frac{U^{2i+3}}{i+2}\right)\right].
$$
Then $\overline R(y_j)=\sum_{i=0}^{11}J_i+J_{12}/c$. Evaluating (8) for $j=0,\ldots,31$ gives a unique maximum at $j=25$ strictly between $59879/100000$ and $59880/100000$. This proves (2).

## 6. Rational implementation

For rational masses use [the polynomial algorithm](ALGORITHM.md) with $E,g,B$ as above. Three details ensure the earlier complexity and approximation proof applies.

1. Only $A\ge0$ is needed for the payoff bounds, the mean score inequality and the minimization in (11) there. No division by $A$ occurs. The total score weight is at least $1-c$. The bound on the integral in §1 gives $a\ge e^{-1}/m>1/(3m)$ along improvements, for $m\ge1$ candidates. The total increase in the objective is at most $\log m+1$.
2. The two nonconstant pieces of $g$ have slope magnitudes at most $bE/c^2$ and $bE/(x_0(1-x_0))$, both below $170$. Thus $(1+t)g(t)$ is $500$-Lipschitz, using $1+t\le1+1/E$ before the cutoff. The same step size, iteration bounds and bit lengths work.
3. Apply (1)–(8) with the reduced positive cost $\alpha=a-d_{\rm alg}$, where $d_{\rm alg}$ is the allowance for discarded lottery mass in the algorithm. At each prefix the weighted gain is at most the resulting **final** $X$ plus $3/20000$, by the nonnegative enlarged coverage charges and the score-step errors there. Since $599/1000+3/20000<3/5$, the gain of at least one voter is below $3/5$.

The optimal universal constant remains undetermined.
