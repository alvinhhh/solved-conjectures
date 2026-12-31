# Five eighths at every prefix

**Theorem.** In every finite approval election with a nonempty electorate, one ranking satisfies justified representation at every prefix, and no fractional committee of the same size increases every voter's utility by more than $5/8$ at any prefix. Positive voter masses may be arbitrary. For explicit ballots and positive rational masses the ranking can be computed in deterministic polynomial bit time.

We use the coverage test of [Becker and Frank](https://arxiv.org/pdf/2612.35194v1#page=8). Their [question on p. 18](https://arxiv.org/pdf/2612.35194v1#page=18) concerns a universal constant below one. Here we improve [the two-thirds estimate](TWOTHIRDS.md) by accounting for how much represented mass must accumulate before certain expensive steps can occur. The computation will use [the rational construction](ALGORITHM.md). The existence proof does not need rational masses or that construction.

## 1. Scores

Normalize the voter masses $\mu_i$ to sum to one. The utility of a voter is the sum of committee entries on her approved candidates. A size-$j$ fractional committee has entries in $[0,1]$ and sum $j$. A voter is represented if she approves a selected candidate. JR at size $j>0$ means that for every candidate the mass of unrepresented supporters is strictly less than $1/j$.

If a voter has an empty ballot, the minimum gain of any challenger is at most zero. Repeatedly choosing a candidate with the most new mass then gives JR. Otherwise assume each voter approves some candidate. Put
$$
 E=5/8,\qquad c=2/5,\qquad \beta=1-c,\qquad b=c\beta,\qquad x_0=1000/1001.
$$
For $t\ge0$ let $x=\min(Et,1)$, and set
$$
 g(t)=\begin{cases}
 \beta&0\le x\le c,\\
 b/x&c<x\le x_0,\\
 b(1-x)/(x_0(1-x_0))&x_0<x\le1.
 \end{cases}
$$
Then $g$ is continuous, $0\le g\le\beta$, $Etg=xg\le b$, and $(1+t)g\le (1+c/E)\beta=123/125$. Indeed the final branch lies below $b/x$ since $x(1-x)$ decreases after $1/2$.

For a lottery on candidates, let $p_i$ be voter $i$'s approval probability and $a=\min_i p_i$. Choose a maximizer over $a>0$ of
$$
 \log a+\sum_i\mu_i\int_0^{p_i/a-1}g(t)\,dt .
$$
As in §1 of the two-thirds proof, the integral is bounded and the uniform lottery has positive minimum, so a maximizer exists. Set $t_i=p_i/a-1$, $x_i=\min(Et_i,1)$, $g_i=g(t_i)$,
$$
 D=\sum_i\mu_i t_i g_i,\qquad A=1-\sum_i\mu_i(1+t_i)g_i .
$$
Here $A\ge2/125$. For any other lottery with approval probabilities $p'_i$ the right derivative gives
$$
 A\min_{i:p_i=a}p'_i+\sum_i\mu_i g_i p'_i\le a.
$$
The minimum appears because the right derivative of the minimum is the least derivative among the active voters. Finite minimax, with these voters as rows and candidates as columns, gives a voter distribution $\rho$ on the active rows such that the weights $A\rho_i+\mu_i g_i$ give every candidate score at most $a$, where a score is the sum of supporter weights. The mean score under the maximizing lottery is $a$, so all its support candidates score $a$. The total weight is $1-D>0$.

## 2. What it suffices to bound

After $j$ selections write $r$ for represented mass, $u=1-r$, and
$$
 B=\frac1E\sum_{i\ \mathrm{unrepresented}}\mu_i x_i,\qquad z=\frac1{1+B}.
$$
Let $H$ be the largest new mass among available candidates, or zero when none remain. If $jH>r$, choose a candidate with new mass $H$ (coverage). Otherwise maximize score, breaking ties by maximizing new mass (score). If the new mass of the selection is $h$, then
$$
 h\ge a(u+B). \tag{1}
$$
This follows by taking the lottery mean, since previously selected candidates add zero mass. The rule satisfies prefix-JR. In fact after $j>0$ steps we have $jH<1$ for the new maximum $H$. If an unrepresented group of mass at least $1/j$ sharing an approval remained, the maximum available new mass would have been at least $1/j$ before each of the first $j$ steps. Consider the last score step among them. If its position was $i$, mass at least $(i-1)/j$ was represented before it, the step added positive mass by (1), and each subsequent step added at least $1/j$, a contradiction. The first step is a score step.

Let $X$ start at zero, adding $a-\sum_{\rm new}\mu_i g_i$ on each coverage step and zero on score steps. These increments are nonnegative. For a fractional challenger to any prefix, the weighted gain is at most $X$ at that prefix. Indeed the sum of the top $j$ scores bounds the challenger's score, and before position $i$ at least one of the top $i$ candidates remains. Thus it suffices to show
$$
 X+ED<E \tag{2}
$$
at full representation. Thereafter every step is a score step.

The proof of (2) below uses only the caps on $x_i,g_i$, their stated relation, (1) and the coverage test. In particular it allows the cost $a$ in $X$ and in (1) to be replaced by the same smaller positive number while keeping all $x_i,g_i$ fixed. The end estimate itself does not require monotonicity of $X$.

## 3. A reserve depending on the initial excess

Let $B_0$ be the initial $B$. Fix
$$
 C=\min(B_0,3/2),\qquad V=EC,\qquad U=1-V>0.
$$
At every stage $r\ge E(C-B)$ and $u\ge EB$ since $x_i\le1$.

For $0\le q\le\beta U$ put
$$
 d(q)=\sup_{V\le w<1}\frac{w(\beta-q/(1-w))}{1-q}.
$$
Writing $y=1-w$, the numerator is $\beta+q-\beta y-q/y$, maximized at $y=\min(U,\sqrt{q/\beta})$ with the limiting interpretation at zero. Thus
$$
 d(q)=\begin{cases}
 (\sqrt\beta-\sqrt q)^2/(1-q) &0\le q\le\beta U^2,\\
 V(\beta-q/U)/(1-q) & \beta U^2\le q\le\beta U.
 \end{cases} \tag{3}
$$
This function decreases continuously and strictly from $\beta$ to zero, by the formulas or by the strict decrease for each positive maximizing $w$. Let $q(s)$ denote its inverse, extended by zero for $s>\beta$, and let $Q(s)=\int_s^\infty q(y)\,dy$.

For $s\ge0$, $0<r<1$ and $B\ge0$ with $r\ge E(C-B)$ we have
$$
 r(\beta u-cB-q(s))\le s(1+B)(u+B)(1-q(s)). \tag{4}
$$
When $r\ge V$, use $w=r$ in (3) and $d(q(s))\le s$. If $r<V$, then $B\ge(V-r)/E$. Since $c/E\ge\beta$, we have $\beta u-cB\le\beta U$, and $u+B\ge U$. If the left side is positive, it suffices to apply the same bound with $w=V$.

## 4. Tracking progress between selections

Write $T=ja$. Maintain $s\ge0$, initially zero, and $Y=z+s$ with $T\le Yr$. Let
$$
 H_0(v)=-\log(1-v)-v,\qquad
 H_0(v)=-\log(1-r)-T/Y . \tag{5}
$$
The second equality defines $v$. Its right side lies between $H_0(r)$ and $-\log(1-r)$, hence $r\le v<1$ for $r<1$. At $r=1$ take $v=1$ by continuity. Use the potential
$$
 F=s u+Q(s)-cY(v-r).
$$
The term $v-r$ measures how much new mass can arrive before $T$ catches up with $Yr$ if time can increase at rate $Y/u$ per unit of mass.

First analyze a step of positive mass $h$ holding $B,z$ fixed at their old values. Interpolate linearly in represented mass, so $T$ has constant slope $\tau=a/h$. Use a dot to denote differentiation with respect to $r$. Throughout this interpolation $\tau\le1/(u+B)$ by (1), since $u$ only decreases. Conditions (4) still apply. Keep $s$ fixed on coverage steps. On score steps use the larger of the initial $s$ for that step and $T/r-z$, using the continuous limit at the starting point $r=0$. There $\tau\le z$. The ratio $T/r$ is monotone on the interior of the step, so each step has at most two smooth pieces. On coverage steps $r>0$ and $\tau<T/r$ initially by the coverage test, and throughout by linear interpolation. In particular $T\le Yr$ is preserved in both cases.

**Fixed $s$.** On $0<r<1$, equation (5) gives
$$
 \dot v=\frac{1-v}{v}\left(\frac1u-\frac{\tau}{Y}\right)\ge0,
$$
because $\tau\le1/(u+B)\le z/u$. Thus on a score step
$$
 \dot F=-s+cY(1-\dot v)\le cz.
$$
On a coverage step use convexity of $H_0$ to get
$$
 \frac{r}{u}(v-r)\le H_0(v)-H_0(r)=r-T/Y\le r(1-\tau/Y).
$$
Consequently
$$
 1-\dot v=\frac{v-r}{uv}-\frac{1-v}{v}(1-\tau/Y)
 \le1-\tau/Y.
$$
This gives $\dot F+\tau\le -s+c(Y-\tau)+\tau\le z$.

**Increasing $s$.** This occurs only on a score step. Then $T=Yr$, $v=r$, and
$$
 0<\dot s=(\tau-z-s)/r\le z/(u+B)-s/r .
$$
Here we used $(1/(u+B)-z)/r=z/(u+B)$. Now $\dot F=(u-q(s))\dot s-s$. If $u\le q(s)$ the derivative is nonpositive. Otherwise
$$
 \dot F\le\frac{z(u-q(s))}{u+B}-\frac{s(1-q(s))}{r}\le cz
$$
by (4). The bounds hold across the entire step by continuity, including either endpoint of $[0,1]$. Thus before changing $z$ the increase of $F$ is at most $czh$ on a score step and at most $zh-a$ on a coverage step.

**Updating $z$.** After the step keep $r,T,s$ fixed while increasing $z$ to its new value. Let $v_0(r)$ solve $H_0(v_0)=-\log(1-r)$ and put $m(r)=v_0(r)-r$, with $m(0)=m(1)=0$. Then
$$
 \frac{d}{dY}\big[Y(v-r)\big]=(v-r)+\frac{T}{Y}\frac{1-v}{v}\ge m(r). \tag{6}
$$
Indeed $T/Y=-\log(1-r)-H_0(v)$, so the middle expression as a function of $v$ has derivative $-(T/Y)/v^2\le0$, and $v\le v_0$. At $r=1$ the assertion is immediate. Also $v_0$ is concave, since $1-r=(1-v_0)e^{v_0}$ gives $v_0'=e^{-v_0}/v_0$ on the interior. Thus $m$ is concave and $m'\ge-1$.

## 5. Accounting for the drop in $B$

Let
$$
 k(z)=E\left[\frac{1001}{1000}(z-c)_++\frac{(z-c-b)_+^2}{4b}\right],
 \qquad P(w)=\int_0^w k(1/(1+y))\,dy .
$$
For the $x,g$ from §1,
$$
 \max\{z-c-g,\ cz-c\}+xg\le (x/E)k(z). \tag{7}
$$
When $z\le c$, the score expression is at most $c^2-c+b=0$ and the coverage expression is nonpositive. Suppose $z\ge c$. For $x\le c$ substitute $g=\beta$ and use $z\le1$ to bound both expressions by $x(z-c)$. For $x\ge c$ the score expression is at most $c(z-c)$. For coverage and $c\le x\le x_0$, use
$$
 (1-x)(z-c-b/x)\le x(z-c-b)_+^2/(4b),
$$
which follows by completing the square when $z-c\ge b$, and by sign otherwise. For $x\ge x_0$ use $1\le1001x/1000$.

Use primes for values after a step, $D_R=\sum_{\rm represented}\mu_i t_i g_i$, and $\ell=B-B'$. From §4 and (7), summing over newly represented voters gives
$$
 \Delta(X+ED_R+F-cr)\le\ell k(z)-c\,m(r')(z'-z).
$$
Define
$$
 f_C(y)=c\min\{m(E(C-y)),m(1-Ey)\}\qquad (0\le y\le C),
$$
and set it to zero for $y>C$. Then $cm(r')\ge f_C(B')$ by concavity and the bounds of §3. We also have
$$
 f_C(y)-f_C(B')\le E(y-B')\qquad (y\ge B').
$$
Indeed on $[0,C]$ the first function in the minimum has derivative at most $E$ before multiplication by $c$, and so does the second. Both are continuous and the minimum vanishes at $C$.

Consequently
$$
 P(B)-P(B')-\ell k(z)+c\,m(r')(z'-z)\ge
 \int_{B'}^B\frac{f_C(y)}{(1+y)^2}\,dy. \tag{8}
$$
The last term on the left covers the constant numerator $f_C(B')$. If $B'<C$, put $w=\min(B,C)$. On $[B',w]$ the slope of $k$ as a function of $z$ is at least $E$ for $z\ge c$. Hence the first three terms on the left contribute at least
$$
 E\int_{B'}^w\left(\frac1{1+y}-\frac1{1+w}\right)\,dy
 =E\int_{B'}^w\frac{y-B'}{(1+y)^2}\,dy.
$$
Beyond $w$ no increase in the numerator needs to be covered.

Initially $F=Q(0)$ and at full representation $F=Q(s)\ge0$. Also $P(B_0)=P(C)$. Summing yields
$$
 X+ED\le c+Q(0)+P(C)-I(C),\qquad I(C)=\int_0^C\frac{f_C(y)}{(1+y)^2}\,dy. \tag{9}
$$

## 6. A finite rational certificate

The right side of (9) is strictly below $623/1000$. We give the complete finite comparison, reproduced in [five.py](five.py). No optimization over profiles is needed.

Write $R(C)=Q(0)$ to show its dependence on $C$. It is nonincreasing because shrinking the domain in (3) can only decrease the area beneath the inverse. Also $I(C)$ is nondecreasing. Indeed $f_C(y)/c$ for $y\le C$ is the minimum of $m$ on $[E(C-y),1-Ey]$, an interval which shrinks as $C$ grows. The integrand in $P$ is nonnegative and convex by composition of a convex nondecreasing function with a convex function.

Use $h_0=1/32$, $y_i=i h_0$ for $0\le i\le48$. For $y_j\le C\le y_{j+1}$ upper-bound (9) by
$$
 c+\overline R(y_j)+\overline P(y_{j+1})-\underline I(y_j). \tag{10}
$$
Use the composite trapezoid rule with this mesh for $\overline P$.

For $\overline R$ use $V=Ey_j,\ U=1-V$. By interchanging the axes of the region under the graph, $R(y_j)=\int_0^{\beta U}d(q)\,dq$. In (3) majorize $1/(1-q)$ by $1+q+\cdots+q^{11}+q^{12}/c$, since $q\le\beta$. For $0\le i\le12$ the integral of $q^i$ times the numerator in (3) is
$$
 J_i=\beta^{i+2}\left[
 2\left(\frac{U^{2i+2}}{2i+2}-\frac{2U^{2i+3}}{2i+3}+\frac{U^{2i+4}}{2i+4}\right)
 +V\left(\frac{U^{i+1}}{(i+1)(i+2)}-\frac{U^{2i+2}}{i+1}+\frac{U^{2i+3}}{i+2}\right)
 \right].
$$
The first part uses $q=\beta t^2$, $0\le t\le U$. The second integrates the linear numerator on $[\beta U^2,\beta U]$. Take $\overline R=\sum_{i=0}^{11}J_i+J_{12}/c$.

For $\underline I$ lower-bound $m(r)$ by $\max(0,v-r)$, using the largest multiple $v$ of $1/1000$ in $[0,1]$ such that
$$
 (1-v)\sum_{i=0}^7 v^i/i!\ge1-r .
$$
This ensures $(1-v)e^v\ge1-r$ and thus $v\le v_0(r)$. Use these lower values at every mesh point of $f_{y_j}$ up to $y_j$. This function is concave on that interval as the minimum of two concave functions. Consequently the chords joining the lower values lie below it. For an interval $[y_i,y_{i+1}]$ with lower endpoint values $l,r_1$ and $l+r_1>0$, add
$$
 \frac{h_0(l+r_1)}2
 \left(1+y_i+h_0\frac{l+2r_1}{3(l+r_1)}\right)^{-2}
$$
to $\underline I$. This is Jensen's inequality for the convex function $(1+y)^{-2}$ with density proportional to the chord. Add zero when both values vanish.

For reproducibility the entire comparison has the following loop, where all sums are rational.

~~~text
for j = 0,...,47
    Rbar = sum(J_i for 0 <= i < 12) + J_12/c at C = j/32
    Pbar = sum of trapezoids on intervals i = 0,...,j
    Ilow = sum of chord bounds on intervals i = 0,...,j-1 at C = j/32
    check 1000*(c + Rbar + Pbar - Ilow) < 623
~~~

The largest value of (10) occurs at $j=29$ and lies strictly between $6224/10000$ and $6225/10000$. Thus (2) follows with more than $1/500$ to spare.

## 7. Computing a ranking

For rational masses use [the polynomial construction](ALGORITHM.md), substituting the present $E,g$ and the present definition of $B$. All iteration and eligibility parameters there can be left unchanged. Here are the checks needed for that substitution.

* We have $A\ge2/125>0$ and total score weight $1-D\le1$. The integral of $g$ on the positive axis is bounded by $\beta/E=24/25<1$. Hence along the improving steps $a\ge e^{-1}/M>1/(3M)$, where $M$ is the number of candidates, assumed positive.
* The slope magnitudes of $g$ are at most $bE/c^2$ on the middle branch and $bE/(x_0(1-x_0))$ on the last nonzero branch. Both are less than $170$. Thus $(1+t)g(t)$ is $500$-Lipschitz since $1+t\le1+1/E$ before cutoff. The original smoothness bound and rational bit-length proof apply without changing the step size.
* With the score approximation and eligible candidates of that construction, (1) holds with $\alpha=a-d>0$ in place of $a$, where $d$ is the allowance for discarded lottery mass. No use of the inverse function in §3 is needed by the algorithm. Equation (9) with this reduced cost bounds the **final** $X+ED$ by $623/1000$.
* For the prefix comparison replace the coverage cost $\alpha$ by $a+2\eta$. Each increased charge is nonnegative, so their sum is at most the corresponding full-ranking sum. If $L$ is the total number of coverage steps, the prefix loss is at most
$$
 X_{\rm end}+L(d+2\eta)+(M-L)(\sigma+2\eta)
 \le X_{\rm end}+3/20000.
$$
Here the last summand on the left covers all score steps. The overhead is smaller than $1/500$, so the claimed simultaneous bound follows.
