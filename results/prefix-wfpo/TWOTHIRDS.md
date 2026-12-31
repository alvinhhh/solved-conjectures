# Two thirds at every prefix

**Theorem.** In every finite approval election with a nonempty electorate there is a ranking satisfying justified representation at every nonempty prefix for which no fractional committee of the same size raises every voter's utility by more than $2/3$. The same ranking works at all sizes. Voters may have arbitrary positive masses $\mu_i$ summing to one.

This sharpens the answer to [Becker and Frank, §7](https://arxiv.org/pdf/2612.35194v1#page=18) in [the basic proof](BASIC.md). We use their selection rule with different candidate scores. The question about PJR and weak integral Pareto optimality is separate.

The argument bounds the total score sacrificed by choices made for representation. The main difficulty is that choosing a high-scoring candidate can make future representation more expensive. We measure the time available for such choices using the approval probabilities of the voters still waiting. When a voter with unusually high approval probability becomes represented, we retain some of the resulting slack for later steps.

## 1. A supporting lottery

A voter values a fractional committee by summing its entries over the candidates she approves. Entries are in $[0,1]$ and sum to the size of the committee. A voter is represented if the prefix contains at least one approved candidate. JR at size $j>0$ requires the mass of unrepresented supporters of each candidate to be strictly less than $1/j$.

If any voter approves nobody, her possible gain is zero. Repeatedly maximizing newly represented mass gives JR in this case. Indeed, if a group of mass at least $1/j$ sharing an approval remained unrepresented after $j$ steps, each of those steps would have added at least $1/j$ new mass, leaving none for that group. Henceforth everyone approves at least one candidate.

Put
$$
 E=2/3,\qquad x(t)=\min(Et,1),\qquad x_0=1000/1001.
$$
For $t\ge0$ define, with $x=x(t)$,
$$
 g(t)=
 \begin{cases}
  1/2&0\le x\le1/2,\\
  1/(4x)&1/2<x\le x_0,\\
  (1-x)/(4x_0(1-x_0))&x_0<x\le1 .
 \end{cases}
$$
This continuous function satisfies $0\le g\le1/2$, $Etg=xg\le1/4$ and $(1+t)g\le7/8$. Indeed $x(1-x)$ decreases from $1/2$ onward, so the last branch lies below $1/(4x)$. For $x<1$ use $t=3x/2$, splitting at $1/2$, and otherwise $g=0$.

For a lottery on candidates let $p_i$ be voter $i$'s approval probability and $a=\min_i p_i$. Choose a lottery maximizing
$$
 \log a+\sum_i\mu_i\int_0^{p_i/a-1}g(t)\,dt
$$
over lotteries with $a>0$. The uniform lottery has positive minimum, and the integral is bounded. Thus a maximizing sequence has $a$ bounded away from zero and compactness gives a maximizer. Write $t_i=p_i/a-1$, $x_i=x(t_i)$, $g_i=g(t_i)$ and
$$
 A=1-\sum_i\mu_i(1+t_i)g_i>0,\qquad D=\sum_i\mu_i t_i g_i .
$$

In the direction of any lottery with approval probabilities $p'_i$, the right derivative is
$$
 A\min_{i:p_i=a} p'_i/a+\sum_i\mu_i g_i p'_i/a-1\le0 .
$$
Here the derivative of the minimum is the least derivative among the voters attaining it. Apply finite minimax to the payoff $A p'_j/a+\sum_i\mu_i g_i p'_i/a$, with the minimizing player choosing a voter $j$ attaining the minimum and the maximizing player choosing a candidate. The derivative inequality gives a distribution $\rho$ on the minimizing voters such that the weights
$$
 w_i=(A\rho_i+\mu_i g_i)/a
$$
give each candidate score at most one. A candidate's score is the sum of the weights of its supporters. Under the chosen lottery the expected score is $\sum_i w_i p_i=1$, so every candidate in its support scores one. Also
$$
 a\sum_i w_i=1-D>0. \tag{1}
$$

## 2. One ranking, one total cost

After $j$ selections, let $r$ denote the mass already represented and $u=1-r$. Write
$$
 B=E^{-1}\sum_{i\text{ unrepresented}}\mu_i x_i,\qquad z=z(B),\qquad z(v)=1/(1+v).
$$
Let $H$ be the largest possible new mass among remaining candidates. If $jH>r$, choose a candidate attaining $H$ (a coverage step). Otherwise maximize score and break ties by maximizing new mass (a score step). Break all remaining ties arbitrarily.

In either case the new mass $h$ satisfies
$$
 h\ge a(u+B),\qquad au\le zh,\qquad a-zh\le zar . \tag{2}
$$
Indeed $a(u+B)$ is at most the mean new mass under the lottery since $x_i\le Et_i$. If the mean is positive, some support candidate attains at least the mean and is still available. Such candidates have maximum score. The other inequalities use $u(1+B)\le u+B$ and $a(1+B)\le h+ar$.

Before every selection $r>(j-1)H$. This holds initially as $H>0$. On a coverage step $r+h=r+H>jH$. On a score step $r\ge jH$ and either $h>0$ by (2) or $r=1,H=0$. Since $H$ cannot increase this proves the induction. Thus $jH<r+H\le1$. This proves JR at every nonempty prefix, including the full ranking where everyone is represented.

Let $U$ be the voters first represented at coverage steps so far and set
$$
 X=a\,(\text{number of coverage steps so far})-\sum_{i\in U}\mu_i g_i .
$$
The weighted utility gain of any fractional challenger to a prefix is at most $X/a$. Indeed its score is at most the sum of the $j$ highest scores. On step $k$ at least one of the $k$ highest-scoring candidates is still available, so a score step achieves at least the $k$-th highest score. The loss on each coverage step is at most one minus the score of its choice, which includes at least $\sum_{\rm new}\mu_i g_i/a$ from newly represented voters. This comparison also shows that $X$ is nondecreasing, because each chosen candidate scores at most one. By (1) it therefore suffices to prove
$$
 X+ED\le E \quad\text{at the end of the ranking}. \tag{3}
$$

## 3. A score-step inequality

For $0\le v\le1$ set
$$
 d(v)=\frac{v^2}{4-2v^2},\qquad q(d(v))=\frac{2(1-v)^2}{(2-v)^2}.
$$
This defines $q$ on $[0,1/2]$ because $d$ increases from zero to $1/2$. Set $q(t)=0$ for $t>1/2$ and $Q(s)=\int_s^\infty q(t)\,dt$. Then $q$ is nonincreasing, $0\le q\le1/2$ and, for all $u\in[0,1]$ and $t\ge0$,
$$
 (1-u)(u/2-q(t))\le t u(1-q(t)).
 \tag{4}
$$
For $t=d(v)$ the right side minus the left equals
$\tfrac12(u-2(1-v)/(2-v))^2$. For $t\ge1/2$ the assertion follows from $q(t)=0$.

The initial reserve satisfies $Q(0)<477/10000$. Indeed, $q$ is convex on $[0,1/2]$. On $0<v<1$ the negative derivative with respect to $d$ equals
$$
 \frac{2(1-v)(2-v^2)^2}{v(2-v)^3}.
$$
Its logarithmic derivative with respect to $v$ is
$-1/(1-v)-1/v-4v/(2-v^2)+3/(2-v)<0$, using $1/(1-v)+1/v\ge4$. Continuity gives convexity through both endpoints. Thus with $d_j=d(j/12)$ a rational trapezoid bound gives
$$
 Q(0)\le\frac12\sum_{j=1}^{12}(d_j-d_{j-1})(q(d_j)+q(d_{j-1}))<477/10000 .
$$

We use the following consequence. Write $r'=r+h,\ u'=u-h$. If $s'>s\ge0$, $r>0$, $0\le Z\le1$ and
$$
 s'-s\le d-s'h/r,\qquad d\ge0,\qquad du\le Zh,
$$
then
$$
 s'u'+Q(s')-su-Q(s)\le Zh/2. \tag{5}
$$
Indeed, writing $q'=q(s')$, the left side is at most $(u-q')(s'-s)-s'h$ by monotonicity of $q$. This is nonpositive if $u\le q'$. Otherwise it is at most
$$
 \big[(1-q'/u)Z-s'(1-q')/r\big]h .
$$
By (4), $1/2-q'/u\le s'(1-q')/r$. Multiplying the left side of this inequality by $Z$ leaves it at most the same nonnegative right side. This proves (5).

## 4. Keeping the unused slack

Keep a nondecreasing parameter $s$, initially zero, with
$$
 J=z(1+s)r-ja\ge0.
$$
Use the functions
$$
 l(u)=u/4+u^2/6,\qquad F=su+Q(s)-l(u)J.
$$
We write primes for the values after one step. To separate the effect of the change in $B$, write
$$
 \widehat J=z(1+s')r'-(j+1)a,\qquad
 J'=\widehat J+(z'-z)(1+s')r'.
$$
Thus when estimating the change of $F$ using $\widehat J$ in place of $J'$, we may subtract at least $l(u')r'(z'-z)$ at the end.

On a **coverage step**, keep $s'=s$. Here $j>0$, $r>0$ and $jh>r$, so
$$
 a\le\big(z(1+s)-J/r\big)h,\qquad \widehat J\ge J.
$$
Since $0\le l'\le1$, the change in $F$ before updating $z$ is at most $-sh+hJ$. Adding the bound for $a$ and using $r\le1$ yields
$$
 a+F'-F\le zh-l(u')r'(z'-z). \tag{6}
$$

On a **score step**, choose
$$
 s'=\max\{s,(j+1)a/(zr')-1\}.
$$
Here $r'>0$ by (2). This gives $\widehat J\ge0$. We claim
$$
 F'-F\le zh/2-l(u')r'(z'-z). \tag{7}
$$
If $u=0$ this follows from monotonicity of $Q$. Suppose $u>0$.

* If $s'=s$, the change before updating $z$ is
$$
 -sh+\big(l(u)-l(u')\big)J+l(u')\big(a-z(1+s)h\big).
$$
By convexity of $l$, $J\le z(1+s)r$, and (2), this is at most
$$
 -sh+h\,l'(u)z(1+s)r+l(u)zar
 \le -sh+zh(1+s)r\big(l'(u)+l(u)/u\big)\le zh/2 .
$$
The last inequality uses $(1-u)(l'(u)+l(u)/u)=(1-u^2)/2$.

* If $s'>s$, then $\widehat J=0$. By (2),
$$
 r(s'-s)=a/z-(1+s')h-J/z\le ar-s'h-J/z .
$$
Hence $r>0$ and $\theta=J/(zar)$ lies in $[0,1)$. Apply (5) with $d=(1-\theta)a$ and $Z=(1-\theta)z$. The increase of $su+Q(s)$ is at most $(1-\theta)zh/2$. The cost of using up $J$ is $l(u)J\le u\theta zar/2\le\theta zh/2$ by (2). This proves (7).

Both cases preserve $J'\ge0$. The common saving in (6) and (7) will be important even on a step covering many voters at once.

## 5. Charging each newly represented voter

Write $b=B-B'$ for the decrease at a step and define
$$
 k(z)=E\left[\frac{1001}{1000}(z-1/2)_++(z-3/4)_+^2\right],
 \qquad P(B)=\int_0^B k(z(v))\,dv,
$$
where $y_+=\max(y,0)$. For all $t\ge0$ and $0\le z\le1$, with $x=x(t)$,
$$
 \max\{z-1/2-g(t),\,z/2-1/2\}+xg(t)\le (x/E)k(z). \tag{8}
$$
Both expressions on the left are nonpositive when $z\le1/2$ since $xg\le1/4$. Suppose $z\ge1/2$. If $x\le1/2$, then $g=1/2$, and both expressions after adding $xg$ are at most $x(z-1/2)$. For $x\ge1/2$ the score expression $z/2-1/2+xg$ is at most $(z-1/2)/2$. For the coverage expression $z-1/2-(1-x)g$ we distinguish two cases.

* For $1/2\le x\le x_0$, if $z\le3/4$ then $z-1/2\le1/(4x)$. Thus the coverage expression is at most $x(z-1/2)$. For $z\ge3/4$ use
$$
 x\big[(z-1/2)+(z-3/4)^2\big]-\left(z-1/2-\frac{1-x}{4x}\right)
 =\frac{(2x(z-1/4)-1)^2}{4x}\ge0.
$$
* For $x\ge x_0$ use $1\le(1001/1000)x$.

Let $D_V=\sum_{i\text{ represented}}\mu_i t_i g_i$. By (6)–(8), summing over the newly represented voters gives
$$
 \Delta(X+E D_V+F-r/2)\le b\,k(z)-l(u')r'(z'-z). \tag{9}
$$
In particular $P(B)-P(B')\ge b\,k(z)$ by monotonicity. We next retain the improvement coming from the last term of (9) and the fact that $k(z(v))$ increases as $v$ decreases.

## 6. Accounting for the whole drop in excess

Let $B_0$ denote the initial $B$, let $c=\min(B_0,1)$, and put
$$
 f(v)=\tfrac E5 \max(0,\min(v,c-v)).
$$
At every step
$$
 l(u')r'\ge f(B').
$$
Indeed $u'\ge EB'$ and $r'\ge E(B_0-B')$ because each $x_i\le1$. Thus with $w=5f(B')$ we have $w\le1/3$ and $u'\in[w,1-w]$. The function $(1-u)l(u)$ is concave on $[0,1]$. Its value at $w$ is at least $w(1-1/3)(1/4+1/18)=11w/54$ since $(1-w)(1/4+w/6)$ decreases. Its value at $1-w$ is at least $w\,l(2/3)$. Both exceed or equal $w/5$.

We claim the following estimate for the entire step, including the case $B'<c<B$.
$$
 P(B)-P(B')-b\,k(z)+l(u')r'(z'-z)
 \ \ge\ \int_{B'}^B\frac{f(v)}{(1+v)^2}\,dv. \tag{10}
$$
The last term on the left pays for the constant $f(B')$ in the numerator, since $z'-z$ is the integral of $(1+v)^{-2}$ over this interval. If $B'\ge c$ there is nothing more to show. Otherwise set $y=\min(B,c)$. On $[B',y]$ we have $z(v)\ge z(y)\ge1/2$, so
$$
 \begin{aligned}
 P(B)-P(B')-b\,k(z)
 &\ge E\int_{B'}^y (z(v)-z(y))\,dv\\
 &=E\int_{B'}^y \frac{v-B'}{(1+v)^2}\,dv .
 \end{aligned}
$$
This covers the increase $f(v)-f(B')\le E(v-B')/5$. Beyond $y$ in the step there is no positive increase. This proves (10).

## 7. The final estimate

At the start $F=Q(0)$. At the end $r=1$, $B=0$, $D_V=D$ and $F=Q(s)\ge0$. Summing (9) and (10) gives
$$
 X+ED\le 1/2+Q(0)+P(c)-\frac E5 L(c),\qquad
 L(c)=2\log(1+c/2)-\log(1+c).
$$
Here $P$ is constant above one and the integral of $f(v)/(1+v)^2$ was split at $c/2$. On $[0,1]$, $L$ is convex since $(1+c)^{-2}\ge2(2+c)^{-2}$. Its tangent at one gives $L(c)\ge\log(9/8)-(1-c)/6\ge2/17-(1-c)/6$. Furthermore $z(v)-1/2\ge(1-v)/4$ for $v\in[c,1]$. Completing the square gives
$$
 P(1)-P(c)+\tfrac E5 L(c)
 \ge E\left(\frac{(1-c)^2}{8}+\frac{2}{85}-\frac{1-c}{30}\right)
 \ge E\left(\frac{2}{85}-\frac1{450}\right).
$$
Direct integration gives
$$
 P(1)/E=\tfrac{1001}{1000}(\log2-1/2)+\tfrac7{16}-\tfrac32\log(4/3).
$$
Use $\log2<1733/2500$ and $7/16-(3/2)\log(4/3)<3/500$. For these logarithm bounds and the one for $9/8$, expand $\log((1+x)/(1-x))=2\sum_{j\ge0}x^{2j+1}/(2j+1)$ at $x=1/3,1/7,1/17$ respectively. Keep the first three terms and, for the upper bound only, add $2x^7/(7(1-x^2))$.

Finally,
$$
 X+ED<\frac12+\frac{477}{10000}+
 \frac23\left[\frac{1001}{1000}\left(\frac{1733}{2500}-\frac12\right)
 +\frac3{500}-\frac2{85}+\frac1{450}\right]<\frac23 .
$$
This proves (3), and hence the simultaneous guarantee. The accompanying [rational checks](thirds.py) cover the constants and finite examples.
