# An 11/5 competitive ratio for cumulative incremental selection

**Theorem.** Let $S$ be a nonnegative $n\times n$ matrix with weakly decreasing rows. The deterministic twelve-window rule below produces a permutation $\pi$ in $O(n^2)$ arithmetic operations such that for every permutation $\sigma$ and every $1\le k\le n$,
\[
 F_k(\sigma)\le \frac{11}{5}F_k(\pi),
 \qquad F_k(\pi)=\sum_{a=1}^k\sum_{j=a}^k S_{\pi(a)}(j).
\]
Ties are arbitrary. In particular, the same permutation works for every horizon.

Born, Disser, Stahlberg and Thelen, [Cumulative Incremental Maximization of Decreasing Sequences, §§1.1 and 2](https://arxiv.org/pdf/2612.24552v1#page=2), ask to narrow the gap between their impossibility result at $8/5$ and their factor 7 algorithm. The [one-window prefix comparison](https://github.com/alvinhhh/solved-conjectures/blob/main/results/cumulative-selection/PROOF.md) and the [two-window proof for 23/10](../upper/PROOF.md) precede the argument here. A [simpler four-window rule](FOUR.md) gives $9/4$. The optimum remains open.

Two observations allow many window lengths. First, one comparison with the immediately preceding winner can pay simultaneously for the changes of slope at all interior knots of the score. In a budget through step $T$, this leaves a single additional charge, for step $T+1$. Second, earlier steps where a unit row scores less than one still give useful partial credit. Accounting for that credit allows an initial window of length just $t/2$.

## 1. The rule

All terminating decimals are exact rationals. At step $t$ use twelve windows beginning at column $t$. Their lengths are $L_\ell t/200$ and their coefficients are $W_\ell$.
\[
\begin{array}{c|rrrrrrrrrrrr}
 L_\ell&100&200&250&288&320&346&368&388&406&423&439&455\\
 W_\ell&48&7&9&10&14&14&17&18&20&22&24&28
\end{array}
\]
Write $p_0=1$, $p_\ell=1+L_\ell/200$, $r=p_{12}=3.275$, $\rho=11/5$, $c=0.279$, and
\[
 N=\sum_{\ell=1}^{12}W_\ell(p_\ell-1)=18649/50,\qquad w_\ell=W_\ell/N .
\]
For each unused row let $G_t(L)$ denote its sum starting at column $t$ over length $L$, using a fractional last entry and extending the row by zeros. Choose an unused row maximizing
\[
 U_t=\frac{1}{t}\sum_{\ell=1}^{12}w_\ell G_t((p_\ell-1)t).
\]
Twelve evaluations by row prefix sums take constant time. No parameter in this rule depends on the horizon.

Write $(z)_+=\max(z,0)$. A unit row has value one at columns $j<x$ and zero thereafter. Its score is
\[
 u_x(t)=\phi(x/t),\qquad
 \phi(y)=\sum_{\ell=1}^{12}w_\ell\min\{(y-1)_+,p_\ell-1\}.
\]
Put $q_\ell=\phi(p_\ell)$ and $\lambda_\ell=\sum_{i\ge\ell}w_i$. Thus $\phi$ is concave on $[1,\infty)$ with slope $\lambda_\ell$ on $(p_{\ell-1},p_\ell)$. Any nonnegative decreasing row is a nonnegative linear combination of unit rows, with coefficient $S(d)-S(d+1)$ at $x=d+1$. Thus each row's score is nonincreasing in $t$, as are the winning scores $H_t$ since the available set shrinks. At $k=1$ the score is at most the first entry and at least $\phi(2)$ times that entry. Since $\phi(2)>1/2$, the first step is already 2-competitive.

## 2. A certificate for all horizons

Fix $K=k+1\ge3$. Interior knots have indices $1\le\ell\le11$. Put
\[
 B_\ell=1+(p_\ell-1)/q_\ell,\qquad B=B_1.
\]
These numbers increase with $\ell$ and are less than $r$. The coefficients satisfy, simultaneously for every interior knot,
\[
 q_\ell(r-B_\ell)\le c p_\ell\lambda_{\ell+1}.                               \tag{1}
\]
Choose numbers $a\le m_a\le\min(ra,K)$ for $1\le a\le k$, with $m_1\le B$. Define $D_1=D_{k+1}=0$ and
\[
 D_a=\rho\max_{\ell=1,\ldots,11}
 \frac{q_\ell(m_a-B_\ell a)_+}{\phi(p_\ell a/(a-1))-q_\ell}
 \quad (2\le a\le k).                                                      \tag{2}
\]
Every denominator is positive. For large $a$ it equals $p_\ell\lambda_{\ell+1}/(a-1)$, so (1) bounds the charge at $m_a=ra$ by $\rho c\,a(a-1)$ for every knot. The [score design lemma](STRUCTURE.md) gives a backward recurrence maximizing the score subject to (1) and describes its continuous limit. The [integer construction](coefficients.py) rounds the coefficients from the longest window down, preserving slack in (1).

It suffices to give nondecreasing $0=V_0\le V_1\le\cdots\le V_k$, $V_1\ge3$, with differences $\Delta V_t=V_t-V_{t-1}$ satisfying
\[
 \sum_{t\le a}\Delta V_t\big(u_{p_\ell a}(t)-q_\ell\big)
 \ge (1-q_\ell)a\qquad (2\le a\le k,\ 1\le\ell\le11),                    \tag{3}
\]
\[
 \sum_{t=1}^k\Delta V_t u_x(t)\ge x\qquad(3\le x\le K,\ x\text{ integral}),\tag{4}
\]
\[
 \sum_{i=1}^k(V_T-i)_++\sum_{a\le T}(m_a-V_T)_++D_{T+1}
 \le\rho\sum_{a\le T}(m_a-a)\qquad(1\le T\le k).                           \tag{5}
\]
All these quantities except the score function are for the analysis. They can depend on $K$.

### A single row

For benchmark position $i\le k$ put $W_{it}=(V_t-i)_+-(V_{t-1}-i)_+$, with $W_{it}=0$ for $i>k$. For a row at greedy position $a\le k$ and benchmark position $i$ let
\[
 C_a(i)=\rho(m_a-a)-(m_a-\max\{V_a,i\})_+ .
\]
For $a>k$ set $C_a(i)=D_a=0$. Write $U_t$ for this row's score at step $t$, and $P,R$ for its benchmark and greedy rewards. We claim
\[
 P+C_a(i)U_a\le \rho R+\sum_{t\le\min(a,k)}W_{it}U_t+D_a(U_{a-1}-U_a),   \tag{6}
\]
omitting the last term for $a=1$.

By linearity at fixed positions consider a unit row. Let $X=\min(x,K)$, so $P=(X-i)_+$ and $R=(X-a)_+$. For $a\ge X$ the comparisons alone cover $P$. Indeed $u_x\ge u_X$, and $u_X(t)=0$ from $X$ onward. When $i\le k$, replacing $\Delta V_t$ by $W_{it}$ in (4) deletes at most $i$ units of weight worth at most one each. For $X=2$ only $i=1$ matters, and $(V_1-1)\phi(2)\ge1$. The coefficient term on the left vanishes and the last term on the right is nonnegative.

For $a\le k$ it remains to check $x\ge a$. At $x=ra$ all scores through $a$ equal one and $X\ge m_a$. At $X=m_a$ the assertion follows from
\[
 (m_a-i)_+\le (V_a-i)_++(m_a-\max\{V_a,i\})_+
\]
for $i\le k$, and is immediate for $i>k$. Increasing $X\ge m_a$ only increases $\rho(X-a)-(X-i)_+$. This also covers $x>ra$.

At an interior knot $x=p_\ell a$ write $q=q_\ell$. Every score through $a$ lies in $[q,1]$. If $i\le k$, changing $\Delta V_t$ to $W_{it}$ in (3) loses at most $(1-q)i$. Consequently
\[
 \sum_{t\le a}W_{it}u_x(t)\ge q(V_a-i)_++(1-q)(a-i)_+ .
\]
For $a=1$ the second term vanishes so no use of (3) is needed. Adding $q(m_a-\max\{V_a,i\})_+$ gives at least $q(m_a-i)_++(1-q)(a-i)_+$. This last bound is zero when $i>k$, and hence applies there as well.

Put $d=X-a-q(m_a-a)$. Since $m_a\le K$, $(-d)_+=q(m_a-B_\ell a)_+$, including when $X=K<p_\ell a$. By (2) the last term of (6) is at least $\rho(-d)_+$, also for $a=1$ by $m_1\le B$. After moving $C_a(i)U_a$ to the right, the additional amount available beyond the two positive parts is at least $\rho d+\rho(-d)_+=\rho d_+$. Convexity gives
\[
 (X-i)_+\le q(m_a-i)_++(1-q)(a-i)_++d_+ .
\]
This proves (6) at the knots.

On each interval between successive knots beginning at $x=a$, the right side minus the left in (6) is concave for either formula $X=x$ or $X=K$. Indeed every compared score is concave in $x\ge a$, the score at $a$ is affine on this interval, and the negative benchmark term is concave. If $K$ lies inside the interval, the inequality at the right endpoint survives extending $X=x$ to that endpoint since $\rho(X-a)-(X-i)_+$ increases for $X\ge a$. This proves the inequality through $K$ by concavity, and the constant-$X$ formula then covers the rest. Only integral cutoffs are used for decomposition. The interpolation above uses real cutoffs on $x\ge a$.

### Summing the comparisons

Let $i_a$ be the benchmark position of the row chosen at $a$, and $\mathcal L_t=\sum_{a\ge t}W_{i_a t}$ over all rows still available, including positions $a>k$. Each comparison score at $t$ is bounded by $H_t$. In the cumulative comparison weight through $T$, a row removed at $a\le T$ with $i=i_a\le k$ saves $(V_T-\max\{V_a,i\})_+$ relative to $\sum_{i=1}^k(V_T-i)_+$. This saving plus $C_a(i)$ is at least $\rho(m_a-a)-(m_a-V_T)_+$. When $i>k$ the same bound holds without the saving. Hence (5) implies
\[
 \sum_{t\le T}\mathcal L_t+D_{T+1}\le\sum_{a\le T}C_a(i_a).
\]
Multiply by $H_T-H_{T+1}$ with $H_{k+1}=0$ and sum. The result is
\[
 \sum_{t\le k}\mathcal L_t H_t+\sum_{a=2}^kD_a(H_{a-1}-H_a)
 \le\sum_{a\le k}C_a(i_a)H_a .
\]
For $2\le a\le k$, the row chosen at $a$ was available at $a-1$, so $U_{a-1}-U_a\le H_{a-1}-H_a$ for that row. Thus all comparison costs cancel in the sum of (6), proving sufficiency.

## 3. The discrete boundary and partial credit

Write
\[
 s=7/4,\quad \epsilon=0.04,\quad j=1/r,\quad h=1/B,\quad b=0.51,
 \qquad v_t=\max\{3,s(t+1/2)+\epsilon\}\quad(t\ge1),\qquad v_0=0 .
\]
For all horizons the caps $m_a=\min(K,\widehat m_a)$ will come from the same sequence. Use the grid $10^{-6}\mathbb Z$ and round down to this grid with $[\,\cdot\,]$. Set $\widehat m_1=[B]$. For $t=1,\ldots,62$ form
\[
 A_t=\rho\sum_{a\le t}(\widehat m_a-a)
     -\sum_{i\ge1}(v_t-i)_+-\sum_{a\le t}(\widehat m_a-v_t)_+ ,
\]
\[
 \widehat m_{t+1}=\left[\min\left\{r(t+1),\quad
 \min_\ell\left(B_\ell(t+1)+
 \frac{A_t(\phi(p_\ell(t+1)/t)-q_\ell)}{\rho q_\ell}\right)\right\}\right]. \tag{7}
\]
Use $\widehat m_a=ra$ for $a\ge64$. Equation (7) chooses the largest grid cap allowed by the one-step budget at $v_t$ before horizon truncation. The finite checks verify $a\le\widehat m_a\le ra$, monotonicity, and
\[
 \sum_{a=1}^{63}(ra-\widehat m_a)=30.169011 .
\]
They also verify for $1\le t\le89$ that $A_t$ is nonnegative and covers (2) at $a=t+1$ with $m_a=\widehat m_a$.

Both constructions of $V$ below satisfy
\[
 V_t\ge \min\{v_t,\;s(5K/8)+\epsilon\}\quad(t\ge1).                      \tag{8}
\]
This suffices for (3). Indeed, for $t\le\lfloor 5a/8\rfloor$ we have $t+1/2\le5K/8$, hence $V_t\ge v_t$. The factors $u_{p_\ell a}(t)-q_\ell$ are nonnegative and nonincreasing through $a$. By summation by parts one may truncate at $\lfloor 5a/8\rfloor$ and use differences of $v$ there. The 418 rational sums for $2\le a\le39$ and $1\le\ell\le11$ satisfy (3) with these substitutions.

For $a\ge40$ and $\ell\ge2$, all scores through $\lfloor 0.6a\rfloor$ are one since $0.6r\le p_2$. The weight there is at least $s(0.6a-1/2)+\epsilon\ge a$. For the first knot, divide the left side of (3) by $1-q_1$ and use the five endpoints
\[
 (\theta_1,\ldots,\theta_5)=(p_1/r,0.50,0.55,0.59,0.625),\qquad \theta_0=0.
\]
On $\lfloor\theta_{i-1}a\rfloor<t\le\lfloor\theta_i a\rfloor$ the normalized factor is at least $d_i=(\phi(p_1/\theta_i)-q_1)/(1-q_1)$. These lower bounds decrease from $d_1=1$. Using $V_{\lfloor\theta_i a\rfloor}\ge s(\theta_i a-1/2)+\epsilon$ and summing by parts gives at least
\[
 a s\sum_{i=1}^5(\theta_i-\theta_{i-1})d_i-s/2+\epsilon
 >1.029a-s/2+\epsilon\ge a .
\]
This proves (3).

## 4. Finite horizons

For $3\le K<300$ one can choose the weights entirely by integer arithmetic. For each $1\le T\le k$, take the largest grid value $z_T$ between the lower bound in (8) and $2K$ that satisfies (5) at $V_T=z_T$. The cost in (5) is nondecreasing for $V_T\ge T$ because an increase of size $\eta$ adds at least $T\eta$ to the first sum and saves at most $T\eta$ in the second. The lower bound in (8) is at least $T$ and belongs to the grid. Thus bisection suffices after testing this lower bound. Put $V_T=\min_{u\ge T}z_u$ with $u\le k$. This gives monotone weights, preserves (8) since its lower bound increases weakly, and preserves (5).

The following finite sums suffice.

1. For each $K=3,\ldots,299$, form $m_a=\min(K,\widehat m_a)$ for $1\le a<K$. For each $T$ compute the right side of (5) less $D_{T+1}$ and round this quantity down to the grid. The remaining costs are grid values, so this rounding is exact for feasibility.
2. Test the lower endpoint, bisect as above, and take suffix minima. Check $V_1\ge3$, monotonicity, (8) and the original budget at every prefix.
3. For each $x=3,\ldots,K$ test $\sum_{t=1}^{x-1}\Delta V_t\phi(x/t)-x\ge0$.

The [exact verifier](check.py) checks all 44,550 prefix budgets. The smallest mass surplus exceeds $0.01927$ and occurs at $(K,x)=(26,8)$. To evaluate the budget efficiently, for a grid argument $z$ set $n_0=\min(k,\lfloor z\rfloor)$ and $l=\#\{a\le T:m_a\le z\}$. With $M_i=\sum_{a\le i}m_a$, the first two sums of (5) are exactly
\[
 n_0 z-n_0(n_0+1)/2+M_T-M_l-(T-l)z.
\]
For the mass calculation a common denominator is $10^6 R\,\operatorname{lcm}(1,\ldots,x)$, where $R$ clears denominators of the score slopes and intercepts. There is no floating-point acceptance test.

## 5. Larger horizons

Assume $K\ge300$. Let $f$ be linear between the knots in this table.
\[
\begin{array}{c|rrrrrrrrr}
 y&0&j&.31&.32&.33&.34&.35&.36&.37\\
 f(y)&0&sj&.55376&.59252&.62941&.66484&.69909&.73236&.76481\\[2pt]
 \hline
 y&h&.40&.42&.44&.46&.48&.50&b\\
 f(y)&.80450&.83461&.86740&.89886&.92912&.95825&.98634&1
\end{array}
\]
From $b$ through 1 set $f(y)=1+\frac{\rho}{2}((1-b)^2-(1-y)^2)$. Take
\[
 V_0=0,\qquad V_t=\max\{3,K f((t+1/2)/K)+\epsilon\}\quad(t\ge1).
\]
The slopes are positive until 1. The ratio $g(y)=f(y)/y$ is constant through $j$, increases through $h$ and then decreases. This follows by evaluating the knot ratios and using $y f'(y)<f(y)$ from $b$ onward. Since $g(5/8)>s$, the weights satisfy (8).

### Continuous budget

Let
\[
 M(y)=\min(ry,1),\qquad
 J(y)=\rho c\,y\min\left(y,\frac{(1-By)_+}{r-B}\right).
\]
For $T\ge90$ and $y=(T+1/2)/K$, one has $D_{T+1}\le K^2J(y)$. To see this, put $a=T+1$. The case $a=k+1$ is automatic. Otherwise $p_\ell a/T\le p_{\ell+1}$ since $\max_\ell p_\ell/(p_{\ell+1}-p_\ell)=639/16$. Hence by (1) each charge in (2) is at most
\[
 \rho c\,T\min\left(a,\frac{(K-B_\ell a)_+}{r-B_\ell}\right).
\]
For $y\le j$ use $T(T+1)\le(T+1/2)^2$. For $y\ge j$ use $T\le Ky\le a$ and the fact that $(1-uy)_+/(r-u)$ decreases weakly with $u<r$ when $ry\ge1$.

For $v=f(y)$ the continuous budget is
\[
 \int_0^1(v-i)_+\,di+\int_0^y(M(u)-v)_+\,du+J(y)
 \le \rho\int_0^y(M(u)-u)\,du.                                             \tag{9}
\]
Through $b$ we have $v\le M(y)$, so the surplus is
\[
 G(y,v)=(\rho-1)\int_0^y M(u)\,du-\rho y^2/2+yv-(1+j)v^2/2-J(y).
\]
On $[0,j]$ this is a constant times $y^2$. On each linear segment of slope $P$ in $[j,h]$ the second derivative is
\[
 -\rho+2P-(1+j)P^2+2\rho c B/(r-B)<-4.
\]
On $[h,b]$ the joint quadratic in $y,v$ is concave since $\rho(1+j)>1$ and $J=0$. Thus it suffices to evaluate the 16 nonzero knots. The values of $10^6G$ rounded down in order are
\[
 223,\ 15,\ 44,\ 74,\ 104,\ 134,\ 169,\ 206,\ 112,\ 3,\ 2,\ 6,\ 1,\ 2,\ 1,\ 12 .
\]
From $b$ onward $v\ge1$, and the surplus remains its value at $b$. This proves (9).

### Converting to a prefix budget

For $T\ge90$ multiply (9) by $K^2$. Put $V_*=Kf(y)$ and $V=V_T=V_*+\epsilon$. Raising the benchmark argument from $V_*$ to $V$ costs at most $\epsilon\min(V,K)$ and decreases the second cost. The arithmetic progression estimate
\[
 \int_0^K(V-i)_+\,di-\sum_{i=1}^{K-1}(V-i)_+
 \ge \tfrac12\min(V,K)-\tfrac18
\]
follows for $V\le K$ by writing $V=\lfloor V\rfloor+\eta$ and using $\eta(1-\eta)\le1/4$, and is immediate for $V>K$.

With $m(t)=\min(rt,K)$, the function $\rho(m(t)-t)-(m(t)-V)_+$ is concave as the minimum of two concave functions. Its midpoint sum at $1,\ldots,T$ dominates its integral from $1/2$ to $T+1/2$. The omitted half-cell costs at most $\rho(r-1)/8$. Replacing $m(a)$ by $m_a$ loses at most $30.169011\rho$. Including $1/8$, the total error is less than $67.13$. The saving $0.46\min(V,K)$ covers it since it is at least $0.46s(90+1/2)>72$ for $y\le j$ and at least $0.46sj\cdot300>72$ for $y\ge j$. This proves (5) for $T\ge90$.

For $T\le89$ we have $(T+1/2)/K<j$ and $r(T+1)\le K$, so $V_T=v_T$ and all caps through $T+1$ agree with the untruncated ones. The checks following (7) prove (5) here.

## 6. Mass of the comparisons

Let $w_0=f'$ on the open pieces, taking right limits and extending by zero after 1. For $0<z\le1$ define
\[
 I(z)=\int_0^1 w_0(zu)\phi(1/u)\,du
     =\sum_{\ell=1}^{12}\lambda_\ell\int_{z/p_\ell}^{z/p_{\ell-1}} f(y)y^{-2}\,dy.
\]
The second formula is integration by parts with $\phi(1/u)=1$ near zero. Hence
\[
 zI'(z)=\lambda_1g(z)-\sum_{\ell=1}^{12} w_\ell g(z/p_\ell).
\]
If $g(z)\ge s$, then $g(y)\ge s$ throughout $(0,z]$, and the integral formula gives $I(z)\ge I(j)$. If $g(z)<s$, then $g$ stays below $s$ and decreases from $z$ onward. For every $z\le u\le1$ all earlier arguments satisfy $g(u/p_\ell)\ge g(u)$ by the shape of $g$. Since $\lambda_1=\sum w_\ell$, $I$ is nonincreasing there. Thus
\[
 I(z)\ge\min\{I(j),I(1)\}>1.001 .
\]
For a rational check split the integrals at the knots of $f$. If $f(y)=A+Ly+Dy^2$ on $[\alpha,\beta]$, the integral of $f(y)y^{-2}$ is $A(1/\alpha-1/\beta)+L\log(\beta/\alpha)+D(\beta-\alpha)$ with $L\ge0$. Substitute the lower sum $2\sum_{d=0}^{12}\xi^{2d+1}/(2d+1)$ for the logarithm, where $\xi=(\beta-\alpha)/(\beta+\alpha)$. This follows by integrating the geometric series. The rational bounds exceed $1.001210$ and $1.001088$ for $I(j)$ and $I(1)$ respectively.

Take an integer $60\le x\le K$. Write $U(t)=\phi(x/t)$, $U(0)=1$, and set $Z_0=0$, $Z_t=Kf((t+1/2)/K)$ for $1\le t\le k$. We claim
\[
 \sum_{t=1}^k(Z_t-Z_{t-1})U(t)\ge x I(x/K)-4.8/x.                          \tag{10}
\]
The sum rounds $U$ to its value at the nearest integer in the integral of $w_0(t/K)U(t)$ from $0$ to $K$. The initial half-cell is included at $t=1$, which is exact there. The last half-cell has rounded value zero even when $x=K$.

Let $P$ be the largest slope of $f$, on $[j,0.31]$. On a unit cell centered at $t$ split the weight into $w_0(t/K)$ and its difference from this value. For the constant part, the loss is at most $P/8$ times the positive variation of $U'$ in the cell interior. Indeed the unweighted loss is the integral of $U'(t+a)-U'(t-a)$ against $1/2-a$ over $0<a<1/2$. The total positive variation is $J_0/x$ where $J_0=\sum_\ell w_\ell p_\ell^2$. The derivative starts and ends at zero and the only downward changes are jumps of $w_\ell p_\ell^2/x$ at $x/p_\ell$.

For the other part, $U$ is Lipschitz with constant $M_0/x$ where $M_0=\max_\ell \lambda_\ell p_\ell^2$. Bound the change of weight on each half-cell by its variation there, and integrate distance from the center to get $1/8$. The variations sum to at most $2P-s$ since the weight rises from $s$ to $P$ and then decreases to zero. The total error is at most
\[
 \frac{P J_0+(2P-s)M_0}{8x}<4.8/x ,
\]
proving (10).

Replacing $Z$ by $V$ increases the left side by
$\sum_{t=1}^k(V_t-Z_t)(U(t)-U(t+1))\ge0.04$ by summation by parts, since the coefficients are nonnegative and sum to one. Now $0.001x+0.04>4.8/x$ for $x\ge60$. For $3\le x\le59$ all required $t<x$ have $(t+1/2)/K\le58.5/300<j$, so $V_t=v_t$. The 57 rational sums have minimum surplus greater than $0.01927$ at $x=8$. This proves (4) and the theorem.

## Verification

Run [check.py](check.py) with Python 3. It checks the score law, the 418 partial comparisons, the cap recurrence and untruncated budgets, the finite horizons, the segment inequalities, the logarithm bounds, the rounding constants and the small cutoffs. It uses integer and rational arithmetic throughout. The large-horizon argument is analytic. The code requires Python 3.9 or later.

The [direct row checks](verify_rows.py) use literal window coefficients and harmonic prefix sums to check (3)–(5) at 31 values of $K$, including $299,300,301$. They also evaluate (6) on all position pairs and all distinct integral unit cutoffs for $3\le K\le20$. The [reference implementation](selection.py) uses integer coefficients for both competitive ratios. Its [small-instance tests](test_selection.py) enumerate all greedy tie paths and all benchmark permutations on the 3,304 multisets of decreasing rows over $\{0,1,2\}$ of sizes one through four. These tests supplement the proof.
