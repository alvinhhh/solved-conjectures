# Four windows give a 9/4 competitive ratio for cumulative incremental selection

**Theorem.** Let $S$ be a nonnegative $n\times n$ matrix with weakly decreasing rows. At step $t$ select an unused row maximizing the weighted sum of its four window sums starting at column $t$, using the lengths and coefficients in the table.
\[
\begin{array}{c|cccc}
\text{length}&23t/25&39t/25&47t/25&55t/25\\
\text{coefficient}&7&7&9&15 .
\end{array}
\]
Use a fractional last entry and extend rows by zeros. For the resulting permutation $\pi$, every permutation $\sigma$ and every $1\le k\le n$ satisfy
\[
 F_k(\sigma)\le \tfrac94 F_k(\pi),
 \qquad F_k(\pi)=\sum_{a=1}^k\sum_{j=a}^k S_{\pi(a)}(j).
\]
Any tie rule works. Row prefix sums give $O(n^2)$ arithmetic operations.

Born, Disser, Stahlberg and Thelen, [Cumulative Incremental Maximization of Decreasing Sequences, §§1.1 and 2](https://arxiv.org/pdf/2612.24552v1#page=2), ask to narrow the gap between their impossibility result at $8/5$ and their factor 7 algorithm. The [prefix comparison proof for one window](https://github.com/alvinhhh/solved-conjectures/blob/main/results/cumulative-selection/PROOF.md) and the [two-window proof for 23/10](../upper/PROOF.md) precede this result. We use a **single comparison with the immediately preceding winner** to handle every interior knot of the score. This works with arbitrarily many knots. In a cumulative budget through step $T$, it leaves just one additional charge, for step $T+1$. A small reduction of the reward credited at the first nine steps handles the discrete boundary. The [twelve-window rule](PROOF.md) improves the bound to $11/5$. The optimal competitive ratio remains open.

## 1. A certificate for a mixture of windows

Write $p=(1.92,2.56,2.88,3.2)$, $w=(7,7,9,15)$, $r=p_4$, $N=\sum_\ell w_\ell(p_\ell-1)=1682/25$, and $\rho=9/4$. Terminating decimals denote exact rationals. Normalize the score of each row by dividing the algorithm's sum by $Nt$. On a unit row equal to one for columns $j<x$ and zero thereafter the score is
\[
 u_x(t)=\phi(x/t),\qquad
 \phi(y)=N^{-1}\sum_\ell w_\ell\min\{(y-1)_+,p_\ell-1\}.
\]
An arbitrary decreasing row is a nonnegative linear combination of these rows, with coefficient $S(d)-S(d+1)$ at $x=d+1$. Thus scores of a fixed row are nonincreasing in $t$, and so are the winning scores $H_t$ since the available set shrinks. At $k=1$ the score lies between $\phi(2)=468/841$ times the first entry and that entry, giving the claim.

Fix $K=k+1\ge3$. At each interior knot let $q_\ell=\phi(p_\ell)$ and $B_\ell=1+(p_\ell-1)/q_\ell$. For each $a\le k$ choose a real $m_a$ in $[a,\min(ra,K)]$, with $m_1\le B_1=\min_\ell B_\ell$. Define $D_1=D_{k+1}=0$ and
\[
 D_a=\rho\max_{\ell<4}
 \frac{q_\ell(m_a-B_\ell a)_+}{\phi(p_\ell a/(a-1))-q_\ell}
 \quad (2\le a\le k).                                                    \tag{1}
\]
All denominators are positive. It suffices to find nondecreasing $0=V_0\le V_1\le\cdots\le V_k$ satisfying
\[
 V_1\ge3,\qquad V_{\lfloor 3a/5\rfloor}\ge a\quad (2\le a\le k),           \tag{2}
\]
\[
 \sum_{t=1}^k(V_t-V_{t-1})u_x(t)\ge x\quad(3\le x\le K,\ x\text{ integral}),\tag{3}
\]
\[
 \sum_{i=1}^k(V_T-i)_++\sum_{a=1}^T(m_a-V_T)_++D_{T+1}
 \le\rho\sum_{a=1}^T(m_a-a)\quad(1\le T\le k).                             \tag{4}
\]
The fraction $3/5$ in (2) equals $p_1/r$. The same certificate applies to any finite mixture with positive weights, replacing $3/5$ by the first knot divided by the last, the knot range in (1) by all interior knots, and requiring $\phi(2)\ge1/2$.

### Proof of sufficiency

For benchmark position $i\le k$ put $W_{it}=(V_t-i)_+-(V_{t-1}-i)_+$, and set $W_{it}=0$ for $i>k$. For a row at greedy position $a\le k$ and benchmark position $i$ define
\[
 C_a(i)=\rho(m_a-a)-(m_a-\max\{V_a,i\})_+ .
\]
For $a>k$ put $C_a(i)=D_a=0$. Write $U_t$ for the score of this one row at $t$, and $P,R$ for its benchmark and greedy rewards. We claim
\[
 P+C_a(i)U_a\le \rho R+\sum_{t\le\min(a,k)}W_{it}U_t+
                     D_a(U_{a-1}-U_a),                                   \tag{5}
\]
omitting the last term for $a=1$.

By linearity at fixed positions, consider a unit row. Put $X=\min(x,K)$, so $P=(X-i)_+$ and $R=(X-a)_+$. For $a\ge X$ the comparisons alone cover $P$. Indeed $u_x(t)\ge u_X(t)$ and $u_X$ vanishes from $X$ onward. For $i\le k$ changing the coefficients in (3) to $W_{it}$ discards at most $i$ units of weight worth at most one each. For $X=2$ only $i=1$ matters and $(V_1-1)\phi(2)\ge1$. When $C_a(i)$ can be nonzero and $a\ge X$, the score $U_a$ vanishes. The last term of (5) is nonnegative.

For $a\le k$ it remains to check $x\ge a$. At $x=ra$ all scores through $a$ are one and $X\ge m_a$. At $X=m_a$ the required inequality follows from
\[
 (m_a-i)_+\le (V_a-i)_++(m_a-\max\{V_a,i\})_+
\]
for $i\le k$ and is immediate for $i>k$. Increasing $X\ge m_a$ only increases $\rho(X-a)-(X-i)_+$. This covers $x\ge ra$.

At $x=p_\ell a$ write $q=q_\ell$. The scores through $a$ are at least $q$ and those through $\lfloor 3a/5\rfloor$ equal one. By (2) the comparisons, together with $q(m_a-\max\{V_a,i\})_+$, give at least
\[
 q(m_a-i)_++(1-q)(a-i)_+ .
\]
For $a=1$ the second summand vanishes, and for $i>k$ both vanish. Put $\Delta=X-a-q(m_a-a)$. Since $m_a\le K$, one has $(-\Delta)_+=q(m_a-B_\ell a)_+$, including when $X=K<p_\ell a$. By (1) the last term of (5) is at least $\rho(-\Delta)_+$, also for $a=1$ by the choice of $m_1$. Thus the remaining contribution after moving $C_a(i)U_a$ to the right is at least $\rho\Delta_+$. Convexity gives
\[
 (X-i)_+\le q(m_a-i)_++(1-q)(a-i)_++\Delta_+ .
\]
This proves (5) at every knot.

On each interval between successive knots, beginning at $x=a$, the right side minus the left in (5) is concave for either formula $X=x$ or $X=K$. Indeed $\phi(x/t)$ is concave for $x\ge a\ge t$, the score at $a$ is affine there, and the negative benchmark term is concave. If $K$ lies inside the interval, the inequality remains true at the right endpoint when extending $X=x$ to that endpoint, since $\rho(X-a)-(X-i)_+$ increases for $X\ge a$. This proves it through $K$ by concavity, and the constant-$X$ formula then covers the rest. Interpolation uses real cutoffs only on $x\ge a$.

Finally let $i_a$ be the benchmark position of the row chosen at $a$, and $L_t=\sum_{a\ge t}W_{i_a t}$ over all rows still available. Each comparison score at $t$ is bounded by $H_t$. In the total weight through $T$, a row removed at $a\le T$ with $i=i_a\le k$ saves $(V_T-\max\{V_a,i\})_+$ relative to $\sum_{i=1}^k(V_T-i)_+$. This saving plus $C_a(i)$ is at least $\rho(m_a-a)-(m_a-V_T)_+$. For $i>k$ this bound holds without the saving. Hence (4) gives
\[
 \sum_{t\le T}L_t+D_{T+1}\le \sum_{a\le T}C_a(i_a).
\]
Multiply by $H_T-H_{T+1}$ with $H_{k+1}=0$, and sum. The result cancels the comparisons in the sum of (5), since the row chosen at $a$ was available at $a-1$ so $U_{a-1}-U_a\le H_{a-1}-H_a$. This proves sufficiency.

## 2. Explicit comparison weights

Let
\[
 j=1/r=5/16,\quad B=B_1=1316/475,\quad h=1/B,\quad
 s=1.78,\quad b=0.51,\quad c=0.254 .
\]
Set $m_a=\min(K,\widehat m_a)$, where $\widehat m_a=ra$ for $a\ge10$ and the first nine values are
\[
 2.770,\ 5.929,\ 9.092,\ 12.339,\ 15.516,\ 18.736,\ 21.995,\ 25.294,\ 28.648 .
\]
Let $f$ interpolate linearly through
\[
 (0,0),\quad(j,sj),\quad(h,0.766),\quad (0.40,0.836),\quad
 (0.44,0.901),\quad (0.48,0.961),\quad (b,1).
\]
On $[b,1]$ put $f(y)=1+\frac{\rho}{2}((1-b)^2-(1-y)^2)$. For $t\ge1$ put $y_t=(t+1/2)/K$ and
\[
 V_t=\max\{3,K f(y_t)+\delta(y_t)\},\qquad
 \delta(y)=\begin{cases}0.04& y<j,\\0.14& y\ge j.\end{cases}                \tag{6}
\]
Take $V_0=0$. The ratio $g(y)=f(y)/y$ is constant through $j$, increases to $h$ and then decreases. This follows from successive knot ratios and $y f'(y)<f(y)$ from $b$ onward. In particular $g\ge s$ through $0.6$.

Monotonicity of $V$ follows immediately. For $a\ge2$ and $d=\lfloor 3a/5\rfloor$ we have $y_d\le0.6$. When $d=1$ one has $a\le3$, and for $d\ge2$,
\[
 a\le(5d+4)/3 \le s(d+1/2)+0.04
\]
except possibly $d=2,3$, where $a\le4,6$ respectively and the result holds directly. This proves (2).

All sums in (3) and (4) for $3\le K<70$ are finite rational checks. The [verification script](four_check.py) evaluates them directly. For (3) the minimum surplus exceeds $0.0308$, attained at $K=x=8$. For (4) it equals $9/2600$, attained for example at $K=10,T=2$. Assume henceforth that $K\ge70$.

## 3. The prefix budget

Let $\lambda_\ell=\sum_{i\ge\ell}w_i/N$ denote the slope of $\phi$ on $(p_{\ell-1},p_\ell)$ with $p_0=1$. The key design inequalities are
\[
 \frac{q_\ell(r-B_\ell)}{p_\ell\lambda_{\ell+1}}\le c\qquad(\ell=1,2,3).   \tag{7}
\]
The three ratios are $391/1550,1219/4800,857/3375$ respectively. The relation $p_\ell a/(a-1)\le p_{\ell+1}$ holds simultaneously for $a\ge10$. Thus the denominator in (1) equals $p_\ell\lambda_{\ell+1}/(a-1)$ at such steps. Define
\[
 M(y)=\min(ry,1),\qquad
 J(y)=\rho c\,y\min\left(y,\frac{(1-By)_+}{r-B}\right).
\]
For $T\ge9$ and $y=(T+1/2)/K$, (7) gives $D_{T+1}\le K^2 J(y)$. Indeed, with $a=T+1$, each candidate charge is bounded by
\[
 \rho c\, T\min\left(a,\frac{(K-B_\ell a)_+}{r-B_\ell}\right).
\]
For $y\le j$ use $T(T+1)\le (T+1/2)^2$. For $y\ge j$ use $T\le Ky\le a$ and the fact that $(1-uy)_+/(r-u)$ decreases weakly with $u<r$ when $ry\ge1$.

For $v=f(y)$ we claim
\[
 \int_0^1 (v-i)_+\,di+\int_0^y(M(u)-v)_+\,du+J(y)
 \le \rho\int_0^y(M(u)-u)\,du.                                            \tag{8}
\]
Until $b$ we have $v\le M(y)$, so the surplus is
\[
 G(y,v)=(\rho-1)\int_0^y M(u)\,du-\rho y^2/2+yv-(1+j)v^2/2-J(y).
\]
On $[0,j]$ this is a constant times $y^2$. On $[j,h]$ its second derivative along the segment of slope $P=(0.766-sj)/(h-j)$ equals
\[
 -\rho+2P-(1+j)P^2+2\rho c B/(r-B)<-10 .
\]
On $[h,b]$ the joint quadratic in $y,v$ is concave since $\rho(1+j)>1$ and $J=0$. It suffices to evaluate the six nonzero knots, where $10^6 G$ rounded down gives $413,724,437,583,706,3325$ respectively. From $b$ onward $v\ge1$, and the surplus remains $0.003325$. This proves (8).

For $T\ge12$ multiply (8) by $K^2$. Put $v_0=Kf(y)$ and $V=V_T=v_0+\delta(y)$. Increasing the benchmark argument from $v_0$ to $V$ costs at most $\delta(y)\min(V,K)$ and decreases the other cost. The elementary arithmetic progression estimate
\[
 \int_0^K(V-i)_+\,di-\sum_{i=1}^{K-1}(V-i)_+
 \ge \tfrac12\min(V,K)-\tfrac18
\]
follows by writing $V=\lfloor V\rfloor+\eta$ for $V\le K$ and using $\eta(1-\eta)\le1/4$, and is immediate for $V>K$.

Let $m(t)=\min(rt,K)$. The function $\rho(m(t)-t)-(m(t)-V)_+$ is concave as the minimum of two concave functions. Its sum over $1,\ldots,T$ dominates its integral from $1/2$ to $T+1/2$ by midpoint concavity. The omitted half-cell costs at most $\rho(r-1)/8$. Replacing $m(a)$ by $m_a$ loses at most $\rho\sum_{a=1}^9(ra-\widehat m_a)=3.681\rho$. Including $1/8$, the total error is at most $9.026$. The saving $(0.5-\delta(y))\min(V,K)$ covers this error since for $y<j$ it is at least $0.46s(12+1/2)>10$, and for $y\ge j$ at least $0.36sj\cdot70>14$. This proves (4) for $T\ge12$.

For $1\le T\le11$, $K\ge70$ makes $y<j$ and all caps through $T+1$ independent of $K$. Substitute $V_T=\max(3,s(T+1/2)+0.04)$ in (4) and sum the first cost through $\lfloor V_T\rfloor$. The minimum of the eleven surpluses is $9/2600$ at $T=2$.

## 4. Mass of the comparisons

Write $w_0=f'$ on the open pieces, using right limits and extending by zero after 1. Define, for $0<z\le1$,
\[
 I(z)=\int_0^1 w_0(zu)\phi(1/u)\,du
     =\sum_{\ell=1}^4\lambda_\ell\int_{z/p_\ell}^{z/p_{\ell-1}} f(y)y^{-2}\,dy.
\]
The equality is integration by parts with $\phi(1/u)=1$ near zero. In particular
\[
 zI'(z)=\lambda_1g(z)-\sum_{\ell=1}^4(w_\ell/N)g(z/p_\ell).
\]
If $g(z)\ge s$, then $g(y)\ge s$ throughout $(0,z]$, so $I(z)\ge I(j)$. Otherwise $g$ remains below $s$ from $z$ onward, and $g(u/p_\ell)\ge s$ for $z\le u\le1$ since $1/p_1<0.6$. Hence $I$ decreases there. Consequently
\[
 I(z)\ge\min(I(j),I(1))>1.002 .
\]
To verify the strict inequality, split each integral at the knots of $f$. For $f(y)=A+Ly+Dy^2$ on $[\alpha,\beta]$ the result is $A(1/\alpha-1/\beta)+L\log(\beta/\alpha)+D(\beta-\alpha)$ with $L\ge0$. Substitute the lower sum $2\sum_{d=0}^{12} \xi^{2d+1}/(2d+1)$ for the logarithm, where $\xi=(\beta-\alpha)/(\beta+\alpha)$. The geometric series proves this bound. The rational lower bounds exceed $1.00835$ and $1.00211$, respectively.

For integer $42\le x\le K$, write $U(t)=\phi(x/t)$ with $U(0)=1$, and $Z_0=0$, $Z_t=Kf((t+1/2)/K)$ for $1\le t\le k$. We claim
\[
 \sum_{t=1}^k(Z_t-Z_{t-1})U(t)\ge x I(x/K)-5.1/x.                       \tag{9}
\]
The sum rounds $U$ to its value at the nearest integer in the integral of $w_0(t/K)U(t)$ from 0 to $K$. The initial half-cell is included at $t=1$, which is exact there. The last half-cell has rounded value zero, including when $x=K$.

On a unit cell centered at $t$ split the weight into $w_0(t/K)$ and its variation from this value. For the constant part, the loss is at most $P/8$ times the positive variation of $U'$ inside that cell. Indeed the unweighted loss equals the integral of $U'(t+a)-U'(t-a)$ against $1/2-a$ over $0<a<1/2$. The total positive variation is $J_0/x$, where $J_0=\sum_\ell w_\ell p_\ell^2/N$, since the derivative starts and ends at zero and has downward jumps of $w_\ell p_\ell^2/(Nx)$ at $x/p_\ell$ only. Elsewhere the derivative is nondecreasing between knots.

For the other part, $U$ is Lipschitz with constant $M_0/x$ where $M_0=\max_\ell\lambda_\ell p_\ell^2$. Bound the change of weight on each half-cell by its variation there, and integrate the distance to the center, giving $1/8$. These variations sum to at most $2P-s$ since the weight rises from $s$ to $P$ and then decreases to zero. The total error is at most
\[
 \frac{P J_0+(2P-s)M_0}{8x}<5.1/x .
\]
This proves (9).

Summation by parts shows that replacing $Z$ by $V$ increases the left side by $\sum_{t=1}^k(V_t-Z_t)(U(t)-U(t+1))\ge0.04$, since the coefficients are nonnegative and sum to one. Now $0.002x+0.04\ge5.1/x$ for $x\ge42$. For $3\le x\le41$, it suffices to use $\max(3,s(t+1/2)+0.04)$ for $1\le t<x$ by the same summation by parts, since all required arguments satisfy $(t+1/2)/K\le40.5/70<0.6$. The 39 rational sums have minimum surplus $39173/504600$ at $x=7$. This proves (3) and the theorem.

Run [four_check.py](four_check.py) with Python 3 to verify all finite sums, scalar inequalities, and rational logarithm bounds.
