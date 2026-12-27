# A deterministic factor 87/40 for cumulative incremental selection

**Theorem.** For every nonnegative $n\times n$ matrix $S$ with weakly decreasing rows, a deterministic algorithm using $O(n^2)$ arithmetic operations produces a permutation $\pi$ satisfying
\[
  F_k(\sigma)\le \tfrac{87}{40}F_k(\pi),\qquad
  F_k(\pi)=\sum_{a=1}^k\sum_{t=a}^k S_{\pi(a)}(t)
\]
simultaneously for every permutation $\sigma$ and $1\le k\le n$.

Julian Born, Yann Disser, Maximilian J. Stahlberg and Linda Thelen ask in [§1.1 of Cumulative Incremental Maximization of Decreasing Sequences](https://arxiv.org/pdf/2612.24552v1#page=2) to narrow the gap $(8/5,7]$ for decreasing rows. This improves the [twelve-window bound of 11/5](../mixture/PROOF.md). The sharp ratio remains open.

The change in the comparison argument is to **stop paying for different benchmark positions at different times**. Late positions lose less than the nominal value of the comparisons discarded at the start. The difference pays for discarding a tail as well. The saved budget increases payments to the earlier positions. A pointwise score inequality also removes the need for separate estimates of partial comparisons.

## 1. Rule and certificate

All decimals are exact. Let $\rho=2.175$, $p_0=1$, and take the following twelve knots and integer coefficients.
\[
\begin{array}{c|rrrrrr}
100p_i&150&200&225&245&262&276\\
w_i^*&11978&1480&1879&2518&3216&3724\\
100p_i&288&299&309&318&327&335\\
w_i^*&4210&4868&5451&5913&6958&7271
\end{array}
\]
At step $t$ choose any unused row maximizing the weighted sum, with coefficients $w_i^*$, of the row sums starting at column $t$ over lengths $(p_i-1)t$. Use a fractional last entry, extend by zeros, and break ties by index for determinism. Prefix sums give the claimed complexity.

Normalize by dividing by $Nt$, where $N=\sum_i w_i^*(p_i-1)=99999.57$. Put $w_i=w_i^*/N$. On a unit row equal to one for columns strictly before cutoff $x$ and zero thereafter the normalized score is
\[
 u_x(t)=\phi(x/t),\qquad
 \phi(z)=\sum_i w_i(\min(z,p_i)-1)_+ .
\]
Every row is a nonnegative linear combination of unit rows, with coefficient $S(d)-S(d+1)$ at $x=d+1$ for $1\le d\le n$. Thus scores of a given row are nonincreasing in time, as are the winning scores $H_t$. The first horizon follows since $\phi(2)>1/2$ and the score lies between $\phi(2)$ times the first entry and the first entry.

Put $r=p_{12}$, $q_i=\phi(p_i)$, $\lambda_i=\sum_{l\ge i}w_l$ and $B_i=1+(p_i-1)/q_i$ for $1\le i<12$, with $B=B_1$. The $B_i$ increase and are less than $r$. For every interior knot and $c=.279$ we have
\[
 q_i(r-B_i)\le c p_i\lambda_{i+1},\qquad
 \phi(p_i z)\ge q_i+(1-q_i)\phi(z)\quad(z\ge1).                 \tag{1}
\]
For the second inequality it suffices to test $z=p_0,\ldots,p_{12}$ since the left side is concave and the right side piecewise affine there. Both sides equal one thereafter.

Fix $K=k+1\ge3$. Take caps $a\le m_a\le\min(ra,K)$, $m_1\le B$, and put $D_1=D_{k+1}=0$ and
\[
 D_a=\rho\max_{1\le l<12}\frac{q_l(m_a-B_l a)_+}
             {\phi(p_l a/(a-1))-q_l}\quad(2\le a\le k).
\]
The denominators are positive. Take nondecreasing $V_t$ from $V_0=0$ and ceilings $Z_i\ge K$ (possibly infinite), and write
\[
 A_i(t)=(\min(V_t,Z_i)-i)_+,\qquad W_{it}=A_i(t)-A_i(t-1)
\]
for $i\le k$, setting both to zero for $i>k$. It suffices that
\[
 \sum_{t=1}^k W_{it}u_x(t)\ge x-i
 \qquad (1\le i<x\le K,\ x\text{ integral}),                       \tag{2}
\]
\[
 \sum_{i=1}^k A_i(T)+\sum_{a\le T}(m_a-V_T)_+ +D_{T+1}
 \le \rho\sum_{a\le T}(m_a-a)\qquad(1\le T\le k).                  \tag{3}
\]

**Proof of sufficiency.** Consider a row at greedy position $a$ and benchmark position $i$. Write $U_t$ for its normalized score, $P,R$ for its benchmark and greedy rewards, and $C_a=\rho(m_a-a)-(m_a-i-A_i(a))_+$ for $a\le k$. Set $C_a=D_a=0$ for $a>k$. We claim
\[
 P+C_aU_a\le \rho R+\sum_{t\le\min(a,k)} W_{it}U_t
                    +D_a(U_{a-1}-U_a),                             \tag{4}
\]
omitting the last term for $a=1$.

By linearity take a unit row, $X=\min(x,K)$, so $P=(X-i)_+$ and $R=(X-a)_+$. For integral cutoffs with $a\ge X$ the benchmark reward is zero if $i\ge X$. Otherwise use (2) at $X$ since $u_X$ vanishes from $X$ onward and $u_x\ge u_X$. The left coefficient term is zero. This also handles $a>k$. For $a\le k$ allow real cutoffs $x\ge a$ for interpolation. At $x=p_l a$ with $1\le l<12$, (1) and (2) at cutoff $a$ give
\[
 \sum_{t\le a}W_{it}u_x(t)\ge q_l A_i(a)+(1-q_l)(a-i)_+.
\]
If $i\ge a$ only nonnegativity of the second contribution is needed. Adding $q_l(m_a-i-A_i(a))_+$ covers $q_l(m_a-i)_++(1-q_l)(a-i)_+$. Put $d=X-a-q_l(m_a-a)$. Then $(-d)_+=q_l(m_a-B_l a)_+$ since $m_a\le K$. The last term of (4) covers $\rho(-d)_+$, also at $a=1$ by the cap there. After moving the coefficient term to the right, the remaining $\rho d_+$ suffices by convexity and the unit Lipschitz bound of the positive part.
\[
 (X-i)_+\le q_l(m_a-i)_++(1-q_l)(a-i)_++d_+.
\]
At $x\ge ra$ all scores through $a$ equal one and the same argument works with $q_l=1$ and $d=X-m_a\ge0$.

Between consecutive knots starting at $x=a$, the right side minus the left of (4) is concave separately with $X=x$ or $X=K$ fixed as the formula, since the current score is affine there and all earlier scores are concave. On an interval straddling $K$, extending $X=x$ to the right endpoint preserves its inequality because $\rho(X-a)-(X-i)_+$ increases for $X\ge a$. Concavity now proves the inequality through $K$ and then with the constant formula to the right.

Let $i_a$ denote the benchmark position of the row chosen at $a$ and $L_t=\sum_{a\ge t}W_{i_a t}$ over all still available rows. In the cumulative weight through $T$, each row removed at $a\le T$ saves $A_{i_a}(T)-A_{i_a}(a)$ relative to $\sum_i A_i(T)$. Adding this saving to $C_a$ gives at least $\rho(m_a-a)-(m_a-i_a-A_{i_a}(T))_+\ge\rho(m_a-a)-(m_a-V_T)_+$ since $Z_i\ge K$. Thus (3) implies
\[
 \sum_{t\le T}L_t+D_{T+1}\le\sum_{a\le T}C_a .
\]
Multiply by $H_T-H_{T+1}$ with $H_{k+1}=0$ and sum. Each compared score is at most $H_t$, and for the row selected at $2\le a\le k$ the difference $U_{a-1}-U_a$ is at most $H_{a-1}-H_a$. In detail, the weighted sum yields
\[
 \sum_{t\le k} L_t H_t+\sum_{a=2}^k D_a(H_{a-1}-H_a)
 \le\sum_{a\le k} C_a H_a .
\]
This cancels the comparison costs in the sum of (4), proving sufficiency.

## 2. Caps and comparison mass

Set $s=1.776$, $\epsilon=.04$, $j=1/r$, $h=1/B$ and $b=.509$. Put $v_0=0$, $v_t=\max(3,s(t+1/2)+\epsilon)$ for $t\ge1$. Brackets round down to the grid $10^{-6}\mathbb Z$. Take $\widehat m_1=[B]$. For $t=1,\ldots,68$ compute
\[
 Q_t=\rho\sum_{a\le t}(\widehat m_a-a)-\sum_{i\ge1}(v_t-i)_+
                 -\sum_{a\le t}(\widehat m_a-v_t)_+ ,
\]
\[
 \widehat m_{t+1}=\left[\min\left(r(t+1),\min_{1\le l<12}
  \left(B_l(t+1)+\frac{Q_t(\phi(p_l(t+1)/t)-q_l)}{\rho q_l}\right)\right)\right].
\]
From $a=70$ on take $\widehat m_a=ra$, and set $m_a=\min(K,\widehat m_a)$. The rational checks give increasing caps in range, $\sum_a(ra-\widehat m_a)=34.145664$, and $Q_t\ge D_{t+1}$ with untruncated caps for $1\le t\le94$. They also give
\[
 \sum_{t<x}(v_t-v_{t-1})u_x(t)-x>.0133\qquad(3\le x\le95).        \tag{5}
\]

For the mass calculation, view each increment of $V$ as an interval of length $V_t-V_{t-1}$ valued at $u_x(t)$. Taking $W_{it}$ deletes the part below $i$ and above $Z_i$. When there are at least $i$ units, the value deleted at the start is at most $i-E(i)$, where $E(i)$ is the integral of $1-u_K(t)$ over the first $i$ units. The value deleted at the end is at most $L(Z_i)$, the integral of $u_K(t)$ over the part above $Z_i$. This follows from $u_x\le u_K$. In particular a total value at least $x$ and $E(i)\ge L(Z_i)$ suffice. For equal ceilings only the smallest position needs the latter check, by monotonicity. These observations apply also to continuous weights.

## 3. Large horizons

Suppose $K\ge320$. Define the continuous comparison function $f$ by linear interpolation up to $b$.
\[
\begin{array}{c|rrrrrrrr}
 y&0&j&.31&.32&.33&.34&.35&.36\\
 f(y)&0&sj&.57609&.61349&.64934&.68395&.71753&.75027\\
 y&h&.40&.42&.44&.46&.48&.50&b\\
 f(y)&.79147&.83784&.87038&.90163&.93169&.96067&.98862&1
\end{array}
\]
For $l=0,\ldots,12$ put
\[
 d_l=.55+.03l,\qquad \alpha_l=.965-.03l.
\]
Let $\alpha(y)=1$ until $d_0$, then $\alpha_l$ from $d_l$ to the next change, including the last value up to 1. Extend $f$ continuously by
\[
 f'(y)=\rho(1-y)/\alpha(y)\qquad(b<y<1)
\]
on the open pieces. Take
\[
 V_t=\max(3,K f((t+1/2)/K)+\epsilon),\quad
 Z_i=K f(d_l)\ \text{for the first }l\text{ with }i>\alpha_l K,
\]
with $V_0=0$ and infinite ceiling if no such $l$ exists.

### Budget

For $1\le T\le94$ the checks for $Q_T$ suffice since $r(T+1)\le K$ and $V_T=v_T<K$. For $T\ge95$ put $y=(T+1/2)/K$, $M(u)=\min(ru,1)$, and
\[
 J(y)=\rho c\,y\min\left(y,\frac{(1-By)_+}{r-B}\right).
\]
Then $D_{T+1}\le K^2J(y)$. Indeed, for $a=T+1\le k$ the inequality $p_l a/T\le p_{l+1}$ makes each denominator exactly $p_l\lambda_{l+1}/T$. By (1) each charge is at most
\[
 \rho c\, T \min\left(a,\frac{(K-B_l a)_+}{r-B_l}\right).
\]
Use $T(T+1)\le (Ky)^2$ for $y\le j$. For $y\ge j$ use $T\le Ky\le a$ and the fact that $(1-uy)_+/(r-u)$ is nonincreasing for $u<r$ there. The final charge is zero by definition.

Write $v=f(y)$ and introduce the comparison cost
\[
 C(y)=\begin{cases}
      v^2/2 & y\le b,\\
      1/2+\int_b^y\alpha(u)f'(u)\,du & y>b.
     \end{cases}
\]
We have
\[
 C(y)+\int_0^y(M(u)-v)_+\,du+J(y)
 \le \rho\int_0^y(M(u)-u)\,du.                                      \tag{6}
\]
Before $b$, $v\le M(y)$, so the surplus is
\[
 (\rho-1)\int_0^y M(u)\,du-\rho y^2/2+yv-(1+j)v^2/2-J(y).
\]
It is proportional to $y^2$ up to $j$. On a segment of slope $P$ between $j$ and $h$ the second derivative is
$-\rho+2P-(1+j)P^2+2\rho cB/(r-B)<0$. From $h$ to $b$ the quadratic is jointly concave in $y,v$ since $\rho(1+j)>1$. Thus the fifteen positive knot checks suffice. The surpluses multiplied by $10^8$ and rounded down are
\[
17281,\ 194,\ 347,\ 311,\ 98,\ 492,\ 210,\ 258,\ 241,\ 193,\ 190,\ 699,\ 73,\ 106,\ 69754 .
\]
Beyond $b$ the second cost and charge vanish, and both sides have derivative $\rho(1-y)$.

For the discrete comparison cost at $V_*=Kv\le K$ the arithmetic progression gives
\[
 \sum_{i=1}^{K-1}(V_*-i)_+\le V_*^2/2-V_*/2+1/8
\]
by bounding the fractional part times its complement by $1/4$. Above $K$ start from $K(K-1)/2$ at $y=b$. In the increment $Kf'(u)\,du$ at most $K\alpha(u)$ positions are still paid because of the ceilings. Raising the argument to $V_T=V_*+\epsilon$ costs at most $\epsilon\min(V_T,K)$. Consequently
\[
 \sum_i A_i(T)\le K^2 C(y)-(.5-\epsilon)\min(V_*,K)+1/8+\epsilon^2.
\]
The function $\rho(\min(rt,K)-t)-(\min(rt,K)-V_*)_+$ is concave as the minimum of two concave functions. Its midpoint sum over $1,\ldots,T$ dominates its integral from $1/2$ to $T+1/2$. The omitted half-cell costs at most $\rho(r-1)/8$. Replacing $\min(ra,K)$ by $m_a$ loses at most $34.145664\rho$ in total, and raising $V_*$ only helps the second cost. These errors and $1/8+\epsilon^2$ total less than 76, covered by $.46\min(V_*,K)\ge .46s\min(95.5,320j)>77$. This proves (3) by (6).

### Continuous comparison mass

Let $g(y)=f(y)/y$ for $y>0$. It is constant at $s$ to $j$, increases to $h$, and then decreases. On the linear pieces this follows from the knot ratios. Beyond $b$, $yf'(y)\le\rho/(4\cdot .605)<1\le f(y)$. For $0<z\le1$ put
\[
 I(z)=\int_0^1 f'(zu)\phi(1/u)\,du
     =\sum_{l=1}^{12}\lambda_l\int_{z/p_l}^{z/p_{l-1}}\frac{f(y)}{y^2}\,dy .
\]
Integration by parts gives the second formula, hence
\[
 zI'(z)=\lambda_1 g(z)-\sum_{l=1}^{12}w_l g(z/p_l).
\]
If $g(z)\ge s$, then $g(y)\ge s$ for all earlier $y$ and the integral formula gives $I(z)\ge I(j)$. Otherwise $g$ decreases from $z$ onward and every earlier value is at least the current one there. Thus $I$ is nonincreasing on $[z,1]$. The endpoint checks give
\[
 I(z)\ge\min(I(j),I(1))>1.00078, \qquad
 I(j)>1.0007874,\quad I(1)>1.0013153.                               \tag{7}
\]

The ceilings cost no part of this surplus. For $a_l=f^{-1}(\alpha_l)$, the thirteen checks of
\[
 \alpha_l-\int_0^{a_l}f'(y)\phi(1/y)\,dy
          -\int_{d_l}^1f'(y)\phi(1/y)\,dy\ge0                          \tag{8}
\]
give margins in millionths rounded down of $2938,3113,2917,2567,2268,2061,2030,1896,1578,1184,785,446,203$. The first difference is the start credit at position $\alpha_l$ and the last integral the tail loss. More explicitly, put $z=x/K$ and restrict the continuous weight to $i/K\le f(y)\le Z_i/K$. Before restriction the integral of $K f'(y)\phi(z/y)$ is $x I(z)$. For a finite ceiling the start credit at $i/K$ is at least that at $\alpha_l$ in (8), and the end loss is at most the one there since $z\le1$. With infinite ceiling the end loss is zero. The restricted integral is therefore at least $x I(z)-i$.

For exact checks split the integrals at all changes of formula. In (7), for $f(y)=A+My+Dy^2$ on $[u,v]$ the integral of $f(y)/y^2$ is $A(1/u-1/v)+M\log(v/u)+D(v-u)$. In (8) the initial part through $j$ is $sj$, and for $\phi(1/y)=e+\lambda/y$ use
\[
 (Me+2D\lambda)(v-u)+M\lambda\log(v/u)+De(v^2-u^2).
\]
All logarithm coefficients are nonnegative. With $\xi=(v-u)/(v+u)$ use the lower sum $2\sum_{d=0}^{12}\xi^{2d+1}/(2d+1)$ and upper error $2\xi^{27}/(27(1-\xi^2))$, by integrating a geometric series.

### Rounding the comparisons

For $3\le x\le95$, all $t<x$ have $(t+1/2)/K<j$, so (5) applies, with no ceiling reached and at most $i$ units removed. For $x=2$, $(V_1-1)\phi(2)>1$. Assume $x\ge96$. First use $K f((t+1/2)/K)$ in place of $V_t$. The increments of the resulting $A_i$ round the restricted integral to the nearest integer in the variable $t=Ky$, evaluating $U(t)=\phi(x/t)$ there. Keep the weight at time zero equal to zero. The initial half-cell goes to 1 with no error because $U=1$ there and at 1. The last half-cell goes to $K$ with value zero. Raising to $V_t$ can only increase cumulative weights, so summation by parts against the nonincreasing $U$ preserves the lower bound.

Here is an explicit error estimate. Put $P=\max f'<4$ on the open pieces, $J_0=\sum_l w_l p_l^2$ and $M_0=\max_l\lambda_l p_l^2$. The total upward jumps of $f'$ after $b$ are
\[
 A=\sum_l\rho(1-d_l)(1/\alpha_l-1/\alpha_{l-1})<.341,\qquad\alpha_{-1}=1.
\]
The slopes after the first rise at $j$ decrease up to $b$, and $f'$ decreases on each tail piece. Thus the variation of the weight $f'(t/K)$ extended by zero and restricted to any interval is at most $2(P+A)$. Restricting replaces the omitted initial and final variations by jumps of at most those variations.

On each unit cell split this restricted weight into its value at the center and the difference from that value, using right limits. For constant weight one the loss on the cell centered at $t$ is
\[
 \int_0^{1/2}(1/2-u)\big(U'(t+u)-U'(t-u)\big)\,du .
\]
This is at most $1/8$ times the positive variation of $U'$ there. Its total positive variation is $J_0/x$ since it starts and ends at zero and its only decreases are downward jumps $w_l p_l^2/x$ at $x/p_l$. For the difference of weights, use the variation on each half-cell and the Lipschitz constant $M_0/x$ of $U$. The distance to the center integrates to $1/8$ on each half-cell. Summing yields a loss at most
\[
 \frac{P J_0+2(P+A)M_0}{8x}<\frac{5.5}{x}<.00078x.
\]
Together with (7) and (8) this proves (2).

## 4. Finite horizons

For $3\le K<320$ the following construction uses the same caps and the same grid as in §2. It works entirely by rational arithmetic. First use no ceilings. For each $1\le T\le k$ find the largest grid value $z_T\in[T,2K]$ satisfying
\[
 \sum_{i=1}^k(z_T-i)_++\sum_{a\le T}(m_a-z_T)_+
 \le \rho\sum_{a\le T}(m_a-a)-D_{T+1}.                              \tag{9}
\]
The left side is nondecreasing for $z_T\ge T$, since the first sum has slope at least $T$ to the right and the second slope at least $-T$. Check the lower endpoint and bisect. Set $F_T=\min_{T\le t\le k}z_t$ and $F_0=0$. This preserves (9) and ensures monotonicity. For efficient evaluation at $z$, put $n_0=\min(k,\lfloor z\rfloor)$, $l=\#\{a\le T:m_a\le z\}$ and $M_t=\sum_{a\le t}m_a$. The left side equals
\[
 n_0 z-n_0(n_0+1)/2+M_T-M_l-(T-l)z .
\]

Redistribute only the part above $K$. At step $t$ put
\[
 e_t=(F_t-\max(F_{t-1},K))_+,\quad
 a_t=\min\big(k,\lceil K\alpha((t+1/2)/K)\rceil\big)
\]
using the value after each change of $\alpha$. For $K<20$ instead use $a_t=k$. Define
\[
 V_t=V_{t-1}+F_t-F_{t-1}-e_t+[k e_t/a_t].
\]
For each $i$ take $Z_i=\max(K,V_{t-1})$ at the first step with $e_t>0$ and $i>a_t$, or infinity if none. Before reaching $K$ the weights are unchanged. Each subsequent increment above $K$ goes only to the first $a_t$ positions, at total cost $a_t[k e_t/a_t]\le k e_t$. The active counts are nonincreasing, so these ceilings implement exactly that rule. Moreover $V_t\ge F_t$ since $e_t$ is itself a grid value. Thus (9) implies (3).

Check $V_1\ge3$, which covers $x=2$. For the remaining cutoffs compute
\[
 S_x=\sum_{t<x}(V_t-V_{t-1})u_x(t)-x,\qquad 3\le x\le K.
\]
Check $S_x\ge0$. This alone suffices for positions with infinite ceiling. For every group with common finite ceiling $Z$, check at its smallest position $i$ that
\[
 E(i)-L(Z)+\min_{\max(3,i+1)\le x\le K}S_x\ge0.
\]
This implies (2) for the whole group by §2. The integer computations use the common denominator $10^6(100N)\operatorname{lcm}(1,\ldots,x)$ for the sums at cutoff $x$. In particular all $50{,}720$ prefix budgets and $3{,}804$ group checks hold. The minimum of the total and group mass margins exceeds $.0133$, with the minimum total margin at $(K,x)=(26,8)$.

This proves (2) and (3) for all horizons, hence the theorem. Run [check.py](check.py) with Python 3.9 or newer for the rational checks. All auxiliary weights, ceilings and caps depend only on the analysis. The selection rule itself has no horizon parameter.

## Additional checks and scope

The [direct checks](audit.py) reconstruct the window scores from the integer table, compute charges from the knot deficits and recover the finite weights by scanning changes of slope in (9). At $K=3,8,19,20,25,26,27,69,319,320,321,401$ they test (2) for every position and cutoff and (3) for every prefix. They also test (4) at all position pairs and distinct integral unit cutoffs for the listed $K\le27$. These tests supplement the proof.

The [continuous allocation result](OPTIMUM.md) gives an exact optimum for the tail comparisons with the pre-$b$ weights fixed. It explains why the comparison rates can rise while fewer positions receive them. It concerns only this comparison problem.
