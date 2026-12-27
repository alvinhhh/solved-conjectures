# A deterministic 23/10 bound for cumulative incremental selection

**Theorem.** Let $S$ be a nonnegative $n\times n$ matrix with weakly decreasing rows. At step $t$ choose an unused row maximizing **three times the sum over the next $7t/5$ entries plus seven times the sum over the next $11t/5$ entries**, both starting at $t$ and using fractional final entries. The resulting permutation $\pi$, computable in $O(n^2)$ arithmetic operations, satisfies
\[
 F_k(\sigma)\le\tfrac{23}{10}F_k(\pi),\qquad
 F_k(\pi)=\sum_{t=1}^k\sum_{j=t}^k S_{\pi(t)}(j)
\]
for every $1\le k\le n$ and every permutation $\sigma$.

Born, Disser, Stahlberg and Thelen, [Cumulative Incremental Maximization of Decreasing Sequences, §§1.1 and 2](https://arxiv.org/pdf/2612.24552v1#page=2), prove a factor 7 for Scaling and ask to narrow the interval $(8/5,7]$. The [24 December proof of $10/3$](https://github.com/alvinhhh/solved-conjectures/blob/main/results/cumulative-selection/PROOF.md) already uses a comparison of prefix sums for the uniform window $[t,3t-1]$. A [shorter argument](SINGLE.md) gives that same rule a factor $12/5$.

The two window lengths matter. [Every predetermined single-window schedule](BARRIER.md), even with irregular lengths depending on the matrix size, has worst-case ratio greater than $2.312$. The proof below credits comparisons that disappear once a row has been chosen. It also compares a chosen row with the winner at an earlier step to pay for the change in slope of its score. The optimal ratio remains open.

## 1. Algorithm

Use the constants
\[
 \rho=23/10,\quad p=12/5,\quad r=16/5,\quad q=5/7,\qquad
 \lambda=q/(p-1)=25/49,\qquad \mu=(1-q)/(r-p)=5/14 .
\]
Extend rows by zeros. For a row write $G_t(L)$ for its sum starting at $t$ over length $L$, giving the first $\lfloor L\rfloor$ entries weight one and the next entry weight $L-\lfloor L\rfloor$. At step $t$ choose an unused row maximizing
\[
 U_t=\frac{(\lambda-\mu)G_t((p-1)t)+\mu G_t((r-1)t)}{t}.
\]
Multiplication by $98t/5$ gives the integer coefficients 3 and 7 in the theorem. Ties are arbitrary. Row prefix sums give the stated time bound. In the normalized score the coefficients are nonnegative and sum to one across the entries of the zero-extended row. Consider the unit row equal to one in columns $j<x$ and zero afterwards, with $x$ an integer. Its score is $u_x(t)=\phi(x/t)$ where
\[
 \phi(y)=\max\{0,\min\{\lambda(y-1),q+\mu(y-p),1\}\}.
\]
In particular $\phi(p)=q$, $\phi(r)=1$, and $\phi(2)>1/2$. At horizon one each score lies between $\phi(2)$ times the first entry and the first entry itself, giving factor at most 2.

Write $H_t$ for the winning score. It is nonnegative and nonincreasing. Indeed $u_x(t)$ decreases weakly in $t$, every decreasing row is a nonnegative combination of unit rows by successive differences, and the available set shrinks.

## 2. A cumulative certificate

Fix $K=k+1\ge3$ and a benchmark permutation $\sigma$. The following numbers are for the analysis only. The algorithm never uses $K$. For $1\le a\le k$ put
\[
 m_a=\min(ra,K),\quad d_a=\lfloor 3a/4\rfloor,\quad
 B=1+(p-1)/q=74/25,\quad e=69/100,
\]
\[
 b_a=\rho(m_a-Ba)_+,\qquad E_a=\min(e,b_a),\qquad
 D_a=\frac q{1-q}(b_a-E_a).
\]
To see the reason for these choices, consider a unit row selected at $a$, formally extending its score and reward formulas to real cutoffs. At cutoff $ra$ its score is one and it earns $m_a-a$. At cutoff $pa$ its score is $q$ and it earns $\min(pa,K)-a$. The shortfall in scaling this reward comparison by $\rho$ is
\[
 \rho\big(q(m_a-a)-(\min(pa,K)-a)\big)_+=q b_a.
\]
The term $E_a$ covers $qE_a$ of this shortfall at step $a$. For $a\ge2$, step $d_a$ is early enough that the same row has score one at cutoff $pa$, so a comparison there gives a further $(1-q)D_a$. Their sum $qE_a+(1-q)D_a$ is exactly $q b_a$. For $a=1$ we have $D_1=0$ and omit the comparison at index zero.

It suffices to give nondecreasing $0=V_0\le V_1\le\cdots\le V_k$ with
\[
 V_1\ge3,\qquad V_{d_a}\ge a\quad(2\le a\le k), \tag{1}
\]
\[
 \sum_{t=1}^k(V_t-V_{t-1})u_x(t)\ge x
 \qquad(3\le x\le K,\ x\text{ integral}), \tag{2}
\]
\[
 \sum_{i=1}^k(V_T-i)_+ +\sum_{a\le T}(m_a-V_T)_+
 +\sum_{a\le T}E_a+\sum_{d_a\le T<a}D_a
 \le\rho\sum_{a\le T}(m_a-a)\qquad(1\le T\le k). \tag{3}
\]
Here and below the indices in the budget sums run from 1 to $k$ unless restricted further. The last sum on the left counts a comparison only for prefixes separating its two steps. This is why the full cost of all earlier comparisons need not be added at every prefix.

### One row

For benchmark position $i\le k$ let
\[
 W_{it}=(V_t-i)_+-(V_{t-1}-i)_+ ,
\]
and set $W_{it}=0$ for $i>k$. For a row in greedy position $a\le k$ and benchmark position $i$ put
\[
 C_a(i)=\rho(m_a-a)-(m_a-\max\{V_a,i\})_+-E_a .
\]
For $a>k$ set $C_a(i)=D_a=0$. Omit the last term of (4) whenever $D_a=0$. If the row contributes $P,R$ under $\sigma,\pi$ respectively, we claim
\[
 P+C_a(i)U_a\le\rho R+\sum_{t\le\min(a,k)}W_{it}U_t
                   +D_a(U_{d_a}-U_a). \tag{4}
\]
All quantities are linear in the row for fixed positions. For a row $S_\ell$ the coefficient of the unit row with cutoff $x=m+1$ in its decomposition is $S_\ell(m)-S_\ell(m+1)$ for $1\le m\le n$. It is therefore enough to check (4) on unit rows without changing the positions. For a unit row let $X=\min(x,K)$, so $P=(X-i)_+$, $R=(X-a)_+$. We use these piecewise linear formulas at real breakpoints. Only integral cutoffs occur in the decomposition.

If $a\ge X$, the comparisons alone cover $P$. Indeed $u_x\ge u_X$, and $u_X(t)=0$ for $t\ge X$. If $P>0$ then $i\le k$ and replacing $V_t-V_{t-1}$ by $W_{it}$ in (2) deletes mass at most $i$ with each unit worth at most one. For $X=2$ only $i=1$ matters, and $(V_1-1)\phi(2)\ge1$. At $X=1$ there is nothing to prove. The coefficient term on the left is zero and the last term on the right is nonnegative.

Now let $a\le k$. At $x=ra$, all scores through step $a$ equal one and $X=m_a$. For $i\le k$ the assertion follows from
\[
 (m_a-i)_+\le (V_a-i)_++(m_a-\max\{V_a,i\})_+.
\]
For $i>k$ it is immediate. Larger $x$ also work since $\rho(X-a)-(X-i)_+$ increases in $X\ge a$.

At $x=pa$, the score at $a$ is $q$ and all scores through $d_a$ are one, since $rd_a\le pa$. The comparison sum is therefore at least
\[
 q(V_a-i)_++(1-q)(a-i)_+ \quad (i\le k)
\]
by (1), also for $a=1$ since then $(a-i)_+=0$. Adding $q(m_a-\max\{V_a,i\})_+$ gives at least $q(m_a-i)_++(1-q)(a-i)_+$. For $i>k$ this last lower bound is zero, so it remains valid. Put $\Delta=X-a-q(m_a-a)$. Then $qE_a+(1-q)D_a=q b_a=\rho(-\Delta)_+$, by the definitions and $X=\min(pa,K)$. The remaining inequality follows by convexity of the positive part,
\[
 (X-i)_+\le q(m_a-i)_++(1-q)(a-i)_++\Delta_+ .
\]
Indeed the extra term available on the right of (4), after moving the coefficient to that side, is $\rho\Delta+qE_a+(1-q)D_a=\rho\Delta_+$, which covers $\Delta_+$.

On each of $[a,pa]$ and $[pa,ra]$ the right side of (4) minus the left is concave if $X=x$ throughout, and also if $X=K$ throughout. Every compared score is concave for $x\ge a$, $u_x(a)$ is affine on each interval, and $-(X-i)_+$ is concave. If $K$ splits an interval, extend the $X=x$ formula to its right endpoint. The endpoint inequality remains valid because $\rho(X-a)-(X-i)_+$ increases for $X\ge a$. This proves (4) up to $K$, and then on the remaining piece by the second concavity statement. This completes the row proof.

### Summing the rows

Let $i_a$ be the benchmark position of the row chosen at step $a$ and $L_t=\sum_{a\ge t}W_{i_a t}$, counting all rows still available, including positions $a>k$. Their scores are bounded by $H_t$. Before removing selected rows the cumulative comparison weight through $T$ is $\sum_{i=1}^k (V_T-i)_+$. A row selected at $a\le T$ with $i=i_a\le k$ saves
\[
 (V_T-i)_+-(V_a-i)_+=(V_T-\max\{V_a,i\})_+
\]
in later comparisons through $T$. Adding this saving to $C_a(i)$ gives at least $\rho(m_a-a)-(m_a-V_T)_+-E_a$. For $i>k$ the same bound holds without a saving. Thus (3) implies
\[
 \sum_{t\le T}L_t+\sum_{d_a\le T<a} D_a\le\sum_{a\le T} C_a(i_a).
\]
Multiply by $H_T-H_{T+1}$, taking $H_{k+1}=0$, and sum. This gives
\[
 \sum_t L_tH_t+\sum_a D_a(H_{d_a}-H_a)\le\sum_a C_a(i_a)H_a.
\]
Every row selected at $a$ was available at $d_a$ when $D_a>0$. Consequently all comparison costs in (4) cancel upon summing over rows, proving the theorem from (1)–(3).

## 3. Explicit weights

All terminating decimals below are exact rationals. Put
\[
 s=1.84,\quad A=0.26,\quad j=1/r=5/16,\quad h=1/B=25/74 .
\]
Let $f$ be linear between the successive points
\[
 (0,0),\quad(A,sA),\quad(j,0.668),\quad(0.34,0.736),\quad
 (0.4,0.847),\quad(0.45,0.929),\quad(0.5,1).
\]
On $[1/2,1]$ put $f(y)=1+(\rho/2)(1/4-(1-y)^2)$. For $t\ge1$ set
\[
 v_t=s(t+1/2)+\epsilon_t,
\qquad
 \epsilon_1=0.30,\quad\epsilon_2=0.41,\quad\epsilon_3=-0.33,
\]
and from $t=4$ onward use $\epsilon_t=-0.43,0.02,0.41$ for residues $0,1,2$ modulo three, respectively. Define
\[
 V_0=0,\qquad
 V_t=\begin{cases}
 v_t,&(t+1/2)/K\le A,\\
 K f((t+1/2)/K)+0.1,&(t+1/2)/K>A .
 \end{cases}
\]
The checks for $3\le K<100$ are finite. Explicit evaluation of (1)–(3) gives minimum slacks $1/5880$ in (2) and $9/500$ in (3). The accompanying [exact script](check.py) includes these sums. In detail, for each $K$ form $V,E,D$ above and check successive differences of $V$ and (1). For each integer $x=3,\ldots,K$ sum the two window scores with available length $(x-t)_+$ against the differences of $V$. For each $T=1,\ldots,K-1$ sum the four left terms of (3) directly. The following argument treats $K\ge100$.

The ratio $f(y)/y$ is weakly increasing through $0.34$, then decreasing, by the slopes of the segments and differentiation on the last piece. In particular it is at least $s$ through $0.54$ and at least $1.6$ through $0.75$. The $V_t$ are nondecreasing. On the early piece the oscillation of $\epsilon_t$ is less than $s$. At the transition $f(y)\ge sy$ for the first later position, and $s+0.1-0.41>0$. Also $V_1=3.06$. For $d=d_a\ge1$ we have $a\le 4d/3+1$ and $(d+1/2)/K\le 3/4$. For $d=1$ use $V_1=3.06$. For $d\ge2$ either formula gives $V_d\ge 1.6(d+1/2)\ge a$, proving (1).

## 4. Proof of the cumulative budget (3)

### Early positions

Suppose $(T+1/2)/K\le A$, so $V_T=v_T$ and $m_a=ra$ through $T$. The sum of $E_a$ there is $eT-0.138$. The crossing term $\sum_{d_a\le T<a}D_a$ is at most
\[
 \sum_{a=T+1}^{N}1.38(a-5/4),\qquad N=\lfloor4T/3\rfloor+1,
\]
since $d_a\le T$ implies $a<4(T+1)/3$, and $D_a\le 1.38(a-5/4)$ for $a\ge2$. For $1\le T\le7$ these substitutions in (3) give slack at least $9/500$ by direct summation. For larger $T$ the first two sums on the left of (3) have combined upper bound
\[
 (v_T-1/2)^2/2+\tfrac r2(T-v_T/r+1/2)^2 .
\]
Indeed $v_T\le rT$. The first sum is at most the sum over all positive $i$ and the second is $r\sum_{a=1}^T(a-v_T/r)_+$. Summing each truncated arithmetic progression gives the bounds by $\eta(1-\eta)\le1/4$ for the fractional part $\eta$. Thus it suffices that
\[
 \tfrac{\rho(r-1)}2 T(T+1)-eT+0.138
 -0.69(N-T)(N+T-3/2)
 -(v_T-1/2)^2/2-\tfrac r2(T-v_T/r+1/2)^2\ge0 .
\]
This is quadratic on each residue class. At $T=8,9,10$ its values are positive, as are the forward differences with step three and the constant second differences. This proves the early case.

### Later positions

Let $M(u)=\min(ru,1)$ and
\[
 D(u)=\frac{\rho q}{1-q}(M(u)-Bu)_+ .
\]
This triangular function has slopes $1.38,-17.02,0$ with breaks $j,h$. For $A\le y\le1$ and $v=f(y)$ the following inequality has a uniform surplus,
\[
 \int_0^1(v-i)_+\,di+\int_0^y(M(u)-v)_+\,du
 +\int_y^1 D(u)\,du+0.0006
 \le\rho\int_0^y(M(u)-u)\,du . \tag{5}
\]
For $y\le1/2$ one has $v\le\min(ry,1)$. The surplus before subtracting $0.0006$ is
\[
 G(y)=(\rho-1)\int_0^y M(u)\,du-\rho y^2/2+yv-(1+j)v^2/2-\int_y^1D(u)\,du .
\]
On $[A,j]$ this is concave, since with $P=(0.668-sA)/(j-A)$ its second derivative is
$(\rho-1)r-\rho+1.38+2P-(1+j)P^2<0$. On $[j,1/2]$ the integral of $M$ is $y-j/2$. The quadratic part in $(y,v)$ is concave since $\rho(1+j)>1$, and $-\int_y^1D$ is concave there. Hence it suffices to evaluate $G$ at the six nonzero knots. The values in order are
\[
 \frac{20083667}{1850000000},\quad\frac{376613}{296000000},\quad
 \frac{687}{10^6},\quad\frac{28011}{32000000},\quad
 \frac{21739}{32000000},\quad\frac1{320}.
\]
From $1/2$ onward $v\ge1$, so only the first integral on the left survives and the surplus remains $1/320$. This proves (5).

Now put $b=T+1/2$, $y=b/K>A$, $v_0=K f(y)$ and $V=V_T=v_0+0.1$. Scale (5) by $K^2$. The benchmark integral becomes $\int_0^K(v_0-i)_+\,di$. Raising $v_0$ to $V$ increases it by at most $0.1\min(V,K)$, and only reduces the second cost. Moreover
\[
 \int_0^K(V-i)_+\,di-\sum_{i=1}^{K-1}(V-i)_+
 \ge\tfrac12\min(V,K)-\tfrac18
\]
by summing the progression. Reserving the $1/8$ error for the constant surplus in (5), the saving $0.4\min(V,K)$ covers $\sum_{a\le T}E_a\le e\min(T,hK)$, since $f(y)\ge sy$ through $1/2$, $0.4s>e$, and $0.4>eh$.

Writing $m(t)=\min(rt,K)$, the integrand $\rho(m(t)-t)-(m(t)-V)_+$ is concave as the minimum of two concave functions. Midpoint sums on the unit cells centered at $1,\ldots,T$ dominate its integral from $1/2$ to $b$. The omitted initial half-cell costs at most $\rho(r-1)/8$. Finally
\[
 \sum_{d_a\le T<a}D_a\le\sum_{a=T+1}^k K D(a/K)
 \le \int_b^K K D(t/K)\,dt+2.3 .
\]
For the last inequality, a midpoint sum is exact on a linear piece and underestimates the integral at the convex bend. The downward slope jump at $Kj$ costs at most $(1.38+17.02)/8$ on its cell, by integrating the two lines there. This bound also follows by writing the function as a linear term plus two signed positive parts. The surplus $0.0006 K^2$ covers $1/8+\rho(r-1)/8+2.3$ for $K\ge100$. This proves (3).

## 5. Proof of the mass bound (2)

Write $w=f'$ on the open pieces, taking right limits at breaks and extending by zero after 1. For $0<z\le1$ put
\[
 I(z)=\int_0^1 w(zu)\phi(1/u)\,du .
\]
Use the limiting score one at zero. With $g(y)=f(y)/y$, integration by parts gives
\[
 I(z)=\mu\int_{z/r}^{z/p} f(y)y^{-2}\,dy
       +\lambda\int_{z/p}^z f(y)y^{-2}\,dy ,
\quad
 zI'(z)=\lambda g(z)-(\lambda-\mu)g(z/p)-\mu g(z/r).
\]
If $g(z)\ge s$ then $g(y)\ge s$ throughout $0<y\le z$ by the shape of $g$. The integral formula gives $I(z)\ge I(A)$ since $f(y)=sy$ up to $A$. If $g(z)<s$, then $I$ decreases from $z$ onward, since both smaller arguments of $g$ stay below $1/2$ where $g\ge s$, and $g$ itself continues decreasing. In particular
\[
 I(z)>1.01\quad(0<z\le0.85),\qquad
 I(z)>1.0008\quad(0.85\le z\le1).
\]
Here the three evaluations used are $I(A)>1.0109$, $I(0.85)>1.0554$, and $I(1)>1.00087$. For an exact check, split the first defining integral at $j,1/p$ and each knot divided by $z$ lying in $(0,1)$. On each piece integrate
\[
 \int_l^b (L-Ru)(C/u-D)\,du
 =LC\log(b/l)-(LD+RC)(b-l)+RD(b^2-l^2)/2 .
\]
Omit the logarithm for $C=0$. Otherwise replace it by the lower sum $2\sum_{a=0}^8 \eta^{2a+1}/(2a+1)$ with $\eta=(b-l)/(b+l)$, from the geometric series. The resulting rational bounds suffice.

For integral $4\le x\le K$, take $U(t)=u_x(t)$, extended by one at zero. Put $Z_0=0$ and $Z_t=K f((t+1/2)/K)$ for $t\ge1$ through $k$. Rounding $U$ to its value at the nearest integer in the integral of $w(t/K)U(t)$ yields
\[
 \sum_{t=1}^k (Z_t-Z_{t-1})U(t)\ge x I(x/K)-5/x . \tag{6}
\]
Indeed $U(1)=1$, the initial half-cell is exact, and $U(t)=0$ for $t\ge x$. The sum includes all nonzero rounded terms, including when $x=K$ since the cell at $K$ has rounded value zero. To see the error bound, on a unit cell centered at $t$ split the weight at $v$ into $w(t/K)$ and $w(v/K)-w(t/K)$. For the constant part the integral loss is at most $P/8$ times the positive variation of $U'$ in the cell interior, where $P$ is the largest slope of $f$ as above. This follows by integrating $U'(t+a)-U'(t-a)$ against $1/2-a$ over $0<a<1/2$. The total positive variation is $[\mu r^2+(\lambda-\mu)p^2]/x$, since the only downward jumps occur at $x/r$ and $x/p$ and the derivative starts and ends at zero.

For the other part, bound the absolute weight difference by the variation on the corresponding half-cell, and use
\[
 |U(v)-U(t)|\le\max(\mu r^2,\lambda p^2)|v-t|/x .
\]
The integral of $|v-t|$ on each half-cell is $1/8$. The variations of the weight sum to at most $2P-s$, since it starts at $s$, rises to $P$ and then decreases to zero. The total loss on both parts is at most
\[
 \frac{P[\mu r^2+(\lambda-\mu)p^2]+(2P-s)\max(\mu r^2,\lambda p^2)}{8x}<\frac5x,
\]
proving (6).

By summation by parts, replacing $Z$ by $V$ in (6) changes the sum by
$\sum_{t=1}^{k}(V_t-Z_t)(U(t)-U(t+1))$. The coefficients are nonnegative and sum to one. If $x\ge55$ and $x/K\le0.85$, the change is at least $-0.43$, covered by $0.01x-5/x$. If $x/K>0.85$, every nonzero coefficient has $t+1>x/r$ and hence $(t+1/2)/K>0.85/r-1/(2K)>A$. The change is then $0.1$, which covers $5/x$ as $K\ge100$.

For $3\le x\le54$ it suffices to use $v_t$ for $t\le25$ and $s(t+1/2)-0.43$ for $26\le t<x$ as lower bounds on $V_t$. Indeed the first positions lie in the early formula and all needed arguments of $f$ are at most $0.54$. These lower bounds can be substituted by the same summation by parts. The 52 finite rational sums give minimum surplus $1927/51450$ at $x=8$. This proves (2) and the theorem.

## Verification

Run [check.py](check.py) with Python 3 for the exact scalar estimates and finite position and horizon checks. The separate [row and permutation tests](test_rows.py) check the proof directly on unit rows and possible overlaps without appealing to the continuous bounds. They also compare the actual greedy algorithm, with every possible tie resolution, to the optimal benchmark at every prefix on all 3,304 multisets of decreasing rows of sizes one through four over $\{0,1,2\}$, and 208 additional matrices through size eight. An independent computation using harmonic sums checks every certificate prefix for $3\le K\le128$ and selected larger sizes through $K=1024$. The large-size argument is analytic.
