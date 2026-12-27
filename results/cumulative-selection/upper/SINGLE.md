# A deterministic 12/5 bound for cumulative incremental selection

**Theorem.** Let $S$ be a nonnegative $n\times n$ matrix with weakly decreasing rows. Extend the rows by zeros. At step $t$ select an unused row maximizing its sum over the $2t$ positions $t,\ldots,3t-1$. Break ties arbitrarily. The resulting permutation $\pi$ satisfies, simultaneously for every $1\le k\le n$ and every permutation $\sigma$,
\[
 F_k(\sigma)\le\tfrac{12}{5}F_k(\pi),
 \qquad F_k(\pi)=\sum_{t=1}^k\sum_{j=t}^k S_{\pi(t)}(j).
\]
Row prefix sums give $O(n^2)$ arithmetic cost.

Born, Disser, Stahlberg and Thelen, [Cumulative Incremental Maximization of Decreasing Sequences, §§1.1 and 2](https://arxiv.org/pdf/2612.24552v1#page=2), prove a factor 7 for Scaling and ask to narrow the interval $(8/5,7]$. The [earlier $10/3$ proof](https://github.com/alvinhhh/solved-conjectures/blob/main/results/cumulative-selection/PROOF.md) already compares prefix sums for these $2t$ positions. Here the comparison weights depend on benchmark rank. Greedy averages decrease, so comparisons can be paid for cumulatively. When a benchmark row is selected, all of its later comparisons disappear. Counting this saving allows larger weights on the remaining rows. The optimal ratio is still open.

## A cumulative certificate

Fix $\rho=12/5$, $K=k+1$, and a benchmark permutation $\sigma$. For $k=1$ the first average gives factor at most 2, so assume $K\ge3$. Write $U_t$ for the average of a given row on $[t,3t-1]$, and $H_t$ for the winning average. Then $H_t$ is nonnegative and nonincreasing. Indeed a later window starts farther right and is longer, both of which can only reduce a decreasing row's average, and the available set shrinks.

Let $m_a=\min(3a,K)$ and $u_x(t)=\min\{1,(x/t-1)_+/2\}$. We show it suffices to have real numbers $0=V_0\le V_1\le\cdots\le V_k$ with
\[
 V_1\ge3,\qquad
 \sum_{t=1}^k(V_t-V_{t-1})u_x(t)\ge x
 \quad(3\le x\le K,\ x\text{ integral}), \tag{1}
\]
\[
 \sum_{i=1}^k(V_T-i)_+ +\sum_{a=1}^T(m_a-V_T)_+
 \le\rho\sum_{a=1}^T(m_a-a)\qquad(1\le T\le k). \tag{2}
\]
The numbers can depend on $k$. They are used only in the analysis.

For $i\le k$ give the row in benchmark position $i$ weight
\[
 W_{it}=(V_t-i)_+-(V_{t-1}-i)_+
\]
at step $t$. Set $W_{it}=0$ for $i>k$. A row in greedy position $a\le k$ and benchmark position $i$ has coefficient
\[
 C_a(i)=\rho(m_a-a)-(m_a-\max\{V_a,i\})_+ .
\]
Set $C_a(i)=0$ for $a>k$.

### One row

Write $B,R$ for the row's contributions under $\sigma,\pi$, respectively. We claim
\[
 B+C_a(i)U_a\le\rho R+\sum_{t\le\min(a,k)}W_{it}U_t . \tag{3}
\]
All quantities are linear in the row at fixed positions, so by successive differences it suffices to take the unit row equal to one at columns $j<x$ and zero afterwards, for integral $x$. Its score is $U_t=u_x(t)$. We use the continuous extension of the formulas in $x$ when checking the breakpoints. Put $X=\min(x,K)$, so $B=(X-i)_+$ and $R=(X-a)_+$.

If $a\ge X$, then $C_a(i)U_a=0$ and the comparisons cover $B$. Indeed $u_x\ge u_X$ and $u_X(t)=0$ for $t\ge X$. When $B>0$ we have $i\le k$, and replacing $V_t-V_{t-1}$ by $W_{it}$ in (1) deletes mass at most $i$ with each unit worth at most one. For $X=2$ only $i=1$ matters, and $(V_1-1)u_2(1)\ge1$. At $X=1$ the inequality is immediate.

Now take $a\le k$. At $x=3a$ all scores through step $a$ equal one, and $X=m_a$. If $i\le k$, (3) follows from
\[
 (m_a-i)_+\le(V_a-i)_++(m_a-\max\{V_a,i\})_+ .
\]
For $i>k$ it holds with equality. All $x\ge3a$ follow since $\rho(X-a)-(X-i)_+$ increases in $X\ge a$.

On $[a,3a]$, the right side of (3) minus the left is concave if $X=x$ throughout, and also if $X=K$ throughout. Indeed $u_x(t)$ is concave for $x\ge a\ge t$, $u_x(a)$ is affine on the interval, and $-(X-i)_+$ is concave. If $a<K<3a$, extend the $X=x$ formula to $3a$. Its endpoint inequality still holds since $\rho(X-a)-(X-i)_+$ increases in $X$. This proves (3) first up to $K$, and then on $[K,3a]$ by the second concavity statement. This completes the row proof.

### Summing the rows

Let $i_a$ be the benchmark position of the row chosen at step $a$. Put $L_t=\sum_{a\ge t}W_{i_a t}$, counting only rows still available. Each of their scores is at most $H_t$. We show
\[
 \sum_{t=1}^T L_t\le\sum_{a=1}^T C_a(i_a)\qquad(1\le T\le k). \tag{4}
\]
Before removing selected rows the cumulative weight is $\sum_{i=1}^k(V_T-i)_+$. A row selected at $a\le T$ with $i=i_a\le k$ saves
\[
 (V_T-i)_+-(V_a-i)_+=(V_T-\max\{V_a,i\})_+
\]
in future comparisons through $T$. Adding this saving to $C_a(i)$ gives at least $\rho(m_a-a)-(m_a-V_T)_+$. For $i>k$ the same lower bound holds without any saving. Thus (2) gives (4).

Since $H_t$ decreases, multiply (4) by $H_T-H_{T+1}$ with $H_{k+1}=0$ and sum. This yields $\sum_t L_t H_t\le\sum_a C_a(i_a)H_a$. Consequently the comparison costs in (3) cancel upon summing over rows. This proves the theorem given (1) and (2).

## Explicit weights

Let $f$ be linear between the consecutive points
\[
 (0,0),\quad (1/3,71/100),\quad (2/5,21/25),\quad (1/2,1),
\]
and put $f(y)=13/10-(6/5)(1-y)^2$ on $[1/2,1]$. This is increasing and concave. Its slopes are $213/100$, $39/20$, $8/5$ and $(12/5)(1-y)$ on the four pieces. Put
\[
 c(t)=K f(t/K),\qquad V_t=c(t+1/2)+1/4\quad(1\le t\le k),\qquad V_0=0.
\]
In particular $V_1\ge3$ by concavity and $f(1/2)=1$.

### Cumulative cost

We first prove the continuous version of (2). For $0\le y\le1$ put $v=f(y)$ and $m(t)=\min(3t,1)$. Then
\[
 \int_0^1(v-i)_+\,di+\int_0^y(m(t)-v)_+\,dt
 \le\rho\int_0^y(m(t)-t)\,dt . \tag{5}
\]
On $[0,1/2]$ we have $v\le\min(3y,1)$. The right side minus the left is
\[
 (\rho-1)\int_0^y m(t)\,dt-\rho y^2/2+yv-2v^2/3 .
\]
Up to $1/3$ this equals $y^2[9/5\cdot1/2+213/100-(2/3)(213/100)^2]\ge0$. From $1/3$ to $1/2$ the integral is $y-1/6$ and the expression is jointly concave in $(y,v)$, since $4\rho/3>1$. Its values at the three listed endpoints are $3/5000,1/3750,0$, so it is nonnegative along both connecting segments. From $1/2$ to 1, $v\ge1$, the second integral on the left vanishes and $v-1/2$ equals the right side.

Scale (5) by $K^2$ with $y=(T+1/2)/K$ and write $b=T+1/2$, $q=c(b)$, $V=V_T=q+1/4$, $M(t)=\min(3t,K)$. In particular
\[
 \int_0^K(q-i)_+\,di\le\int_0^b
 \big[\rho(M(t)-t)-(M(t)-q)_+\big]dt.
\]
Increasing $q$ to $V$ raises the right side and increases the left by at most $\min(V,K)/4$. The right integrand for $V$ is concave in $t$, being the minimum of $\rho M(t)$ and $(\rho-1)M(t)+V$, minus $\rho t$. Midpoint sums over the unit cells centered at $1,\ldots,T$ therefore dominate its integral from $1/2$ to $b$. The omitted initial half-cell costs at most $\int_0^{1/2}2\rho t\,dt=\rho/4$.

Finally
\[
 \int_0^K(V-i)_+\,di-\sum_{i=1}^{K-1}(V-i)_+
 \ge\tfrac12\min(V,K)-\tfrac18.
\]
For $V\le K$ the difference equals $V/2-\{V\}(1-\{V\})/2$, and otherwise it equals $V-K/2$. This saving covers both errors since $\min(V,K)\ge3$ and $3/4-1/8\ge\rho/4$. This proves (2).

### Total mass

Write $w=f'$ on each open piece, extended by zero after 1. The integral
\[
 I=\int_0^1 w(y)u_1(y)\,dy
 =\tfrac{71}{100}+\tfrac{39}{40}(\log(6/5)-1/15)
 +\tfrac45(\log(5/4)-1/10)+\tfrac65(\log 2-5/8)>1.003 .
\]
For a rational verification substitute $2\sum_{j=0}^7 q^{2j+1}/(2j+1)$ for each $\log v$, with $q=(v-1)/(v+1)$, a lower bound by integrating the geometric series.

For fixed integral $3\le x\le K$ it suffices to take $K=x$ in (1). Indeed each mass $V_t-V_{t-1}$ is an integral of $w(v/K)$ over a fixed interval, with the extra $1/4$ at step one, and is nondecreasing in $K$. Put $g(v)=w(v/x)$ and $U(v)=u_x(v)$, with $U(0)=1$. Their product integrates to $xI$. Replacing $U$ by its value at the nearest integer gives the sum in (1) less $1/4$, since $U(1)=1$ and $U(x)=0$. The initial half-cell is exact.

For completeness the rounding loss is at most $9s/(8x)$, where $s=213/100$. On a unit cell centered at $t$, split $g(v)=g(t)+(g(v)-g(t))$, taking a right-continuous version. The first part loses at most $s/8$ times the positive variation of $U'$ inside that cell. Indeed integrate $U'(t+q)-U'(t-q)$ against $1/2-q$ over $0<q<1/2$. This positive variation totals at most $9/(2x)$ because the derivative drops at $x/3$, then increases from $-9/(2x)$ back to zero. For the second part use
$|U(v)-U(t)|\le 9|v-t|/(2x)$ and bound $|g(v)-g(t)|$ by the variation on the corresponding half-cell. The integral of $|v-t|$ on each half-cell is $1/8$ and the variations of $g$ sum to at most $s$. Adding the losses gives the claim.

For $x\ge10$ this loss is at most $1/4$. For $x=3,\ldots,9$ direct substitution gives a surplus over $x$ of more than $1/6$ in each case. This proves (1) and finishes the theorem.

[Exact checks](single_check.py) verify all numerical inequalities, test the row inequality independently, and enumerate permutations for the cumulative accounting. The estimates above apply at every size.
