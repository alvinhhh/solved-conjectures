# Which score maximizes the one-step comparison bound?

The [11/5 proof](PROOF.md) bounds the charge at all interior knots by one multiplier. The largest score subject to that restriction has a backward recurrence. The small integer coefficients in the theorem satisfy the restriction with slack. This note gives the exact extremal property of that recurrence, its continuous limit and a discrete obstruction to using the limit directly. The results concern the comparison certificate. They impose no lower bound on the competitive ratio of arbitrary algorithms.

## 1. The largest score for specified knots

Fix $1=p_0<p_1<\cdots<p_m=r$, $m\ge2$, $d=r-1$ and $0<c<d$. A normalized nonnegative mixture of windows on these knots has a score $\phi$ which is zero through 1, piecewise linear and concave on $[1,r]$, and one from $r$ onward. Write $q_i=\phi(p_i)$, $\lambda_i=(q_i-q_{i-1})/(p_i-p_{i-1})$ and $\lambda_{m+1}=0$.

For the full cap $ra$, consider using the preceding winner with multiplier $\rho c a(a-1)$. At knot $p_i$ and sufficiently large step $a$ the score gain at step $a-1$ is $\lambda_{i+1}p_i/(a-1)$. Covering the entire shortfall of the selected row at this knot requires
\[
 d q_i-(p_i-1)\le c p_i\lambda_{i+1}\qquad(1\le i<m).                    \tag{1}
\]
Here one may use the unit-row inequality of the main proof at a real knot. When $p_i$ is rational, taking arbitrarily large integer multiples of its denominator gives the same necessity on integral cutoffs for that inequality. In particular a benchmark position past the horizon contributes no row comparisons that could cover the shortfall.

**Proposition.** Among all scores on the specified knots satisfying (1), the pointwise largest is obtained by imposing equality at every interior knot. The resulting window weights are strictly positive.

**Proof.** Put $H_i=p_{i+1}-p_i$. Rearrangement of (1) gives
\[
 q_i\le \frac{H_i(p_i-1)+c p_i q_{i+1}}{d H_i+c p_i}.
\]
The right side increases with $q_{i+1}$. Starting at $q_m=1$ proves pointwise maximality by backward induction and linear interpolation, provided that the equality solution is an admissible score.

For the equality solution the identity also holds at $i=m$ in the form $d q_m-(p_m-1)=c p_m\lambda_{m+1}=0$. Subtracting consecutive equalities gives
\[
 \lambda_{i+1}-\lambda_{i+2}
 =\frac{H_i(1-(d-c)\lambda_{i+2})}{dH_i+c p_i}
 \quad(1\le i<m).
\]
Starting from $\lambda_{m+1}=0$, this gives $\lambda_{i+2}<\lambda_{i+1}<1/(d-c)$ inductively, since $(d-c)H_i<dH_i+c p_i$. At the first knot,
\[
 d(\lambda_1-\lambda_2)
 =1-(d-c)\lambda_2+\frac{c\lambda_2}{p_1-1}>0 .
\]
Thus all differences of successive slopes are positive, and these differences are the window weights. Normalization follows from $q_m=1$. This proves the proposition.

Condition (1) also implies $d\phi(y)-(y-1)\le c y\phi'_+(y)$ between knots. The difference of the two sides is affine on an open interval. Its right-hand limit at the left endpoint is nonpositive by (1) or by $\phi(1)=0$, and its left-hand limit at the right endpoint can only be smaller than its value with the right derivative. Consequently inserting a knot preserves feasibility of the old score. The maximizing score after refinement dominates the old one.

### Obtaining the twelve small integer coefficients

For unnormalized coefficients $W_j$ let $N=\sum_jW_j(p_j-1)$. Then
\[
 N q_i=N-\sum_{j>i} W_j(p_j-p_i),\qquad N\lambda_{i+1}=\sum_{j>i}W_j.
\]
Consequently (1) has the equivalent form
\[
 (r-p_i)N\le \sum_{j>i}W_j\big(d(p_j-p_i)+c p_i\big).                     \tag{2}
\]
For the knots of the [main theorem](PROOF.md), use the provisional upper bound $N_*=373$ and $c=279/1000$. For $i=11,10,\ldots,1$ choose the smallest nonnegative integer $W_{i+1}$ satisfying (2) with $N_*$ on the left. All other coefficients on the right have already been fixed. Finally take the largest integer $W_1$ such that the actual $N$ is at most $N_*$. This gives
\[
 W=(48,7,9,10,14,14,17,18,20,22,24,28),\qquad N=372.98 .
\]
Since $N<N_*$ every inequality has slack. The [exact construction](coefficients.py) uses just these twelve rounding operations. This proves the score constraint for the integer mixture without claiming optimality among integer choices.

## 2. The limiting distribution

Keep $p_1$ fixed and refine $[p_1,r]$. Define $\alpha=d/c$ and
\[
 \psi(y)=\frac{y}{d-c}-\frac1d-\frac{rc}{d(d-c)}
                        \left(\frac yr\right)^\alpha .
\]
Then $\psi(r)=1$, $\psi'(r)=0$, and
\[
 d\psi(y)-(y-1)=c y\psi'(y),\qquad
 \psi'(y)=\frac{1-(y/r)^{\alpha-1}}{d-c},\qquad
 -\psi''(y)=\frac1{cr}(y/r)^{\alpha-2}.
\]
Let $\phi_*$ equal $\psi$ on $[p_1,r]$, interpolate linearly from $(1,0)$ to $(p_1,\psi(p_1))$, and extend by zero and one outside $[1,r]$. The score is valid because $\psi$ is concave and increasing on $[1,r]$ and $\psi(1)=c(1-r^{1-\alpha})/(d(d-c))>0$, so the initial linear slope exceeds $\psi'(p_1)$. Its window coefficients consist of an atom of size $\psi(p_1)/(p_1-1)-\psi'(p_1)$ at $p_1$ and density $(y/r)^{\alpha-2}/(cr)$ on $(p_1,r)$. The integral of the coefficient measure times $y-1$ is one. Multiplying by $y-1$ therefore gives a probability distribution for mixing normalized window averages.

This is the largest score even among absolutely continuous concave scores on $[1,r]$ that are linear through $p_1$, take values 0 and 1 at the endpoints, and satisfy the differential inequality almost everywhere. Indeed
\[
 \left(\frac{\phi-\psi}{y^\alpha}\right)'\ge0
\]
on $[p_1,r]$ almost everywhere, and the difference vanishes at $r$. Equality for $\psi$ on the tail and the affine endpoint check on the first segment show feasibility.

The discrete equality scores converge uniformly to $\phi_*$. To see this quantitatively, put $L=\max_{[p_1,r]}|\psi''|$, $\eta=\max_{i\ge1}H_i$ and $e_i=\psi(p_i)-q_i$. The differential equation and the recurrence give
\[
 e_i=\frac{c p_i}{dH_i+c p_i}\big(e_{i+1}
       +\psi(p_i)+H_i\psi'(p_i)-\psi(p_{i+1})\big).
\]
The Taylor remainder inside the parentheses after $e_{i+1}$ lies in $[0,LH_i^2/2]$. Since $e_m=0$, the maximum knot error is at most $L(r-p_1)\eta/2$. Linear interpolation adds at most $L\eta^2/8$ by the two-endpoint interpolation error bound. The same bound holds on the initial segment since both scores there are linear.

## 3. A discrete cost of smoothing the final knot

The pointwise extremal limit has a vanishing terminal slope. This creates a difficulty for the actual finite-step certificate that the polygonal score avoids.

Consider the unit-row inequality (6) of the [main proof](PROOF.md) for the limit score, at a horizon $K\ge ra$, with benchmark position $i>k$ and cap $m_a=ra-\delta_a$. Fix $0<z\le r$ and take cutoff $x=ra-z$. The preceding score equals one, while the current score is $u=\psi(r-z/a)$ for sufficiently large $a$. The row inequality forces
\[
 \rho(z-\delta_a)\le (1-u)\big(D_a+\rho(da-\delta_a)\big).                \tag{3}
\]
The terminal Taylor expansion gives $1-u=z^2/(2cr a^2)+O(a^{-3})$. If the available multiplier satisfies $D_a\le \rho c a(a-1)+o(a^2)$, (3) implies
\[
 \delta_a\ge z-\frac{z^2}{2r}-o(1).
\]
For real cutoffs this gives a cap loss of at least $r/2-o(1)$ by choosing $z=r$. For the actual rational scale $r=131/40$ take $a$ a multiple of 40 and $z=3$, so $x$ is integral. Even on these integral cutoffs,
\[
 \liminf_{n\to\infty}\delta_{40n}\ \ge\ 3-\frac{9}{2r}=\frac{213}{131}.
\]
The twelve-window proof has $\delta_a=0$ at every $a\ge64$ when the horizon does not truncate the cap. The limiting density thus cannot replace that score in the same argument while keeping both the full caps and the asymptotic one-step budget. This leaves open other certificates and the performance of the density itself.
