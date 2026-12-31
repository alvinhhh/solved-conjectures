# Scale thresholds and phase-type rigidity for power-mean orders

We solve [Nafisah and Manshi, §6, Open Problem 3](https://www.mdpi.com/2227-7390/15/1/55) by giving parameter tests for the four families, including an exact criterion for unrestricted phase counts. The distortion is held fixed throughout a comparison. The age variable runs over the whole positive half-line.

## Setup

Let $h$ be a positive hazard at positive ages, $H(t)=\int_0^t h$, with $H$ finite at finite ages and unbounded. Use the common regular scalar distortion of the source, with

$$
K(z)=-\log(1-D(1-e^{-z}))=\int_0^z a(u)\,du,
\qquad k(t)=a(H(t))h(t).
$$

Thus $K$ is finite on finite intervals and unbounded, $a$ positive and continuous on $(0,\infty)$. We need no endpoint bound on $a$. This includes regular failure-copula diagonals. Put $g_r(x)=x^r/r$ for $r\ne0$ and $g_0(x)=\log x$. Require $g_r(h)$ and $g_r(k)$ absolutely integrable on each finite prefix, including at zero. We use only pairs passing these tests. All scale changes below preserve admissibility. Unless otherwise specified, positivity is needed only at positive ages.

For a fixed real $r$, the question is when

$$
H_X(t)\ge H_Y(t),\quad
\int_0^t g_r(h_X)\ge\int_0^t g_r(h_Y)\quad\text{for all }t>0
\quad\Longrightarrow\quad
\int_0^t g_r(k_X)\ge\int_0^t g_r(k_Y)\quad\text{for all }t>0.
\tag{1}
$$

The transformed stochastic comparison already follows from monotonicity. At $r=1$ that is all we need.

## An exact set of scale ratios

Take two shapes $p,q$ with base hazards $h_p,h_q$. Rate $\lambda$ means hazard $\lambda h_p(\lambda t)$, so the transformed hazard scales by the same rule. Compute three continuous profiles per shape on the real line

$$
U_p(s)=H_p(e^s),\quad V_p(s)=L_r(h_p,s),\quad W_p(s)=L_r(k_p,s),
$$

where

$$
L_r(h,s)=
\begin{cases}
 e^{(r-1)s}\int_0^{e^s}g_r(h(u))\,du & r\ne0,\\
 s+e^{-s}\int_0^{e^s}\log h(u)\,du & r=0.
\end{cases}
$$

For continuous $f,g$, form the following open set $E(f,g)$. For each rational $c$, take the component intervals $(l,u)$ of $\{f<c\}$ and $(v,w)$ of $\{g>c\}$. Include the interval $(l-w,u-v)$ for every such pair. Use the union over all levels and components, allowing infinite endpoints. These are one-profile level sets and ordinary interval operations.

**Scale test.** With $d=\log(\lambda_X/\lambda_Y)$ put

$$
M=E(U_p,U_q)\cup E(V_p,V_q),\qquad N=E(W_p,W_q).
$$

The parameter pairs satisfying both premises are exactly $d\notin M$. The ones violating the implication are exactly $d\in N\setminus M$. Thus on any allowed set $J$ of log ratios, preservation for these shapes is precisely $N\cap J\subseteq M$. If absolute rates are restricted, use their attainable log ratios.

Indeed, $d\in E(f,g)$ exactly when $f(s+d)<g(s)$ somewhere. Separate these two values by a rational and take the difference of the two intervals containing the arguments. The reverse follows from the interval difference formula. With $s=\log(\lambda_Y t)$, substitution in each integral gives the displayed profiles at $s+d$ and $s$ after multiplication by the same $t^{r-1}$, or at zero index after division by $t$ and addition of $\log t$. This proves the test.

For $r\ge1$ every profile is strictly increasing. For each such pair replace $E(f,g)$ by the single interval $(-\infty,b)$ with

$$
b=\sup_{c\in\mathbb Q}
\left(\sup\{u:f(u)<c\}-\inf\{v:g(v)>c\}\right)
\tag{2}
$$

using only nonempty pairs of sets and $\sup\varnothing=-\infty$. The endpoint is included on the **passing** side because the failure set is open. The two premises use the larger threshold. For other indices (2) still gives the least lower cutoff above which **all** shifts pass, in the extended sense. Individual admissible shifts are handled by the full interval test.

The profiles are explicit for the following choices.

- For phase-type laws take any finite transient subgenerator $T$ with initial probability row $\alpha$, no initial atom at absorption. Use $H(t)=-\log(\alpha e^{tT}\mathbf1)$ and $h(t)=\alpha e^{tT}(-T\mathbf1)/(\alpha e^{tT}\mathbf1)$. Multiplying $T$ by the rate gives the stated scaling. One can normalize by the largest exit rate from a state, including transitions to other transient states.
- A bathtub hazard can be any positive curve nonincreasing up to a trough and nondecreasing thereafter. For trough time $\tau>0$ use the shape $\tau h(\tau t)$ and rate $1/\tau$. Any choice in a trough interval works. For a boundary minimum one may take the original curve as shape at unit rate. For example $h(t)=A/t^\eta+B t^\nu+C$ with $A,B>0$, $0<\eta<1$, $\nu>0$, $C\ge0$ has primitive $A t^{1-\eta}/(1-\eta)+B t^{1+\nu}/(1+\nu)+Ct$. Thus only the indicated one-variable integrals and level sets are required. A separate test below eliminates arbitrary smooth curves when varying the whole bathtub family with a regular start.

## Weibull and gamma laws

**Weibull.** Use $H_p(t)=t^p$, $p>0$. The two premises are possible exactly for equal shapes and $\lambda_X\ge\lambda_Y$, subject to admissibility. Indeed different powers cross, and at equal shape the hazards are pointwise ordered. For $r\ne0$ write $\kappa=(1-1/p)(r-1)$. Admissibility requires $1+r(p-1)>0$ and local integrability of $u^\kappa a(u)^r$ down to zero. The transformed profile at $z=e^{ps}$ is

$$
W_p(s)=\frac{p^{r-1}}r z^{(r-1)/p}
\int_0^z u^\kappa a(u)^r\,du.
\tag{3}
$$

This follows by changing to cumulative hazard $u=t^p$. At $r=0$ the profile is $\log(pz)+\int_0^1\log a(zv^p)\,dv-(p-1)$ by averaging $\log h$ and adding $s$. Require absolute integrability of the log factor in that integral.

All ordered scales pass exactly when the corresponding profile is nondecreasing. For $r>1$ this is automatic. For $r\ne0$ the explicit test obtained by differentiation is

$$
\frac{1}{r}\left(z^{1+\kappa}a(z)^r+
\frac{r-1}{p}\int_0^z u^\kappa a(u)^r\,du\right)\ge0\quad(z>0).
$$

For just one ratio, use the scale test. Monotonicity of the transformed hazard itself is unnecessary.

**Gamma.** Use shape $p>0$, unit rate, density $f_p(t)=t^{p-1}e^{-t}/\Gamma(p)$ and survival $S_p(t)=\int_t^\infty f_p$. The joint premises are equivalent to $p\le q$ and $\lambda_X\ge\lambda_Y$, subject to admissibility. Necessity follows at zero from the leading distribution power $t^p$ and at infinity from $\log S_p(t)/t\to-1$ (or l'Hôpital's rule). For sufficiency,

$$
\frac1{t h_p(t)}=\int_1^\infty v^{p-1} e^{-t(v-1)}\,dv
$$

increases with shape and decreases with time. Thus $\lambda_X h_p(\lambda_X t)\ge\lambda_Y h_q(\lambda_Y t)$ pointwise.

For each $p\le q$ the exact all-ordered-rates test is (2) for $W_p,W_q$ with $b\le0$. Equivalently, require $W_q(s)\le\inf_{u\ge s}W_p(u)$ for every $s$. To cover **all** admissible gamma parameters, it is equivalent to check that each $W_p$ is nondecreasing in $s$ and that for each $s$ the profiles are nonincreasing in the admissible shape. Equal shapes and equal rates give necessity separately.

In fact **every regular distortion works on gamma laws for $r>1$**. At equal cumulative hazard the first marginal has at least as high a hazard as the second. To see this, first work at unit rates. With $t_p,t_q$ the quantiles at the same probability, $t_p\le t_q$. For $p\le1$, use

$$
1/h_p(t_p)=\int_0^\infty(1+v/t_p)^{p-1}e^{-v}\,dv
\le 1/h_q(t_q).
$$

For $1<p<q$, the function $J(u)=f_p(F_p^{-1}(u))$ is concave, since its derivative is the decreasing log-density derivative evaluated at the quantile. It extends by zero at both ends. A shape-$q$ variable is the sum of independent gamma variables of shapes $p$ and $q-p$ at unit rate, by the beta integral. Conditioning on the latter variable $Z$ gives

$$
f_q(t_q)=\mathbb E J(F_p(t_q-Z))\le J(F_q(t_q))=f_p(t_p)
$$

by Jensen, extending density and distribution by zero at nonpositive arguments. The survivals are equal. Equal shapes are immediate and scaling multiplies the two quantile hazards by their respective rates. Finally, up to a factor $1/r$ the system cost is

$$
\int_0^{H(t)} a(z)^r h(H^{-1}(z))^{r-1}\,dz .
\tag{4}
$$

The upper limit and the integrand on the common range are both ordered as required.

## Phase-type laws with no bound on the number of states

**Theorem.** Suppose at least one phase-type law is admissible. For all ordered phase-type pairs, (1) holds precisely in the following cases.

| Index | Condition |
| --- | --- |
| $r>0$, $r\ne1$ | $a$ is constant |
| $r=1$ | no additional condition |
| $r\le0$ | $a$ is nondecreasing |

The necessity examples can use acyclic chains. If positive initial hazard is required as well, the same table holds on that subclass whenever nonempty.

For positive indices constancy plainly suffices. At zero index add the nonnegative difference $\log a(H_X)-\log a(H_Y)$ to the marginal comparison in the integrand. For negative indices write $b_i=a(H_i)^r$. If $a$ is nondecreasing then $b_X\le b_Y$ and $b_X$ is nonincreasing. The marginal order says the prefix integrals of $h_X^r$ are at most those of $h_Y^r$. Weight both by $b_X$ using its initial-interval superlevel sets and Tonelli, then increase the second weight to $b_Y$. This proves sufficiency.

### Which origins are possible?

A finite phase-type density is analytic at zero and cannot vanish identically. Consequently $h(t)\sim c t^m$ there for an integer $m\ge0$ and $c>0$. For $r>1$ the admissibility condition on the factor is exactly

$$
\int_0^1 a(z)^r z^{m(r-1)/(m+1)}\,dz<\infty ,
\tag{5}
$$

by (4). For $0<r<1$ we can always choose $m=0$ since $a^r\le1+a$. For $r<0$ existence requires $\int_0^1 a^r<\infty$ by (4) and boundedness of $h$ at zero. At zero index existence requires $\int_0^1|\log a|<\infty$ by subtraction of the marginal log hazard and substitution $z=H(t)$, again using boundedness. In these last two cases $m=0$ suffices. All orders of vanishing $m$ are available, for example from Erlang laws with $m+1$ stages. We use a feasible $m$ from (5) if $r>1$ and zero otherwise.

### Robust target hazards

We first construct continuous hazards, equal to $c_i t^m$ near zero with $c_X>c_Y>0$, eventually constant with the first constant larger. Both marginal inequalities will be strict at every positive age, with strict output reversal at a finite time $T$.

For $r>0$, $r\ne1$, suppose $a$ is nonconstant. Here is the two-interval construction in the required origin class. Choose compact nondegenerate intervals $I_X,I_Y$ of positive levels on which the averages $b_X,b_Y$ of $a^r$ satisfy $b_X<b_Y$. Start both hazards at $t^m$ until a common level $z_0$ below both intervals. Choose $L$ above both. First move $X$ to $L$ while $Y$ waits, then move $Y$ to the right endpoint of $I_Y$ while $X$ waits. At constant speed $v$ on a level interval of length $d$ the marginal power cost is $dv^{r-1}$ and the output power cost is this times the interval average of $a^r$. Thus impose costs $E+1,E$ on the two selected intervals, with $E$ large enough that $b_X(E+1)<b_Y E$. On all other moving segments make both costs arbitrarily small using low speed for $r>1$ and high speed for $r<1$. All times are finite. The two marginal endpoint gaps are positive and the system gap negative.

After fixing those times replace each wait by a sufficiently small positive speed, smaller than every moving speed. The strict endpoint signs persist by continuity on the compact positive level range. Each marginal gap increases in the first phase and decreases in the second, so is nonnegative throughout. Multiplying the entire first hazard up to $T$ by $1+\epsilon$ for small $\epsilon>0$ makes both gaps strict also during the start. The output sign persists. On the initial power segment this follows by (4), since the integrand is a continuous function of the coefficient times $a(z)^r z^{m(r-1)/(m+1)}$ with a continuously changing upper endpoint. Away from zero it follows by bounded convergence.

For $r\le0$, suppose $a(x)<a(y)$ at $x>y>0$. Start both at unit speed until level $y$. Advance $X$ by $x-y$ in time $\delta$ at constant speed while $Y$ continues at unit speed. With $\delta<x-y$ this respects both marginal comparisons. The output cost difference of this short block tends to zero, since $a$ is bounded above and below there and $\delta\log(1/\delta)\to0$ in the log case. Now give both unit speed for a fixed small time. By continuity and strict increase of $g_r$, the resulting output difference on this last block is bounded above by a fixed negative number for all sufficiently small $\delta$. Choose such a $\delta$ giving strict total reversal. Multiply the first hazard by $1+\epsilon$ up to $T$ as before. Continuity of the starting integral now follows by the same substitution and the origin conditions for $m=0$.

In both constructions join to two positive constants with the first larger just after $T$ and smooth all speed jumps over sufficiently short intervals. Keep the start unchanged on some $[0,t_0]$, $0<t_0<T$. On the rest of the finite construction the original strict marginal gaps have positive minima up to $T$, and a sufficiently short join after $T$ costs less than this margin. Smooth interpolation within fixed positive bounds changes all prefix integrals uniformly by arbitrarily little, since the cumulative hazards converge uniformly and the factor is uniformly continuous on the relevant compact positive level range. The constant tails then maintain both strict comparisons forever.

### A phase-type approximation that respects the inequalities

Weak approximation alone need not control a prefix near zero or the entire infinite tail. Here is a construction giving both controls.

Take either of the continuous target hazards $h$ above, constant from a common positive integer time $R>T$ on. Put $f(t)=h(t)/t^m$, continuously extended to zero. Run a rate-$n$ Poisson process $N_t$ stopped at state $nR$, starting at zero, with an additional killing rate in state $j$ of

$$
d_{n,j}=\frac{(j)_m}{n^m} f(j/n),\qquad
(j)_m=j(j-1)\cdots(j-m+1)
$$

with $(j)_0=1$ and zero for $j<m$. Take integers $n$ with $nR>m$. This is a finite phase-type law with positive final killing rate. Write $J_t=\min(N_t,nR)$ using the unstopped count $N_t$, and $U_t=\exp(-\int_0^t d_{n,J_s}\,ds)$. Conditional survival along a given count path is $U_t$. The resulting hazard is

$$
h_n(t)=\frac{\mathbb E[U_t d_{n,J_t}]}{\mathbb E U_t}.
$$

This follows by conditioning over the next time increment, or differentiating the survival expectation using bounded rates. The killing rates are uniformly bounded by a constant $M$ and converge uniformly on the grid to $h(j/n)$ by expanding the falling factorial.

On each fixed time interval $[0,B]$, $h_n\to h$ uniformly. Indeed $\mathbb P(|N_t/n-t|>\eta)\le B/(n\eta^2)$, the distance between $\min(N_t/n,R)$ and $\min(t,R)$ is at most $|N_t/n-t|$, $h(t)=h(\min(t,R))$, and $\mathbb E U_t\ge e^{-MB}$. Apply uniform continuity on the good event and the bound $2M$ on the exceptional event, enlarging $M$ if needed.

For $t$ near zero, write $d_{n,J_t}=(N_t)_m F_n(N_t)/n^m$, taking $F_n(j)=f(j/n)$ up to $nR$ and $F_n(j)=f(R)(nR)_m/(j)_m$ thereafter. These functions are bounded uniformly. Shifting the Poisson mass formula gives

$$
\mathbb E d_{n,J_t}=t^m\mathbb E F_n(N_t+m).
$$

As $n\to\infty$ and $t\downarrow0$ jointly, $(N_t+m)/n$ tends to zero in probability by its expectation. Thus $h_n(t)/t^m\to c_i$ jointly, by $e^{-Mt}\le U_t\le1$. In particular on some common small initial interval the approximating hazards are strictly ordered for all sufficiently large $n$. For each fixed $n$ the order of vanishing is exactly $m$, by the same identity and $F_n(m)>0$.

At the other end, for $t\ge2R$ the probability of not reaching the last state before conditioning on survival is at most

$$
e^{nR}\mathbb E e^{-N_t}\le \exp(-(1/2-e^{-1})nt).
$$

Conditioning increases this bound by at most $e^{Mt}$. Hence the hazards are uniformly close there to their respective terminal rates for large $n$, and these converge to the strictly ordered tail constants.

Finally the joint origin estimate bounds $h_n(t)$ above and below by fixed positive multiples of $t^m$ there. At cumulative level $z$ the speed is therefore comparable to $z^{m/(m+1)}$ uniformly near zero. Formula (4) and (5), or the corresponding $m=0$ origin integrals, make the contribution of the initial interval uniformly small as it shrinks, for both marginal and output transforms. For logs use boundedness of the log speed and the positive lower speed bound. On compact intervals away from zero uniform convergence suffices. Thus all prefix integrals converge uniformly through $2R$. The strict marginal minima between the small initial interval and $2R$ persist, and so does the output reversal at $T$. Pointwise hazard order on the initial interval and the infinite tail completes the proof of the table.

## A countable test for the whole bathtub class

For hazards smooth and positive through zero we give a test using only rational arrays and values of one primitive. This applies equally to weak bathtubs and to strict ones with a single interior trough. Assume $g_r(a)$ absolutely integrable down to zero, since otherwise no such hazard is admissible by the substitution in (4) or its log version. Put $C(z)=\int_0^z g_r(a(u))\,du$.

Choose any finite list of positive rational durations $d_j$ and two lists of positive rational speeds $v_{ij}$, $i=X,Y$, each weakly decreasing then weakly increasing, with possibly different turning positions and possibly empty legs. Write $z_{ij}=\sum_{l\le j}d_l v_{il}$, starting at zero. Retain just the arrays with

$$
z_{Xj}>z_{Yj},\qquad
\sum_{l\le j}d_l\big(g_r(v_{Xl})-g_r(v_{Yl})\big)>0
$$

at **each** positive endpoint. For each retained array require the sum for $X$ of the following quantities to be at least that for $Y$ at the final endpoint

$$
\begin{cases}
v_{ij}^{r-1}\left(C(z_{ij})-C(z_{i,j-1})\right)& r\ne0,\\
d_j\log v_{ij}+\left(C(z_{ij})-C(z_{i,j-1})\right)/v_{ij}&r=0.
\end{cases}
$$

**This is necessary and sufficient.** The expressions are the exact output costs on each step. Suppose a smooth pair violates (1) at $T$. Multiply the first hazard by $1+\epsilon$, small enough to keep reversal. On $[0,T]$ both reference speeds are bounded away from zero and above. Thus the gain in each marginal integrand has a strictly positive minimum. Each new marginal gap is at least a fixed positive multiple of time. Approximate both curves uniformly by steps on a common rational mesh, taking a final rational time just below $T$ where reversal persists. Sampling a bathtub at increasing times gives a sequence of the required shape, and a common monotone rounding to positive rational levels preserves it. Small uniform errors cost at most a smaller multiple of time in the marginal integrals. Output convergence away from the start follows by continuity, and near the start by the common positive speed bounds and the integrability of $g_r(a)$ in level coordinates. Thus some retained array fails.

Conversely, let an array fail strictly. Before smoothing, the marginal gaps interpolate linearly between endpoints. At the final time extend the hazards by constants larger than either final speed, with the first new constant larger than the second. Extend the initial speeds constantly to the left of zero for smoothing. Smooth each jump by monotone interpolation with flat ends on disjoint small neighborhoods. This preserves the one-trough shape and leaves a constant initial interval with strictly ordered speeds. The output reversal and both marginal comparisons persist for sufficiently small neighborhoods, using positive gap minima away from the start through the final endpoint, bounded speeds, and the ordered constant tails after the last neighborhood. If strict bathtubs are required, take an interior minimum time $b_i>0$ on each smoothed curve and add $\delta(1-e^{-(t-b_i)^2})$. Such a time exists even for an initially increasing array because of the initial plateau. The perturbation is bounded, strictly decreases then increases, and can be made small enough to retain the initial and tail speed order, all intervening marginal comparisons and the output reversal. These tails give proper lifetimes. This proves the criterion.

The interval and rational-array tests are functional inequalities. They need not terminate after any prescribed finite number of evaluations. The phase-type table, in contrast, removes all shape and scale parameters when the state count is unrestricted.
