# When pairwise scheduling tests compose

## Question and answer

[Anonymous, *When can one queue always go first?*, version 0.1.0-candidate, 11 December 2026](https://doi.org/10.5281/zenodo.25107988), [§13, second question](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L961-L964), asks for a simple strengthening of necessary pair conditions sufficient for three or more classes beyond its Theorems 6–12. Theorem 1 below gives such a test. Theorems 2–4 address sharpness and exhibit every possible first failure size under the hypotheses of Theorem 2. The cited source is an unrefereed research release. Its §4 interchange formula is our starting point and is derived below. The earlier two-class conjecture of [Chen, Gayon and Lemaire, §3](https://perso.isima.fr/~jpgayon/Documents/PublicationsJP/WorkingPapers/stochastic-scheduling-2022.pdf) is already claimed by that release.

A single nonpreemptive server clears a finite backlog without arrivals. Each job of class $i$ has independent exponential service time of rate $\mu_i>0$ and exponential waiting lifetime of rate $\gamma_i>0$. All clocks are independent. A job abandons if its lifetime ends before service starts. Once started it earns $w_i>0$ and completes service. Policies may use the full observed history and independent randomization. The scheduler sees the surviving jobs without advance knowledge of the clocks. At each free epoch it starts one available job if possible. The objective is maximum expected total reward. Fix any finite ordered list of classes. Priority always starts from the earliest nonempty class.

For an ordered pair write $(m,a,w)$ and $(n,b,v)$ for service rate, abandonment rate and reward. Set

$$
D=(m+b)(n+a),\qquad C=\frac{wa}{n+a}-\frac{vb}{m+b},
\qquad \lambda=\min(m,n),\quad \nu=\max(m,n),
$$
$$
P(s)=mb(s+n+a)-na(s+m+b),\qquad
\alpha=mb-na,\qquad \beta=P(-\lambda).
$$

Here $C$ is the advantage of serving the earlier class first in the two-job state. Write $x_- = \max(0,-x)$.

**Theorem 1 (all backlog sizes).** If every earlier–later pair satisfies

$$
\boxed{ DC\ \ge\ w\big(\alpha_-+\beta_-/\lambda\big), } \tag{1}
$$

priority is optimal among all adaptive policies from every finite initial backlog. The test takes a constant number of arithmetic operations per pair. It implies both necessary comparisons $C\ge0$ and $mw\ge nv$. For the latter use $\alpha+\beta/\lambda=P(0)/\lambda$ and $DC+wP(0)/n=b(n+a)(mw/n-v)$. If $P(0)<0$ use $\lambda\le n$, and if $P(0)\ge0$ simply use $DC\ge0$.

For $m\ge n$ one has $\beta=a(m-n)(b-n)$. With equal rewards and $m\ge n$, (1) becomes

$$
a\ \ge\ \frac{b}{1+(m/n-1)\min(1,b/n)}.\tag{2}
$$

Indeed divide (1) by $w$. For $b\ge n$ it reduces to $ma\ge nb$ since $ma-nb-(na-mb)=(m-n)(a+b)\ge0$. For $b<n$ the inequality against the second negative part alone becomes $a[n^2+b(m-n)]\ge n^2 b$. When $na>mb$, subtracting both negative parts from $ma-nb$ leaves $(m-n)b(1+a/n)\ge0$.

With equal rewards, a passing example in $(\mu_i,\gamma_i)$ coordinates is $(2,2/5),(1,1/2),(1/10,2)$. Its three required lower bounds are $1/3,1/10,1/5$ for pairs $12,13,23$. It has increasing abandonment rates and decreasing service rates, a last service rate below its abandonment rate and heterogeneous patience. The first pair fails the equal-reward-rate sum condition $1/a+1/n\le1/b+1/m$ of the source. Thus the example lies beyond its faster-first, slower-first, common-patience and simultaneous-order sufficient conditions.

**Theorem 2 (sharp size threshold).** Suppose service rates and rewards are both nonincreasing down the list, and every ordered pair satisfies $C\ge0$. Then priority is optimal whenever the total number of jobs is at most six. Seven can fail, even for three classes with equal rewards, strictly decreasing service rates and strictly decreasing products $\mu_i\gamma_i$. In this example priority on each two-class restriction is optimal at *every* backlog size. With equal rewards and nonincreasing speeds, priority is optimal on all states of size at most six exactly when products are nonincreasing. Necessity already follows by taking one job from each of two classes, since $DC=w(ma-nb)$ for equal rewards.

**Theorem 3 (sharpness at a two-job tie).** Fix an arbitrary ordered pair with $C=0$. The following are equivalent.

1. It satisfies (1), equivalently $\alpha,\beta\ge0$.
2. On appending *any* one lower class whose two new ordered pairs pass (1), priority is optimal at every backlog of the three classes.

A failure of the first condition admits a witness with one job from each of the original classes. In the equal-reward case $m>n$, $ma=nb$, the first condition holds exactly for $b\ge n$. If $b<n$, the new class can have the same reward too. The proof gives an exact moment test for how many extra jobs are needed at a tie.

**Theorem 4 (every possible first failure size).** For every integer $N\ge7$ there are three classes with equal rewards, strictly decreasing service rates and strictly decreasing products $\mu_i\gamma_i$ for which the order is optimal from every backlog of fewer than $N$ jobs and fails at counts $(1,1,N-2)$. Each two-class restriction is optimal at all sizes. The rates can all be rational. Consequently no fixed finite set of backlogs tests these three-class instances, even with strict pair comparisons. This strengthens the distinction in [Proposition 10 of the source](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L458-L471), which concerns arbitrary rewards for two classes.

## Interchanging designated jobs

We spell out the ingredients of [§4 of the source](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L285-L313). Induction on population suffices because every decision removes at least one job. Conditional on the survivors at each decision, future clocks are fresh and independent. A maximum over the finitely many available actions therefore bounds even randomized, history-dependent choices and is attained by a deterministic policy. Adding jobs cannot decrease the optimal value. A policy can postpone the extra job until the original jobs have cleared.

Assume priority is optimal on all smaller populations. Compare its first available class with any later available class. Designate one job of each, leaving a labelled remainder $S$. Plan $12$ serves the earlier job, then the later one if still alive, then uses priority. Plan $21$ reverses the designations and also finishes with priority. Plan $21$ realizes the competing first action with optimal continuation, since a surviving designated earlier job can go next under priority. Plan $12$ gives a lower bound on the value of the prescribed first action with optimal continuation. Therefore a nonnegative gain for each such interchange proves the induction step.

Let $V(A)$ be the optimal reward on $A\subseteq S$. Define $P_t f(A)$ to be the expected value of $f$ on the survivors after all jobs in $A$ wait for $t$, and $R_z f=\int_0^\infty e^{-zt}P_t f\,dt$ for $z>0$. The $P_t$ form a positive semigroup. The $R_z$ commute, preserve nonnegativity and send a constant $c$ to $c/z$. Put

$$
H(A)=\sum_{i\in A}\gamma_i[V(A)-V(A\setminus\{i\})]\ge0,
\quad h_A(t)=-\frac{d}{dt}P_t V(A)=P_tH(A).
$$

The last identity follows by considering a short additional wait and the probability of one death. A leading job added to $A$ is served first by an optimal policy by the induction hypothesis, since $|A|+1$ is smaller than the current population. Thus, integrating by parts,

$$
r(A)=w+m R_mV(A)-V(A)=w-R_m H(A)\ge0.\tag{3}
$$

Let $K(t)$ be the probability that the designated stage of $21$ lasts past $t$ minus that probability for $12$. The gain at $S$ equals

$$
J=C+\int_0^\infty K(t)h_S(t)\,dt.\tag{4}
$$

Indeed integrate the loss from waiting over the duration of either stage, independent of the remaining jobs. Relative to always performing both services, the tail of the duration of $12$ loses $\int_0^t m e^{-mu}(1-e^{-bu})e^{-n(t-u)}du$. Subtract the reversed expression. With $e_z(t)=e^{-zt}$ for $t\ge0$, and $*$ denoting convolution there, this gives

$$
\widehat K(s)=\frac{P(s)}{(s+m)(s+n)(s+m+b)(s+n+a)},
\qquad K=\alpha g+\beta(e_\lambda*g),\quad
g=e_\nu*e_{m+b}*e_{n+a}.\tag{5}
$$

All transforms here are of finite convolutions of exponentials. The formulas also hold at repeated rates.

By (3), $0\le Z=R_\nu H\le R_mH\le w$ on every subset. Integrating (5) in (4) and using the semigroup gives

$$
J=C+R_{m+b} R_{n+a}\left(\alpha Z+\beta R_\lambda Z\right)(S)
\ \ge\ C-\frac{w}{D}(\alpha_-+\beta_-/\lambda).
$$

This proves Theorem 1.

## How many remaining jobs can reverse a tie?

First consider a pair at $C=0$. The following lemma is also useful when we later reduce a strict comparison to a tie. It uses only monotonicity of $V$ on subsets.

**Moment lemma.** If $\alpha\ge0$ and $k\ge0$ is an integer with

$$
M_k=\int_0^\infty t^k K(t)\,dt\ge0,
$$

then the gain in (4) is nonnegative for any remainder of at most $k+1$ jobs. If $M_k<0$, some homogeneous remainder of exactly $k+1$ jobs gives negative gain, with both newly formed class pairs passing (1).

To see the first assertion, the case $\beta\ge0$ follows from (5). Otherwise $K$ can only change sign from positive to negative. Indeed $g$ is positive and log-concave on $(0,\infty)$. For an elementary proof, start with one exponential. Convolution of a positive log-concave function $f$ with $e_z$ gives $e^{-zt}\int_0^t e^{zu}f(u)\,du$. The primitive of a smooth positive log-concave function $F$ on $(0,\infty)$ is log-concave here because $\int_0^t F(u)\,du/F(t)=\int_0^t F(t-y)/F(t)\,dy$ is increasing. For fixed $y$ the ratio increases by concavity of $\log F$, and the reciprocal of the displayed integral is the logarithmic derivative of the primitive. This proves the claim by iteration. The same ratio argument with weight $e^{-\lambda y}$ shows $(e_\lambda*g)/g$ increases. This proves the asserted sign pattern.

Differentiating the independent survivor probabilities gives

$$
h_S(t)=\sum_{i\in S}\gamma_i e^{-\gamma_i t}\!
\sum_{B\subseteq S\setminus\{i\}}
[V(B\cup\{i\})-V(B)]
\prod_{j\in B}e^{-\gamma_j t}
\prod_{j\in S\setminus(B\cup\{i\})}(1-e^{-\gamma_j t}).
$$

Consequently $h_S(t)/t^k$ is nonincreasing on $t>0$. Each summand is nonnegative and contains at most $k$ factors of the last kind. Divide each such factor by $t$, using $(1-e^{-ct})/t=\int_0^c e^{-ut}\,du$, and keep any unused negative powers of $t$. If the sign change is at $T>0$, comparison to the value of this ratio at $T$ gives

$$
\int K(t)h_S(t)\,dt\ \ge\ \frac{h_S(T)}{T^k} M_k.
$$

A kernel of constant sign follows directly, since a continuous nonpositive kernel with nonnegative moment must vanish.

For the converse let $r=k+1$ jobs of a new class have abandonment rate $d\downarrow0$, service rate $c=d^{r+1}$ and reward $u=\min(w,v)$. For either original class $(m_i,a_i,w_i)$, against this new one we have $m_i>c$, $m_i d>c a_i$, $d>c$ and $C_i>0$ for sufficiently small $d$. The last comparison follows directly from $w_i a_i/(c+a_i)\to w_i$ and $u d/(m_i+d)\to0$. Thus both new pairs satisfy (1).

For $j$ identical jobs, the increment of expected reward from $j-1$ to $j$ is $u c/[c+(j-1)d]$. Indeed a service completion reduces the count and contributes reward $u$, and a waiting death only reduces the count. Counting rewards at completion gives the same total. Hence $H(1)=ud$ and $0\le H(j)\le 2uc$ for $j\ge2$. At time $t$ the number of survivors is binomial with parameters $r,e^{-dt}$. The contribution from one survivor gives

$$
\frac{h_S(t)}{u d^r}
=r e^{-dt}\left(\frac{1-e^{-dt}}d\right)^{r-1}+E_d(t),
\qquad 0\le E_d(t)\le 2d.
$$

It converges to $rt^{r-1}$ and is bounded for $0<d\le1$ by $rt^{r-1}+2$. The kernel has exponential decay up to polynomial factors, so the scaled gain tends to $r M_k$ by dominated convergence. A negative moment therefore gives an actual finite example. With exactly one of each original job, plan $12$ is the prescribed priority order, so improving it disproves optimality.

**Proof of Theorem 3.** Sufficiency follows from Theorem 1. If $\alpha<0$ then $P(d)<0$ for large $d$. Append just one job with abandonment $d$, fixed service $0<c<\min(m,n)$ and reward $u=\min(w,v)/2$, taking $c<\min(a,b)$ as well. Both new pairs pass (1) for large $d$ since both coefficients are positive and $w_i a_i/(c+a_i)>u$. Now $h_S(t)=u d e^{-dt}$ gives gain $ud\widehat K(d)<0$.

If $\alpha\ge0$ but $\beta<0$, then $m\ne n$ because $P(-m)=0$ when $m=n$. All three rates in $g$ are strictly greater than $\lambda$. Thus $e^{\lambda t}g(t)\to0$, while $e^{\lambda t}(e_\lambda*g)(t)=\int_0^t e^{\lambda s}g(s)\,ds$ tends to a positive finite limit. The kernel is eventually strictly negative. Some $M_k$ must be negative. Indeed a fixed negative interval beyond the last possible positive contribution eventually outweighs that contribution after multiplication by $t^k$. Apply the moment lemma. For $w=v$, $m>n$, $ma=nb$, the slope is strictly positive, and $\beta=a(m-n)(b-n)$ has the sign of $b-n$, proving the final assertion.

## Why six jobs are safe

We use the [designated-job reduction](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L1017-L1024) from the source. Fix one interchange in Theorem 2. In the comparison alone we may decrease the abandonment rate of the *designated* earlier job until the two-job comparison ties. This keeps all remainder clocks and $V$ fixed. More explicitly, write $t_2=v-R_n H$. Relative to $V$ the values of the plans are

$$
12:\quad r+mR_{m+b}t_2,\qquad
21:\quad t_2+nR_{n+a}r .
$$

These identities follow by waiting for the first service and including the second job's incremental value only if it survives. Since $r\ge0$ by (3), lowering $a$ can only increase the competing plan's value. Set

$$
a_0=\frac{vbn}{w(m+b)-vb}\le \frac{nb}{m}.
$$

The denominator is positive since $w\ge v>0$, and $C\ge0$ says $a\ge a_0$. We henceforth use $a=a_0$ in the kernel only. Changing time units, normalize $n=1$. Then $m\ge1$, $0<a\le b/m$ and $\alpha=mb-a\ge0$. If $m=1$ or $b\ge1$, $\beta\ge0$ and (5) suffices. Suppose $m>1>b$.

We claim $M_3\ge0$. Put $x=(1/m,1,1/(m+b),1/(1+a))$. Write $h_j(x)$ for the complete homogeneous polynomial of degree $j$, the sum of all monomials of that degree with coefficient one. Expanding (5) at $s=0$ gives

$$
\frac{M_3}{3!}=\frac{P(0)h_3(x)-\alpha h_2(x)}{m(m+b)(1+a)} .
$$

Here $P(0)=\alpha-a(m-1)(1-b)$. The ratio $P(0)/\alpha$ decreases with $a$ and at $a=b/m$ equals $(m+b)/(m+1)>0$. Put $u=1/(m+b)$, $v'=m/(m+b)$, $L=u+v'$. Thus $\alpha/P(0)\le L$, and $x$ dominates $y=(u,v',u,v')$ coordinatewise.

At $y$, direct expansion gives $h_3-L h_2=L(u-v')^2\ge0$ and $h_2-L h_1=u^2+(v')^2>0$. Throughout $x\ge y$, $h_2-Lh_1$ is increasing in each coordinate because its derivative is $h_1+x_i-L>0$. Also

$$
\partial_{x_i}(h_3-Lh_2)=h_2-Lh_1+x_i(h_1-L)+x_i^2>0.
$$

It follows that $h_3(x)\ge L h_2(x)$, proving the claim. The moment lemma with $k=3$ covers up to four jobs in the remainder. Consequently every interchange is favorable or tied up to six jobs in total. Induction starts with the empty and one-job states. This proves the positive part of Theorem 2.

The same calculation yields an exact size test at any fixed two-job tie with $\alpha\ge0$. For $k\ge0$, take $x=(1/m,1/n,1/(m+b),1/(n+a))$ and $h_{-1}=0$. The sign of $M_k$ is the sign of $P(0)h_k(x)-\alpha h_{k-1}(x)$. Its nonnegativity is equivalent to nonnegative gain for *every* monotone continuation on at most $k+1$ remaining jobs. A negative sign already has a homogeneous witness with $k+1$ remaining jobs as proved above. This assertion concerns the designated interchange, without assuming that arbitrary tails are themselves ordered optimally.

## A seven-job reversal

Use the following exact rational data. Every job earns one unit.

| Class | Count | Service rate | Abandonment rate |
|---|---:|---:|---:|
| 1 | 1 | $5/4$ | $2000001/10^8$ |
| 2 | 1 | $1$ | $1/40$ |
| 3 | 5 | $1/10^6$ | $1/20$ |

The products are $0.0250000125,0.025,0.00000005$. Both they and the service rates strictly decrease. Let $Q_i$ be the reward from committing first to class $i$ and continuing optimally. Exact evaluation gives

$$
Q_3<1.1<2.9<Q_1<Q_2,\qquad
\frac5{10^9}<Q_2-Q_1<\frac6{10^9}.
$$

Here are the recursions and verification details. Label all seven jobs separately. For a set $A$, write $O(A)=\max_{i\in A}Q_i(A)$, with $O(\varnothing)=0$. Let $B=A\setminus\{i\}$ and $d(B)=\sum_{j\in B}\gamma_j$. Conditioning on the first service completion or waiting death gives

$$
Q_i(A)=\frac{\mu_i(1+O(B))+\sum_{j\in B}\gamma_j Q_i(A\setminus\{j\})}
{\mu_i+d(B)}.
$$

A separate computation integrates survival during service, using the expansion of $\prod_{j\in B\setminus L}(1-e^{-\gamma_j t})$ for jobs that leave. It gives

$$
Q_i(A)=1+\sum_{L\subseteq B}O(L)
\sum_{U\subseteq B\setminus L}(-1)^{|U|}
\frac{\mu_i}{\mu_i+d(L)+d(U)} .
$$

[verify.py](verify.py) computes both recursions independently with integer fractions. Run it with `python3 -B verify.py`. The recursions agree on all $7\cdot 2^6=448$ labelled state-action values and yield the exact gap

```
1674065315895214361146918703498491127605905874069361080010579679392275
/
324390314594822085985329109201833640786202672977801582354560128906103628681818
```

The solver also checks directly that priority is optimal on every proper subset. At the full state the second class is uniquely optimal. Any priority order working on all backlogs would have to follow the strictly decreasing products by the two-job tests, so no such order exists for these three classes.

**Why all two-class restrictions pass at every size.** Both pairs with class 3 satisfy (2) since its abandonment rate exceeds its service rate. For classes 1 and 2 the two-class result in [the source, Corollary 7](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L338-L348) suffices. For completeness we give the argument needed for this pair so that the example does not depend on accepting a separate all-state claim.

The next argument uses the [factorization and bound on $GH$](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L315-L338) from the source. On subsets of these two classes write $V$ for the value of priority, $Gf(A)=\sum_{i\in A}\gamma_i[f(A)-f(A\setminus\{i\})]$ and $H=GV$. We show $0\le H(A)\le p$ and $GH(A)\ge0$, where $p$ is the service rate of the first present class. At the empty set both functions vanish. Remove a leading job of rates $(p,c)$ from a nonempty set, leaving $B$. Here $c\le p$ and every remaining job has service rate at most $p$. Its marginal value $r(B)=1-R_p H(B)$ satisfies $(p+G)r=p-H$ on subsets of $B$, since $\partial_t P_t=-GP_t$. Applying $G$ to the shifted values gives

$$
H(B\cup\{i\})=H(B)+(G+c)r(B)=p+(c-p)r(B).
$$

Inductively $P_tH(B)\le H(B)$ because its derivative is $-P_tGH(B)\le0$. Thus $(p-H(B))/p\le r(B)\le1$, which gives the claimed bounds on $H(B\cup\{i\})$. Applying $G$ once more,

$$
GH(B\cup\{i\})=(c-p)Gr(B)+c[p+(c-p)r(B)-H(B)]
=(2c-p)(p-H(B))+(c-p)^2r(B)
\ge\frac{c^2}{p}(p-H(B))\ge0.
$$

It follows that the loss density $P_tH$ is nonnegative and nonincreasing at every population. Now induct on optimality as before. The tie reduction applies, the tied kernel has $M_0\ge0$ by the bound $P(0)>0$ in the six-job proof, and the sign argument uses only that $h_S(t)$ is nonincreasing when $k=0$. This works at arbitrary counts whenever $m>n>b$, $a\le m$ and $ma\ge nb$ with equal rewards, including the first two classes above. This completes Theorem 2.

## Every first failure size from seven onward

**Proof of Theorem 4.** Fix $N\ge7$ and put $k=N-3\ge4$. Give all classes unit reward. Begin with the first two classes at the tie $n=1$, $m>1$, $0<b<1$, $a=b/m$. Then $\alpha>0$, $\beta<0$. With $x=(1/m,1,1/(m+b),m/(m+b))$ the sign of $M_k$ is that of

$$
F_k(m,b)=\frac{m+b}{m+1}h_k(x)-h_{k-1}(x).
$$

As $m\downarrow1$, $b\downarrow0$, the limit is

$$
\frac12\binom{k+3}{3}-\binom{k+2}{3}<0,
$$

because $k>3$. Choose rational $m>1$ and $b_0\in(0,1)$ sufficiently near this corner for negativity. Now hold $m$ fixed. At $b=1$, (5) has $\alpha>0$ and $\beta=0$, so $M_k>0$. Let $b_*$ be the first zero of $F_k(m,b)$ between $b_0$ and 1. It lies strictly inside. At $b_*$ the kernel is positive near zero and eventually negative. The first sign follows from $g(t)\sim t^2/2$ and $(e_\lambda*g)(t)=O(t^3)$ near zero. By the sign argument in the moment lemma, for its crossing $T$ we have

$$
T M_{k-1}-M_k=\int_0^\infty t^{k-1}(T-t)K(t)\,dt>0 .
$$

Hence $M_{k-1}>0$ there. Choose rational $b$ just below $b_*$ so that $M_k<0<M_{k-1}$. This uses continuity of both moment formulas.

Append the homogeneous third class from the moment lemma with $r=k+1=N-2$ and sufficiently small rational $d>0$. The two pairs involving this class satisfy (1) strictly. The priority order loses to the reversed designated plan at $(1,1,r)$. In all states of size at most $N-1$, an interchange between classes 1 and 2 leaves at most $N-3=k$ jobs. The positive $(k-1)$st moment suffices for each such interchange. For the other two pairs use (1) in the same population induction. This gives optimality at all those smaller states.

Finally increase $a$ slightly above $b/m$, choosing a rational value below $m$. The specific strict loss persists by continuity of the two finite plans' rewards, and the two new pairs still pass (1) strictly. The tie reduction in Theorem 2 preserves the small-state proof for the original pair because it only changes the designated earlier job. The other jobs may have any rates in the moment lemma. The products now strictly decrease, and speeds already did. The two-class argument above applies to the first pair at every size, while (1) suffices for the other two. This proves Theorem 4.

### Constructing a specified size

[construct.py](construct.py) implements Theorem 4 with exact arithmetic. For example, run `python3 -B construct.py 10`. Its first loop halves a positive number $z$ until $F_k(1+z,z)<0$. The corner limit proves termination. With $m=1+z$, it bisects $[z,1]$ keeping a negative lower endpoint and a nonnegative upper endpoint for $F_k$. If it continued indefinitely the endpoints would approach a zero with $M_{k-1}>0$ by the crossing argument, so the lower endpoint must eventually have this strict sign. The remaining two searches halve $d$ and the upward perturbation of $a$ respectively. Their termination follows from the negative moment and continuity arguments. We need only $cd<b$ and $d>c$ for the new equal-reward pairs to pass (2), since the products then strictly decrease.

To evaluate the actual gain at $(1,1,r)$, the program tracks values for a tail of identical jobs alone, for either single designated job with that tail and for both designated orders. Each update conditions on the first event as in the seven-job recursion, with the order fixed. For instance if $A_j,B_j$ are the values with just the respective single designated jobs and $j$ tail jobs, the value $U_j$ for order $12$ satisfies
$$
(m+b+jd)U_j=m(1+B_j)+bA_j+jd U_{j-1}.
$$
Omit the last term at $j=0$. The reversed update exchanges the two designated jobs. The program checks a positive advantage for the reversed order and the positive lower moment for the tied pair. The argument for all smaller states uses the proof above. Exact fractions can grow quickly, so this program is intended for small illustrations.

## Scope

The size threshold concerns priority lists with nonincreasing rewards and speeds and favorable two-job comparisons. The source already gives a four-job obstruction without that reward assumption. For general rewards, (1) is sufficient. Its necessity in Theorem 3 quantifies over extensions of a tied pair, not over individual lists. The moment equivalence concerns a designated interchange. No conclusion here settles decidability with arbitrary reward-rate ties or the source's question on interval structure.

For rational values too long for decimal conversion, the constructor prints the exact numerator and denominator in hexadecimal with a `0x` prefix.
