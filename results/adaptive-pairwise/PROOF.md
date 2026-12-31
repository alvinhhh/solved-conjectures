# Choosing the law after the objective strictly improves the constant

Let $f:2^{[n]}\to[0,\infty)$ be monotone and submodular. For a vector
$p\in[0,1]^n$ write $f^+(p)$ for the largest expectation of $f$ under
any random set with inclusion probabilities $p_i$, and $f^{++}(p)$ for
the largest expectation when the indicators must also be pairwise
independent. In taking the second maximum we know $f$.

**Theorem.** There is an absolute $\eta>0$ such that, for all sufficiently
large $n$, all $p$ and all such $f$,
$$
 f^{++}(p)\ \ge\
 \left(1-e^{-1}+\frac{e^{-1}+\eta}{\sqrt n}\right) f^+(p).
 \tag{1}
$$
In particular $\liminf\sqrt n\,\gamma_2^=(n)>1/e$ in the notation of
[Reperta Laboratory and Jehu Lara, §10, p. 17](https://hexagonmath.org/pdf/2612.07678v1#page=17).
This answers their strict-inequality question even if unequal marginals
are allowed. We do not determine the limit or prove that it exists.

The paper's Theorem 3 gives the constant $1/e$ for equal marginals
when a single law must work for all objectives at once. Its §5 gives
an example in which one beats that constant by sampling a transversal
most of the time and occasionally taking a whole block. We will find
useful blocks inside an arbitrary near-extremizer. The key step is to
test it with independently chosen laws on **each part of a partition**.
If adaptation gives no advantage, even a partition chosen after seeing
the objective must split its value in proportion to the sizes of the parts.

## 1. A sequence with no advantage

Suppose (1) fails. Along a sequence $n\to\infty$ put $h=n^{-1/2}$.
We may take $f(\varnothing)=0$ and $f^+(p)=1$ with
$$
 f^{++}(p)\le 1-e^{-1}+(1+o(1))h/e. \tag{2}
$$
Indeed, subtracting the value at the empty set can only decrease the
ratio, and a vanishing optimum after subtraction cannot witness failure.
Let $V$ have a maximizing unrestricted law $P$, so $\mathbb E f(V)=1$.
All copies of $V$ below are fresh and independent.

For a current set $U$ put $d_i(U)=f(U\cup\{i\})-f(U)$. For a group $C$,
$$
 \sum_{i\in C}p_i d_i(U)\ \ge\
 \mathbb E[f(U\cup(V\cap C))-f(U)]. \tag{3}
$$
This is submodularity. For $C=[n]$ the right side is at least $1-f(U)$.

We will replace draws from a group by independent copies of $V\cap C$.
This is the copy comparison of
[§7, Step 2, Lemmas 15–16](https://hexagonmath.org/pdf/2612.07678v1#page=11).
We need a version for thinned samples without replacement.

**Product sampling.** Independent inclusions with probabilities $p_i$
in $C$ dominate, in expected payoff, a Poisson number of copies of
$V\cap C$ of any mean $u$ with $1-e^{-up_i}\le p_i$ for all $i\in C$.
Indeed, in each of $N$ independent trials select at most one element,
with probabilities $up_i/N$. Holding the other trials fixed, (3) allows
replacement by a copy with probability $u/N$. Take $N\to\infty$ on the
finite ground set. The avoidance probabilities for every subset give
the claimed product limit. In particular one can take
$u=1+\min_{i\in C}p_i/2$, by $-\log(1-x)\ge x+x^2/2$.

**Sampling without replacement.** In a group of $m$ elements suppose
$p_i\le q$. Draw $k$ distinct elements uniformly in order and retain
each independently with probability $p_i/q$. Write
$\epsilon=\max_{i\in C}(1-p_i/q)$, taking $q>0$.
Replace the draws in reverse order. Replace draw $j+1$ by a copy
of $V\cap C$ with probability
$$
 b_j=\frac1{q(m-j)},\qquad 0\le j<k, \tag{4}
$$
assuming these numbers are at most one. The resulting expected value
is a lower bound on the original, up to an error detailed below.

Condition on the first $j$ draws, all their retention marks, and the
independent background, including copies already substituted. Write $U$
for the resulting union. By (3) the advantage of the replacement over
the actual draw is at most
$$
 \frac1{m-j}\sum_{i\text{ drawn earlier and discarded}}(p_i/q)d_i(U).
$$
For any one earlier position, condition on the other $j-1$ positions
and the background. Its element is uniform among the remaining
$m-j+1$ choices. If discarded it leaves the state without that position
unchanged. Its mean contribution to the numerator is at most $\epsilon$
times its expected gain as a thinned draw from that state. Removing the
later replacement copies only increases this last gain. By exchangeability
of the first $j$ draws it is now the mean increment $G_j$ of draw $j$
with the original preceding groups present. Thus the expected error
at step $j+1$ is at most $\epsilon jG_j/(m-j)$.

For several independent groups, process them backwards in a fixed order
and condition first on their counts. The actual increments $G_j$
telescope across all the original draws. Thus the **total** error is
at most
$$
 \max_C\frac{\epsilon_C k_C}{m_C-k_C}
 \quad\text{times the original expected payoff}. \tag{5}
$$
A product group can be placed first and replaced last. Dummy elements with prescribed marginals may be added by extending
the objective to ignore them and extending $P$ independently. If $p_i=q$ throughout a group, there is no thinning and the replacement has no error.

**A pairwise independent count.** We recall the adjacent sizes and full set construction discussed in [§8, p. 14](https://hexagonmath.org/pdf/2612.07678v1#page=14) in connection with the work of Boros and Prékopa. For $m$ elements with desired common
inclusion probability $q\in(0,1)$ let $Y$ round $(m-1)q$ to its two
adjacent integers with the prescribed mean, using a constant at integers.
Give count $j<m$ probability
$$
  \Pr(N=j)=\frac{m(1-q)}{m-j}\Pr(Y=j)
  \tag{6}
$$
and put the remaining probability at $m$. This remainder is nonnegative.
Indeed the same formula with $Y\sim\operatorname{Bin}(m-1,q)$ gives
$\operatorname{Bin}(m,q)$, and adjacent rounding minimizes the expectation
of the convex function $1/(m-j)$ at fixed mean on these integers.
Thus $\mathbb E(m-N)=m(1-q)$ and
$\mathbb E[N(m-N)]=m(m-1)q(1-q)$. A uniform subset of this size has
the required first and second inclusion probabilities. Independent
thinning gives the original $p_i$ and pair probabilities $p_i p_j$.

## 2. What partitions can detect

Fix a bounded number $d\ge2$ of labelled groups, allowing empty groups.
For a multi-index $k$ let $g(k)$ be one minus the expected value of the
union of $k_b$ independent copies of $V\cap C_b$ in each group $b$.
Let $H(z)$ be the expectation of $g$ under independent Poisson counts
of means $z_b$. Write $\Delta_b$ for the forward difference in count $b$.
Subadditivity, monotonicity and (3)'s union argument give
$$
 |g(k)|\le 1+\sum_b k_b,\quad g(0)=1,\quad
 \Delta_b g(k)\le0,\qquad g(k)+\sum_b\Delta_b g(k)\le0.
 \tag{7}
$$
For the last inequality use the same fresh $V$ to calculate each
separate expected gain. Their sum dominates the gain of adding $V$
itself, whose expectation is at least the current deficit.

Thus $e^u H(u\mathbf1)$ is nonincreasing, by termwise differentiation.
The product comparison and (2) force $H(\mathbf1)\to e^{-1}$.
On any subsequence take a further subsequence on which $g(k)$ converges
for every $k$ to $g_0(k)$. The linear bound permits termwise passage
to limits, including derivatives of each fixed order. For the limiting
transform $H_0$, $e^uH_0(u\mathbf1)$ is constant on $[0,1]$.
Since every multi-index has positive probability for $u>0$, (7) gives
$$
 0\le g_0(k)\le1,\qquad
 \sum_b g_0(k+e_b)=(d-1)g_0(k).
$$
Here nonnegativity follows from equality in (7) and monotonicity.

Consequently there is a random probability vector $\Theta$ with
$$
 g_0(k)=\mathbb E\prod_b(1-\Theta_b)^{k_b},\qquad
 H_0(z)=\mathbb E\,e^{-z\cdot\Theta}.                 \tag{8}
$$
To see this, give each word of length $l$ with letter counts $k$
probability $g_0(k)/(d-1)^l$. These probabilities are consistent.
Conditional on counts in a word of length $L\ge l$, a specified prefix
has probability given by sampling without replacement from those
counts. Sampling with replacement changes this by at most
$\binom l2/L$. Take a weak limit $Z$ of the empirical frequencies along
a subsequence as $L\to\infty$. Then $g_0(k)=\mathbb E\prod_b((d-1)Z_b)^{k_b}$.
Every $(d-1)Z_b$ is at most one almost surely because all its moments
are at most one. Put $\Theta_b=1-(d-1)Z_b$.

In particular $\mathbb E f(V\cap C_b)\to\mathbb E\Theta_b$. Taking
the whole set as one group and another group empty also gives
$\mathbb E f(V\cup V')\to1$ for independent copies, since the whole
group has $\mathbb E\Theta_b=1$. Monotonicity and $\mathbb E f(V)=1$
therefore imply
$$
 \mathbb E|f(V)-1|\le\mathbb E|f(V)-f(V')|
 \le 2\mathbb E f(V\cup V')-2\longrightarrow0.        \tag{9}
$$

### The first correction

Suppose a group has $m/n\to\rho>0$ and $q/h\to a>0$ finite. Use the
non-full part of (6), conditioned on $N<m$. Its count $k$ differs
from $mq$ by $O(1)$ and has mean $mq+O(q+1/m)$. Indeed, the weights
in (6) are $1+(j-mq)/(m-j)$ on these two integers, so the full-set
mass is $O(q/m+1/m^2)=o(h)$. The following calculation also applies
to adjacent rounding of $mq$ itself.

For the copy probabilities (4) we have
$$
 \begin{aligned}
  \sum_{j<k} b_j
   &=1+\frac{k-mq}{mq}+\frac q2+O(h^2),\\
  \sum_{j<k} b_j^2&=\frac1{mq}+O(h^2),\qquad
  \sum_{j<k} b_j^3=O(h^2).
 \end{aligned}                                                   \tag{10}
$$
These follow by expanding $1/(1-j/m)$, uniformly since $k/m=O(h)$.
The corresponding operator on $g$ is $\prod_{j<k}(I+b_j\Delta_b)$.
On the space with norm $\sup_k |g(k)|/(1+\sum k_b)$ every
$\Delta_b$ is bounded by three. Expanding the logarithm in operator
norm, then exponentiating and averaging over $k$, gives
$$
 e^{\Delta_b}\left(I+\tfrac h2
     \left(a\Delta_b-\frac{\Delta_b^2}{\rho a}\right)+o(h)\right).
 \tag{11}
$$
The linear fluctuation $(k-mq)/(mq)$ has mean $o(h)$ and square
$O(h^2)$. All these operators commute. The exponential at mean one
is precisely Poisson averaging. A product group with all marginals
at least $a h$ can instead use $e^{(1+ah/2)\Delta_b}$ as a lower
comparison, omitting the second-difference term.

Apply (11) in each of finitely many independent groups, using (8)
to evaluate the derivatives at $\mathbf1$. The leading payoff
$1-H(\mathbf1)$ is at least $1-e^{-1}$. The resulting lower bound
on $e/h$ times the excess over $1-e^{-1}$, before the thinning error,
is
$$
 \frac12\sum_b \mathbb E\left[
      a_b\Theta_b+\frac{\Theta_b^2}{\rho_b a_b}\right]+o(1),
 \tag{12}
$$
where product groups contribute only the first term. Omitting the rare full counts in (6) costs only $o(h)$ **in this lower bound**.
Indeed their total probability is $o(h)$ and the joint conditional
payoff on the other counts is bounded by $f^{++}(p)/(1-o(h))$
by nonnegativity. The same bound controls the expected payoff factor
in (5). The copy expansion for a conditional distribution requires
only the stated bounds on the counts, even if the conditional law
alone is not pairwise independent.

## 3. Concentration of coordinates and of good sets

First we show that $p_i/h\to1$ in empirical probability. Partition
$[0,3)$ into intervals of width at most $w$ and group the coordinates
by $p_i/h$, using one final product group for $p_i/h\ge3$. In a light
group take $q=ah$ where $a$ is the right endpoint. Pad each light
group with $\lceil \zeta n\rceil$ dummy coordinates of marginal $q$,
ignored by $f$. Extend $P$ independently to them. This changes neither
the objective nor the optimum, and $n,h$ still refer to the original
problem. Pass to a subsequence with limiting proportions $\rho_b$
for the padded groups and a limiting mixture (8).
In (5), $\epsilon_C q\le wh$, so the error in the payoff is at most
$wh+o(h)$ for fixed partition and padding. Use (2) and (12).

For $0<a\le3$ put $D(a)=a(3-a)^2/4$, and set $D=0$ at zero and
above three. Completing the square gives
$$
 a t+\frac{t^2}{\rho a}
 =3t-\rho D(a)+\frac{(t-\rho a(3-a)/2)^2}{\rho a}.
 \tag{13}
$$
Since the heavy group contributes $3\Theta_b$, (2) implies
$\sum_{\rm light}\rho_b D(a_b)\ge1-2ew$.
The continuous function $D$ has maximum one only at $a=1$.
Let $\zeta\downarrow0$ for fixed partition, then $w\downarrow0$.
By uniform continuity the empirical average of $D(p_i/h)$ tends
to one. Indeed the argument applies on any subsequence by further
extraction, and padding adds at most $\zeta$ per light group.
This proves the concentration claim.

Choose a deterministic typical set $T$ with $|T|/n\to1$ and
$\max_{i\in T}|p_i/h-1|\to0$. Put $q=\max_{i\in T}p_i$.
Partition $T$ arbitrarily into two groups of limiting proportions
$\rho,1-\rho$ in $(0,1)$. Use (6) and thinning on each with this
same $q$. Treat the exceptional group $E=[n]\setminus T$ by product
sampling at copy mean one. The error (5) is $o(h)$. By (12) and (2),
with $u=\Theta_1+\Theta_2$, we have
$$
 2\ge\mathbb E\left[
  u+\frac{\Theta_1^2}{\rho}+\frac{\Theta_2^2}{1-\rho}\right].
$$

To rule out value in the exceptional group we use the previous
partition argument with a refinement. Along a subsequence with (8)
for the two typical groups and $E$, put $v=\lim\mathbb E f(V\cap E)$.
Split $E$ alone by the mesh on $[0,3)$ and heavy group as before,
padding only its light bins. Keep the two typical groups intact.
After further extraction, the sum of the mean mixture weights on
the exceptional bins is at least $v$, by subadditivity. The sum of
the weights on the typical groups is $1-v$, by (8) for the original
partition. The new means on the typical groups are unchanged, again
by (8). Applying (13) to them at $a=1$ gives a total expected square
term at least $v^2$, by Cauchy–Schwarz. The exceptional light groups
have limiting proportions $\zeta$, hence their total subtracted term
is at most $\zeta$ times their number. Consequently
$v^2\le 2ew+\zeta\,\#\{\text{exceptional light bins}\}$.
Letting $\zeta$ and then $w$ decrease to zero shows $v=0$.

It follows that $u=1$ almost surely. Equality in Cauchy–Schwarz is
now forced, so
$$
 (\Theta_1,\Theta_2,\Theta_E)=(\rho,1-\rho,0)
 \quad\text{almost surely}.                                    \tag{14}
$$
In particular
$$
 \sup_{J\subseteq[n]}
 \left|\mathbb E f(V\cap J)-|J|/n\right|\longrightarrow0.         \tag{15}
$$
For subsets of $T$ with limiting proportion strictly between zero and
one this follows from (8) and (14). At the endpoints use monotonicity
and comparison with a fixed arbitrarily small or large proportion.
Adding any exceptional elements changes the expectation by at most
$\mathbb E f(V\cap E)=o(1)$. A violating sequence would have a
subsequence with converging proportions, proving uniformity.

### The size of a good set

Let $U_t$ include elements independently with probabilities
$1-e^{-tp_i}$ and put $F(t)=\mathbb E f(U_t)$. Poisson differentiation
and (3) give
$$
 F'(t)=\sum_i p_i\mathbb E d_i(U_t),\qquad
 \sigma(t)=F'(t)+F(t)-1\ge0.
$$
Since $F(1)\le f^{++}(p)$ by monotonicity and product sampling,
$\int_0^1 e^t\sigma(t)\,dt=O(h)$, and $F(t)\le1-e^{-t}+O(h)$
throughout $[0,1]$. Choose $0<t\le\sqrt h$ with $\sigma(t)=O(\sqrt h)$.
Write $w_i=\mathbb E d_i(U_t)$. Then $F(t)=o(1)$ and
$\sum_i p_i w_i=1+o(1)$. For every $J$,
$$
 \sum_{i\in J}p_iw_i\ge \mathbb E f(V\cap J)-F(t)\ge |J|/n-o(1).
$$
Taking the set of negative deviations proves $\sum_i|p_iw_i-1/n|=o(1)$.
For every realization of $V$ we also have
$\sum_{i\in V} w_i\ge f(V)-F(t)$. Its two sides differ by $o(1)$
in expectation. By (9), $\sum_{i\in V}w_i\to1$ in $L^1$.
The exceptional coordinates contribute $o(1)$ in mean. Finally,
$$
 \mathbb E\left|\sum_{i\in V\cap T}w_i-h|V\cap T|\right|
 \le\sum_{i\in T}|p_iw_i-hp_i|=o(1),
$$
since $hp_i=(1+o(1))/n$ uniformly on $T$. We have proved
$$
 h|V\cap T|\longrightarrow1,\qquad f(V\cap T)\longrightarrow1
 \quad\text{in }L^1.                                            \tag{16}
$$
The second assertion follows from (9) and subadditivity.

## 4. Choosing blocks and using them

Fix $\delta=1/10$. Denote $|T|$ by $N$ and take
$$
 K=\left\lceil\max\{Nq,1/q\}\right\rceil,\quad
 r=\lfloor\delta N/K\rfloor,\quad M=N-rK.
$$
Here $Kh\to1$, $rh\to\delta$, and $M/n\to1-\delta$.
There are disjoint $K$-sets $A_1,\ldots,A_r$ in $T$ with
$$
 \frac1r\sum_j f(A_j)\ \ge\
 \frac{1-e^{-\delta}}{\delta}-o(1).                           \tag{17}
$$
Take $r$ independent copies $V_j$ of $V$. Trim $V_j\cap T$ uniformly
to at most $K$ elements, then discard any element in an earlier
original copy. Fill the resulting disjoint sets arbitrarily to size
$K$ with unused elements of $T$. Conditional on $V_j$, each of its
typical elements survives with probability at least
$(1-q)^{j-1}\min(1,K/|V_j\cap T|)$, interpreting the minimum as one
for the empty set. For any ordering of a set, the successive marginal
values telescope to its value. The value of a subset dominates the
sum of the corresponding retained terms by submodularity. By (16)
the expected value after trimming alone is therefore at least
$1-o(1)$, since the retained fraction tends to one in probability and
$f(V_j\cap T)\to1$ in $L^1$. Averaging the geometric factors proves
(17) in expectation and hence for some partition. Fix it and put
$A=\bigcup_j A_j$, $B=T\setminus A$.

### An exact pairwise law

First use common marginal $q$ on $T$. The groups are the $r$ special
blocks and the single remainder $B$. For $s=K,M$ write $u_s$ for the
fractional part of $sq$ and put
$$
 t_s=\frac{u_s(1-u_s)}{sq(1-q)},\qquad
 \xi=\max(t_K,t_M),\qquad \lambda_s=\frac{\xi-t_s}{1-t_s}.
$$
Both $t_s$ tend to zero since $Kq\to1$ and $Mq\to\infty$.
In the main part of the law, sample each group independently. Select
a uniform subset of the group of size given by adjacent rounding of
$sq$ with probability $1-\lambda_s$, and by $\operatorname{Bin}(s,q)$
otherwise. Each count has mean $sq$ and variance $\xi sq(1-q)$.
Thus two distinct elements of a group have joint inclusion probability
$q^2-(1-\xi)q(1-q)/(s-1)$ in this part.

Put $b=(1-\xi)/(K-\xi)$ and $w=bq(1-q)$. Use the following mixture.

| Selected set in $T$ | Probability |
|---|---:|
| The main sample | $1-b$ |
| A specified $A_j$ alone | $w$ for each $j$ |
| A uniform $K$-subset of $B$ alone | $w M/K$ |
| All of $T$ | $b q^2$ |
| Nothing | $b(1-q^2)-wN/K$ |

The last probability is nonnegative by $K\ge Nq$. The middle two
block choices contribute $w$ to each marginal and zero to each
cross-group pair. For a pair in the same group they contribute
$w(K-1)/(s-1)$. This cancels the missing probability in the main
sample because $b(K-1)=(1-b)(1-\xi)$. The marginal and pair totals
are exactly $q,q^2$. Retain each selected element independently with
probability $p_i/q$. Independently of the mixture, use product sampling
on $E$. This gives a feasible law for $f^{++}(p)$.

### Payoff in the main sample

With a fixed background, the expected payoff of a uniform subset of
size $j$ is concave in $j$. In a random ordering the mean next
increment can only decrease, by swapping the next two labels and
using diminishing returns. Independent thinning preserves this
concavity by conditioning on all retention marks. Therefore replacing
the count in any special block by a binomial count can only decrease
the expected payoff. After all these replacements we have product
sampling on $A$ and $E$ and the stated mixture of counts on $B$.

When the count on $B$ uses adjacent rounding, apply (11) to $B$,
the product comparison to $A$ at mean $1+(1+o(1))h/2$, and to $E$
at mean one. The total thinning error is $o(h)$ by (5), since the
unconditional marginals in this branch are $p$ and the expected
payoff is at most one. For this very partition, (14) gives
$\Theta_A=\delta,\ \Theta_B=1-\delta,\ \Theta_E=0$. By (12)
the payoff is at least
$$
 1-e^{-1}+\frac h{2e}
 \left(\delta+(1-\delta)+\frac{(1-\delta)^2}{1-\delta}\right)+o(h)
 =1-e^{-1}+\frac h e(1-\delta/2)+o(h).
 \tag{18}
$$
When the count on $B$ is binomial, the product bound gives at least
$1-e^{-1}$. As $\lambda_M=o(1)$, (18) remains a lower bound for
the main sample. The limiting comparisons hold along every further
subsequence realizing (8), so there is no choice of subsequence left
in (18).

### Payoff in the block choices

In an $A_j$ choice, thinning keeps at least a $1-o(1)$ fraction of
the value in expectation, by the same telescoping argument as in (17).
Averaged over $j$ we get at least $(1-e^{-\delta})/\delta-o(1)$.
For the uniform $K$-subset of $B$ apply (4). Its sum of probabilities
tends to $1/(1-\delta)$ and the largest tends to zero. The copy
operator therefore converges to $\exp(\Delta_B/(1-\delta))$.
The error in (5) tends to zero. Indeed, ignoring the background on
$E$, the inclusion probabilities on $B$ are $Kp_i/(Mq)\le C p_i$
for a fixed $C>1$. Further thinning by $1/C$ retains at least $1/C$
of the expected value and the resulting marginals can be increased
to $p$, so the initial value is bounded by $C$.
By (8) and (14) the limiting deficit of the comparison is
$\exp(-\Theta_B/(1-\delta))=e^{-1}$.

Finally $b\sim h$, $rw\sim\delta h$, and $wM/K\sim(1-\delta)h$.
All omitted choices have nonnegative payoff. Weighting the three lower
bounds by the mixture probabilities gives
$$
 f^{++}(p)\ge 1-e^{-1}+\frac h e
 \left[1-\frac\delta2+e(1-e^{-\delta})-(e-1)\delta\right]+o(h).
$$
The bracket is at least $1+\delta/2-e\delta^2/2>1$, contradicting
(2). This proves (1). $\square$

The positive margin in the last display is obtained under the
contradiction hypothesis (2). It does not give that explicit margin
for the infimum over all objectives.
