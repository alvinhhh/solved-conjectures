# Comparing the law with copies of an optimal set

Fix a nonnegative monotone submodular function $f$, normalized by
$f(\varnothing)=0$ and $f^+(p)=1$. Choose a set law $P$ with these marginals
and $\mathbb E_P f=1$. We compare the law constructed in the
[lifting argument](LIFT.md) with unions of independent samples from $P$.
This uses the copy comparison of
[Reperta Laboratory and Jehu Lara, §7, Lemma 16](https://hexagonmath.org/pdf/2612.07678v1).
We must keep track of the bin in which each copy is used.

Let $B$ consist of the light bins and the single heavy bin $h$, even when
one or more of these bins are empty. Write $D=1-f$. For
$k\in\mathbb N_0^B$ take $k_b$ independent samples from $P$ for each
$b$, retaining only the elements of bin $b$ from each sample. All
samples in different bins are independent too. Let $U_k$ be their
union and set
$$
 g(k)=\mathbb E D(U_k),\qquad
 \Delta_b g(k)=g(k+e_b)-g(k).
$$
Then
$$
 g(0)=1,\qquad |g(k)|\le1+|k|_1,\qquad
 \Delta_b g(k)\le0,\qquad g(k)+\sum_{b\in B}\Delta_b g(k)\le0. \tag{1}
$$
The growth bound follows from subadditivity and the unit expectation of
each unrestricted sample. For the last inequality fix the current union
$U$. For a fresh sample $V\sim P$, the sum of the separate gains from
adding $V\cap C_b$ to $U$ dominates the gain from adding all of $V$, by
diminishing returns. Its expectation is therefore at least $1-f(U)$.
Only the separate expectations occur in this sum, so using the *same*
$V$ here gives exactly the desired inequality after averaging over $U$.

## One draw at a time

For a fixed set $U$, put $d_i(U)=f(U\cup\{i\})-f(U)$. A fresh light draw
from bin $b$ increases the expectation by
$$
 \frac1{\lambda_b}\sum_{i\in C_b}p_i d_i(U)
 \ \ge\ \frac1{\lambda_b}\,\mathbb E_P[f(U\cup(V\cap C_b))-f(U)].
$$
The inequality holds because the gain of a union is at most the sum of
the separate gains. Thus we can replace the draw by a copy restricted to
$b$ with probability $1/\lambda_b$, and by nothing otherwise, to obtain
a lower bound. Here $\lambda_b\ge1$ for large $n$. Conditional on the
draw counts, the other draws are independent of the one being replaced.
Holding their union fixed proves the comparison at each replacement.
This applies both to the $L_b$ original draws and to the independent
$\operatorname{Pois}(d_b)$ extra draws of the lifting argument. The
weight $\phi(L)$ is nonnegative and stays fixed during the replacements.

For the heavy coordinates put $\tau=1+\varepsilon A/2$. For $i\in C_h$,
$$
 1-e^{-\tau p_i}\le p_i
$$
since $-\log(1-p_i)\ge p_i+p_i^2/2\ge\tau p_i$ when $p_i<1$, and the
endpoint is immediate. By monotonicity we may first decrease the heavy
product probabilities to the left side. This product set is the limit
of the union of $M$ independent draws, each selecting $i\in C_h$ with
probability $\tau p_i/M$ and otherwise selecting nothing. Indeed for
any $J\subseteq C_h$ the probability of avoiding $J$ tends to
$\exp(-\tau\sum_{i\in J}p_i)$, which determines the limiting law by
inclusion–exclusion. For fixed $n$ and large $M$ the preceding one-draw
argument replaces each draw by a restricted copy with probability
$\tau/M$. Taking $M\to\infty$ gives a Poisson number of copies of
mean $\tau$. This limit is taken on a fixed finite ground set, where
$f$ is bounded.

## The deficit

Set $x_h=\varepsilon A/2$ and $x_b=d_b/\lambda_b$ on light bins.
Conditional on $L$, the copy counts are independent with laws
$$
 \operatorname{Bin}(L_b,1/\lambda_b)+\operatorname{Pois}(x_b)
 \quad(b\ne h),\qquad \operatorname{Pois}(1+x_h)\quad(b=h).
$$
The two summands are independent by Poisson thinning of the extra draws.
Write $\Gamma_x(L)$ for the expectation of $g$ at these counts. The central
measure has mass $1-\omega$ and the remaining branch contributes
nonnegative payoff. Consequently
$$
 1-\mathbb E_Q f\ \le\ \omega+\mathbb E[\phi(L)\Gamma_x(L)]. \tag{2}
$$
In particular, the cost of discarding the remaining branch is $\omega$.
It survives division by $\varepsilon$ with the other parameters fixed.
The [count expansion](EXPANSION.md) keeps this cost until the final limit.
