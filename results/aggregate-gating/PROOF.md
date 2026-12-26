# Aggregate cycle gating with action-dependent discounts

**The aggregate gate works with action-dependent discounts.** For $n\ge2$, every admissible
run satisfying the aggregate certificate with $0<\theta\le1$ takes
$$
O\!\left(\frac{n^4m^2\log n}{\theta}\right)
$$
iterations. This includes gated Howard policy iteration with the
original full-update and single-switch branches. The bound is independent
of rewards and discounts. For $n=1$ at most $m-1$ switches occur.

## Exact question and attribution

Xinyu Qiao, Jia Xu, Xue Wang and Tao Yao,
[Strongly Polynomial Multi-Switch Policy Iteration via Cycle Gating, v1](https://arxiv.org/abs/2612.19503v1)
(12 December 2026), [§8, p. 7](https://arxiv.org/pdf/2612.19503v1#page=7),
identify uniform discounting as a limitation of their aggregate result. [Table 1, p. 6](https://arxiv.org/pdf/2612.19503v1#page=6) lists the action-dependent gated Howard case as open.
The extension here addresses that limitation. The catalog's wording
differs from the paper in a consequential way.

* In [Definition 4.1, p. 3](https://arxiv.org/pdf/2612.19503v1#page=3),
  $\mathrm{(P2')}$ tests **one sum over all newly created cycles**. The catalog
  asks for a separate lower bound on each new cycle. That stronger test
  implies the paper's inequality whenever there is a new cycle.
* In [Definition 5.1, p. 5](https://arxiv.org/pdf/2612.19503v1#page=5),
  the proposal switches every improvable state to a best action, with
  fixed tie breaking. Accept the entire proposal if it creates no new
  cycle or if its aggregate mass is at least $\theta$ times the current
  maximum gain. Otherwise switch **only** the tie-broken maximum-gain
  action. Any new cycle of the fallback contains that action, so the
  executed step satisfies the certificate in either branch. The proof
  also covers imposing the catalog's test on the proposal with the same
  fallback.

The paper proves the aggregate bound for uniform discounts in Theorems
4.3(b) and 5.2. Its action-dependent result in Theorem 4.3(a) requires
every new cycle to contain the maximum-gain state. The earlier
[Post–Ye analysis](https://arxiv.org/abs/1208.5083v2) treats the
maximum-gain single switch. We give a different count of cycle events and a [path-stage estimate](paths/PROOF.md) that removes a logarithmic factor. A focused search by paper
title, identifier, gated Howard, aggregate certificate and action-dependent
discounts found no earlier extension to this gate. This is a limited
priority check.

## Model and claim

There are $n$ states and $m$ actions, at least one per state. Action
$a$ has source $i(a)$, one successor $j(a)$, reward $r_a$ and discount
$\gamma_a\in[0,1)$, including the open interval in the question.
Let $v_t$ be the value of policy $\pi_t$ and put
$$
g_t(a)=r_a+\gamma_a v_t(j(a))-v_t(i(a)),\qquad
\Delta_t=\max_a g_t(a),\qquad d_a=1-\gamma_a.
$$
A selected action has zero gain. An admissible run continues whenever $\Delta_t>0$. An admissible step switches only to
actions of positive gain and includes a maximum-gain action. The new
policy's Bellman map applied to $v_t$ increases each coordinate weakly
and some coordinate by $\Delta_t>0$. Iterating that monotone contraction
to its fixed point yields
$$
v_{t+1}\ge v_t,\qquad \sum_s(v_{t+1}(s)-v_t(s))\ge\Delta_t.
$$
Consequently no policy repeats. The finite run $\pi_0,\ldots,\pi_T$
ends at an optimal policy, since $\Delta_T=0$ is Bellman optimality.

Cycles are identified by their actions, including when actions have
parallel endpoints. Let $U_t$ be the union of the cycles present in
$\pi_{t+1}$ and absent in $\pi_t$. Since unchanged actions have zero
gain, $M_t=\sum_{a\in U_t}g_t(a)$ equals the sum over just the switches
on those cycles. We prove the following estimate **without the gate**.
$$
\boxed{\displaystyle \sum_{t=0}^{T-1}\frac{M_t}{\Delta_t}
 \le (m+1)n^2(2+\ln n).}                                      \tag{1}
$$
Under $\mathrm{(P2')}$ each step with $U_t\ne\varnothing$ contributes at least
$\theta$ to (1). The proof never assumes that the maximum-gain action
is on a cycle.

## Cycle identity and partition

For any cycle $C$ of policy $\pi_u$ and any index $t$,
$$
\sum_{a\in C}g_t(a)
 =\sum_{a\in C}d_a\big(v_u(j(a))-v_t(j(a))\big).              \tag{2}
$$
Indeed, substitute $r_a=v_u(i(a))-\gamma_a v_u(j(a))$ and use that
sources and successors have identical multisets on $C$. If $u\ge t$,
every summand on the right is nonnegative, and the sum is at most
$n\Delta_t$. In particular,
$$
g_t(a)\ge -(n-1)\Delta_t
\quad\text{for each action on any cycle at any index }u\ge t, \tag{3}
$$
since the other gains on that cycle sum to at most $(n-1)\Delta_t$.

For every action ever used on a cycle take its **last policy index**
on a cycle. Cut the timeline at these indices and at $0,T$, discarding
duplicates. This gives at most $m+1$ blocks of steps $p\le t<q$ between
successive cuts. In such a block every action in any $U_t$ occurs on a
cycle at some policy index at least $q$. Indeed its last cyclic index is
at least $t+1>p$ and cannot lie strictly between consecutive cuts.
Different actions can have different future witness cycles and indices.

## Mass at one successor in one block

Fix a block and a state $s$. Let $w_t$ be $d_a$ if $a\in U_t$ has
$j(a)=s$, and zero otherwise. The action, if present, is unique because
policy cycles are disjoint. By (2) with $u=t+1$, the contribution
at $s$ to the mass is exactly $w_t(v_{t+1}(s)-v_t(s))$. These
contributions sum over $s$ to $M_t$.

Put $D=\max_{p\le t<q}w_t$ and skip the state if $D=0$. Write
$$
R_t=D(v_q(s)-v_t(s))\quad(p\le t\le q),\qquad b_t=w_t/D\quad(p\le t<q).
$$
Then $R_t$ decreases weakly to $R_q=0$, and the contribution is
$b_t(R_t-R_{t+1})$. An action attaining $D$ lies on some cycle
at index $u\ge q$. By (2) for that cycle,
$$
R_t\le n\Delta_t\qquad(p\le t<q).                             \tag{4}
$$
There is also a bound in the opposite time direction. For $p\le f<t<q$
with $w_f>0$, let $C$ be the new cycle of $\pi_{f+1}$ whose incoming
action at $s$ has weight $w_f$. Every action of $C$ satisfies (3) at
$t$ by the partition. Applying (2) to $C$ and using $v_t\ge v_{f+1}$
gives
$$
b_f(R_{f+1}-R_t)
 = w_f(v_t(s)-v_{f+1}(s))
 \le -\sum_{a\in C}g_t(a)\le n(n-1)\Delta_t.                  \tag{5}
$$

## A finite potential

The following bound completes the estimate on a single state and block. Renumber the block from zero in the next paragraph.

Suppose $R_0\ge\cdots\ge R_T\ge 0$, $n\ge1$, $0\le b_t\le 1$, and $\Delta_t>0$ for $0\le t<T$. Assume
\[
 R_t\le n\Delta_t,\qquad
 b_f(R_{f+1}-R_t)\le n(n-1)\Delta_t\quad (0\le f<t<T).
\]
Then
\[
 \sum_{t<T} b_t\frac{R_t-R_{t+1}}{\Delta_t}\le n(2+\ln n).
\]
Define $H_0=0$ and $H_{t+1}=\max(H_t,b_t R_{t+1})$. Thus $H_t$ is the maximum of zero and the earlier products. For each $t<T$,
\[
 H_t\le n(n-1)\Delta_t+R_t\le n^2\Delta_t.
\]
Put $z_t=\min(1,H_t/R_t)$ and $y_t=\min(1,R_t/H_t)$, taking a clipped quotient to be one at zero denominator. Both lie in $[0,1]$. The first increases weakly, the second decreases weakly, and $z_tR_t=H_ty_t=\min(H_t,R_t)$. In particular $z_{t+1}\ge b_t$.

Drop the index $t$ and indicate the next step by a prime. The key decomposition is
\[
 b(R-R')\le z'(R-R')=R(z'-z)+Hy-H'y'
 \le R(z'-z)+H(y-y').
\]
Since $R\le n\Delta$, $Hy\le R$ and $H/n\le n\Delta$, division gives
\[
 \frac{b(R-R')}{n\Delta}\le z'-z+\frac{y-y'}{\max(y,1/n)}.
\]

For $0\le y\le 1$ write $v=\max(1,ny)$ and $F(y)=ny/v+\ln v$. This is nonnegative and at most $1+\ln n$. The inequality $\ln u\le u-1$ at $u=v'/v$ gives
\[
 F(y')-\frac{ny'}{v}-\ln v
 \le \frac{ny'}{v'}\left(1-\frac{v'}{v}\right)+\frac{v'}v-1
 \le 0,
\]
using $ny'\le v'$ and $v'\le v$. Thus $F(y)-F(y')\ge (y-y')/\max(y,1/n)$. Summation telescopes both terms, proving the claim.

The two hypotheses follow from (4) and (5). Summing over all states and blocks gives (1). The coefficient is [sharp under these scalar hypotheses](SHARPNESS.md).

## Steps that create no cycle

For completeness, here is the path-stage estimate of Qiao et al.,
[Lemma 4.5 and Appendix B.1](https://arxiv.org/pdf/2612.19503v1#page=9),
in direct Bellman form. Assume $n\ge2$. Consider a consecutive stretch
of steps creating no new cycles and let $b$ be the last policy index of
the stretch. Set $h_t=v_b-v_t\ge0$ and $G_t=\sum_s h_t(s)$. Every
cycle of $\pi_b$ persists throughout the stretch, with the same values.
Following $\pi_b$ from any state reaches such a cycle within $n-1$
edges. Along those edges
$h_t(i(a))=g_t(a)+\gamma_a h_t(j(a))$, so $h_t(s)\le n\Delta_t$.
Hence $G_t\le n^2\Delta_t$ and
$G_{t+1}\le(1-1/n^2)G_t$.

For $t<b$ take $s$ with $h_t(s)\ge G_t/n>0$. Follow $\pi_t$ from
$s$ to its first cyclic state $z$. Now the recurrence on this path is
$h_t(i(a))=-g_b(a)+\gamma_a h_t(j(a))$. Thus
$$
h_t(s)\le h_t(z)+\sum_{a\text{ on this path}}\max\{0,-g_b(a)\}.
$$
Among at most $n$ terms, one is at least $G_t/n^2$. If it is a path
term, every later policy of the stretch selecting that action has gap
at least $G_t/n^2$ by the same recurrence and nonnegativity. If it is
$h_t(z)$, every policy retaining that cycle has the same gap at $z$.
After $1+\lceil 2n^2\ln n\rceil$ further steps the stretch has ended
or the total gap is strictly below $G_t/n^2$. The identified action
or cycle then disappears for the rest of the stretch. At most $m$
actions and $n$ initial cycles can disappear this way. Thus a stretch
has length $O(n^2m\log n)$.

By (1) there are $K\le (m+1)n^2(2+\ln n)/\theta$ cycle events.
For the maximum stretch length $L$ (zero if all steps create cycles),
the witness count gives $L<(m+n+1)(1+\lceil 2n^2\ln n\rceil)$.
There are at most $K+1$ stretches, so $T\le K+(K+1)L$. This already yields a polynomial iteration bound. The [log-free path argument](paths/PROOF.md#a-log-free-bound-for-all-steps-in-a-path-stage) sharpens the stretch bound to $L\le n(n-1)m$, proving the stated estimate. If $n=1$, every action is a self-loop of fixed value
$r_a/(1-\gamma_a)$, and each switch increases that value strictly.

## Exact check of the two branch rules

Take $\theta=1$ and states $0,1,2,3,4$. Initially every state uses a
zero-reward self-loop of discount $1/2$ except state $3$, whose only
action goes to $2$ with reward zero and discount $3/4$. The only
additional actions, given as (source, successor, reward, discount), are
$$
(0,1,1,1/2),\qquad (2,3,3/5,1/3),\qquad (4,4,2/5,9/10).
$$
The initial values vanish. Howard proposes all three actions. Its
maximum gain $1$ is on a path, and the new cycles have masses $3/5$
and $2/5$. Their sum passes exactly, whereas the per-cycle test would
switch only state $0$. The full update gives values
$(1,0,4/5,3/5,4)$. On the two-cycle, (2) gives
$(2/3)(3/5)+(1/4)(4/5)=3/5$. In particular the retained action
from $3$ to $2$ contributes to the exit-weighted sum even though its
old gain is zero. The new self-loop contributes $(1/10)4=2/5$.

## Scope

The argument allows real rewards and discounts for the iteration count.
For the paper's rational inputs and a rational threshold, a gated Howard
step takes $O(m+n)$ arithmetic operations and comparisons. Evaluate the
cycles and their incoming trees, scan the gains, and find and sum the
new cycles of the full proposal. The usual cycle formula uses a sum of
at most $n$ discounted rewards divided by one minus a product of at most
$n$ discounts. Thus the values, gains and sums of at most $n$ gains have
polynomial bit length when evaluated afresh with reduced rational
arithmetic, as in [Appendix A](https://arxiv.org/pdf/2612.19503v1#page=9).
This yields strong polynomiality when $1/\theta$ is polynomially bounded
in $n,m$. Neither unrestricted Howard iteration nor stochastic
transitions are covered.
