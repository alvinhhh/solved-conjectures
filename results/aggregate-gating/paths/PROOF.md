# Full updates, failed gates and path stages

For deterministic policy iteration with $n\ge2$ states and $m$ actions, a stage creating no new cycle has at most $n-1$ full Howard steps, even if they are separated by failed proposals and single switches. This bound is sharp. Counting **all** executed steps, the stage has length at most $n(n-1)m$ for arbitrary discounts, and $O(nm\log n)$ when the selected path discounts are at least $1-1/(2n)$. The latter yields $O(n^2m^2\log^2 n/\theta)$ iterations for the uniform-discount aggregate gate, including the case of smaller discounts by a separate estimate.

The [cubic lower bound and separation](CUBIC.md) use a common discount, at most two actions per state and no parallel actions. On these inputs the aggregate gate takes $\Theta(n^3)$ iterations while unrestricted Howard and the cycle-veto anchored rule each take $\Theta(n)$. A shorter example at the end of this note forces $\Theta(n^2)$ rejections in a single stage with no cycle event anywhere.

## Setting and attribution

Consider the deterministic discounted model of Xinyu Qiao, Jia Xu, Xue Wang and Tao Yao, [Strongly Polynomial Multi-Switch Policy Iteration via Cycle Gating, v1](https://arxiv.org/abs/2612.19503v1), [Lemma 4.5 and Definition 5.1](https://arxiv.org/pdf/2612.19503v1#page=4). At each step the full proposal uses a best action at every state, retaining the selected action when already best. It is executed if it introduces no cycles or if the sum of gains on the newly proposed cycles is at least $\theta\Delta_t$, where $\Delta_t$ is the largest action gain and $0<\theta\le1$. Otherwise only a maximum-gain switch is executed. Cycles are identified by actions. A path stage here means any interval $[a,b)$ of executed steps creating no new cycles. A failed proposal can occur inside such a stage. Throughout, $e:i\to j$ is an action of reward $r_e$ and discount $\gamma_e\in[0,1)$. The gain is $g_t(e)=r_e+\gamma_e v_t(j)-v_t(i)$. An admissible update switches only to improving actions and includes a maximum-gain action. The estimates below also allow extra switches of zero gain when explicitly relying just on monotonicity and the maximum-gain improvement. All counted iterations have $\Delta_t>0$.

## Propagation through interleaved steps

Write $v_t$ for the policy values and $B$ for the Bellman maximum operator. Let $n$ count the states and $m$ count all actions. Values are nondecreasing throughout the run, since each executed policy map applied to the old vector dominates it and iteration converges to the new value vector. In particular $v_t\le v_b$ for $a\le t\le b$. Every full step satisfies $v_{t+1}\ge Bv_t$. Every other step preserves every coordinate already equal to $v_b$.

Every cycle of the last policy $\pi_b$ persists throughout the stage. The states on those cycles have their final values already at time $a$. For each state $s$, let $d(s)$ be its distance along $\pi_b$ to the first state where $v_a=v_b$, counting distance zero at such a state. One may stop also at a source whose final action has discount zero, counting that final edge as one. Let $D=\max_s d(s)\le n-1$.

**Theorem.** At most $D$ full Howard steps occur in the entire stage, including any interleaving of nondecreasing updates. More generally, after $k$ full steps every state with $d(s)\le k$ has its final value.

Indeed, for the final action $e:s\to u$, if $v_t(u)=v_b(u)$ or $\gamma_e=0$, then on a full step
$$
 v_b(s)\ge v_{t+1}(s)\ge (Bv_t)(s)\ge r_e+\gamma_e v_t(u)=v_b(s).
$$
Induction gives the assertion. Once $v_t=v_b$, no further strictly improving step can precede $b$. For $K$ executed cycle events the total number of full steps creating no cycles is at most $(n-1)(K+1)$. If $R$ counts failed proposals whose fallback creates no cycle, then the entire run has at most $n(K+1)-1+R$ steps.

The bound $n-1$ is attained. State $0$ has a zero-reward self-loop. Every state $i=1,\ldots,n-1$ starts with a zero-reward self-loop and can instead go to $i-1$, collecting reward $1$ if $i=1$ and zero otherwise. All discounts are $1/2$. In step $i$ only state $i$ improves. All proposals are accepted, and no new cycle appears. This is the same propagation principle as the linear lower bound in [Qiao et al., Appendix D.6](https://arxiv.org/pdf/2612.19503v1#page=14).

## What rejection can simulate

Take any finite prefix of maximum-gain single-switch iteration in which the full proposals and the executed switches both create no new cycles. Add one isolated state with a selected zero-reward self-loop and an alternative self-loop of reward $\varepsilon$, where $0<\varepsilon<\theta\min_t\Delta_t$ over the prefix. Both actions may use the original uniform discount if there is one. Each proposal now introduces just the alternative self-loop, whose gain is $\varepsilon$. The gate rejects it, and the fallback executes the original maximum-gain switch. Induction reproduces the entire prefix with the same values on the original states. When the original prefix ends at optimality the next update accepts the isolated loop, since its gain is then the global maximum. Thus even a single repeatedly proposed cycle can force an entire single-switch computation on an acyclic network with fixed sinks.

## A log-free bound for all steps in a path stage

This estimate applies to any rule whose executed steps are monotone and increase the sum of values by at least $\Delta_t$, including every fallback and every admissible multi-switch step. Define
$$
 h_t=v_b-v_t,\qquad H_t=\max_s h_t(s),\qquad G_t=\sum_s h_t(s).
$$
For $a\le t<b$ one has $0<H_t\le D\Delta_t$. Expand along the final policy to the first state already exact at $a$, using $h_t(i)=g_t(e)+\gamma_e h_t(j)$ for each final edge $e:i\to j$. The distance convention for a zero discount permits the same expansion.

Attach one positive number $q_e=(-g_b(e))_+$ to each action for which this is positive. For each cycle $C$ of $\pi_a$ attach $q_C=\max_{s\in C} h_a(s)$ if positive. These numbers form a multiset $Q$. There are at most $m-n$ action entries because the $n$ final actions have zero gain. For any $t$, follow $\pi_t$ from a state to its first cyclic state. Each edge on the path obeys
$$
 h_t(i)=-g_b(e)+\gamma_e h_t(j).
$$
Thus any positive $q_e$ on the path is at most $h_t(i)\le H_t$, and each such edge occurs at most once. The terminal cycle was present initially and keeps its initial values, so $q_C\le H_t$ there as well. Dropping negative terms and discounts yields
$$
 H_t\le\sum_{q\in Q:\ q\le H_t} q,\qquad
 G_t\le n\sum_{q\in Q:\ q\le H_t} q.                         \tag{1}
$$

Use $z_t=1/H_t$ for $a\le t<b$ and $z_{a-1}=0$. This sequence is nondecreasing. Summation by parts, using $G_b=0$, gives
$$
\begin{aligned}
 b-a &\le D\sum_{t=a}^{b-1}(G_t-G_{t+1})z_t
 = D\sum_{t=a}^{b-1}G_t(z_t-z_{t-1})\\
 &\le nD\sum_{q\in Q}q\sum_{t:\,H_t\ge q}(z_t-z_{t-1})
 \le nD|Q|.
\end{aligned}
$$
The inner sum telescopes over a prefix and is at most $1/q$. Empty stages require no division. Each positive cycle entry requires a different initial action absent from $\pi_b$, so $|Q|\le (m-n)+\min(n,m-n)\le m$. This removes one $\log n$ from the general path estimate of [Qiao et al., Lemma 4.5 and Appendix B.1](https://arxiv.org/pdf/2612.19503v1#page=9) and [Post and Ye](https://arxiv.org/abs/1208.5083v2). No lower bound on any discount is used.

In fact $n$ in the sum bound may be replaced by the number of states with $h_a>0$, since the others contribute nothing. The upper bound on $|Q|$ can count just the actions appearing in the stage.

## Path actions with varying discounts

The next estimate allows a few path actions to have arbitrary discounts. No cycle discounts enter its hypothesis. For some $0\le\rho<1$, suppose at each step $t$ of the stage one can omit at most $p$ current path actions so that the others satisfy
$$
 \sum_{e:i\to j\ \mathrm{remaining}}(1-\gamma_e)h_t(j)\le\rho H_t.      \tag{2}
$$
The omitted actions may change from step to step. For example, take $\rho=1/2$ and let $p$ be the maximum number of simultaneously selected path actions with $1-\gamma_e>1/(2n)$. If every path action has $1-\gamma_e\le1/(2n)$, take $p=0$.

**Theorem.** For a nonempty stage of depth $D$,
$$
 b-a\le \frac{nm}{1-\rho}\,(p+2+\ln D).                         \tag{3}
$$
The result applies to arbitrary admissible simultaneous switches. The idea of accounting for several actions at once is related to the single-switch analysis of [Hansen, Kaplan and Zwick](https://doi.org/10.1137/1.9781611973402.63). Here a clipped distance on the state values gives the estimate directly.

**Clipped distances.** The state labels $h_t(s)$ include $0$ and $H_t$. The gap between consecutive distinct labels is at most $\Delta_t$, since along a final-policy path from a maximum to zero each downward jump is at most $\Delta_t$. Any connected graph on the labels, allowing repeated labels, has total edge length at least $H_t$ if lengths are clipped to $\min(\Delta_t,|x-y|)$. Indeed, remove edges longer than $\Delta_t$ before clipping. Removing $k$ edges leaves at most $k+1$ components. The sum of the spans of their label intervals is at most the total remaining length. The union of these intervals leaves at most $k$ gaps between $0$ and $H_t$, each of size at most $\Delta_t$. This proves the claim.

Join each noncyclic state to its current successor and each cyclic state to an extra zero vertex. This graph is connected. For a path edge $e:i\to j$ its clipped length is at most
$$
 \min(\Delta_t,|g_b(e)|)+(1-\gamma_e)h_t(j),
 \qquad |g_b(e)|=|\gamma_e h_t(j)-h_t(i)|\le H_t.
$$
Use just $\Delta_t$ for each omitted edge. Cyclic states have unchanged values since the start of the stage. Let $Q'$ be the multiset of all nonzero $|g_b(e)|$ and all positive $h_a(s)$ of initially cyclic states. Count each contributing action and state separately, including repetitions of equal numbers. There are at most $m-n+n=m$ entries. The clipped distance bound and (2) give
$$
 (1-\rho)\frac{H_t}{\Delta_t}
 \le p+\sum_{q\in Q':\ q\le H_t}\min(1,Dq/H_t).                 \tag{4}
$$

**Summation.** Set $L_t=G_t-G_{t+1}\ge\Delta_t$. The previous summation by parts gives $\sum_t L_t/H_t\le n|Q|\le nm$. For a fixed $q>0$ let
$$
 f_q(x)=
 \begin{cases}
  1/q & 0\le x\le q,\\
  1/x & q<x\le Dq,\\
  Dq/x^2 & x>Dq.
 \end{cases}
$$
This nonincreasing function dominates $\mathbf 1_{x\ge q}\min(1,Dq/x)/x$ for positive $x$. Since $G_t/n\le H_t$, it follows that
$$
 \sum_t L_t f_q(H_t)
 \le \sum_t\int_{G_{t+1}}^{G_t} f_q(u/n)\,du
 \le n\int_0^\infty f_q(x)\,dx=n(2+\ln D).
$$
Multiply (4) by $L_t/H_t$ and sum to obtain (3).

## Size of the executed switches

The estimates also quantify the effect of taking a large set of switches, as asked in [Qiao et al., §8](https://arxiv.org/pdf/2612.19503v1#page=7). Write $F_t$ for the switches actually taken, and let
$$
 \sigma_t=\frac{\sum_{e\in F_t}g_t(e)}{\Delta_t}.
$$
Policy evaluation gives $L_t\ge\sum_{e\in F_t} g_t(e)$ by applying the new policy map to $v_t$ once and then using monotonicity. In a nonempty stage of admissible updates, each term $\sigma_t$ is at least one since a maximizing action is switched. This direct gain condition holds in both gated branches. It is stronger than $L_t\ge\Delta_t$ alone. The two proofs above give
$$
 b-a\le\sum_{t=a}^{b-1}\sigma_t
 \le \sum_{t=a}^{b-1}\frac{L_t}{\Delta_t}
 \le \min\left\{nD|Q|,\frac{nm}{1-\rho}(p+2+\ln D)\right\}.
$$
The first upper bound uses $1/\Delta_t\le D/H_t$, and the second is exactly what follows on multiplying (4) by $L_t/H_t$. Thus if every executed block in a stage takes at least $r$ switches of gain at least $\alpha\Delta_t$, divide the stage bound by $r\alpha$. The same division bounds just the number of such blocks if they occur intermittently. This argument counts **executed** switches. The [cubic example](CUBIC.md) has $\Omega(n^3)$ rejected proposals each containing $\Omega(n)$ switches of gain at least $0.4\Delta_t$.

## Consequences for a complete run

For $n\ge2$ let $K$ be the number of executed updates creating at least one cycle. The path-stage results give
$$
 T\le K+(K+1)\min\left\{n(n-1)m,\,
             \frac{nm}{1-\rho}(p+2+\ln(n-1))\right\}.            \tag{5}
$$
Here $p,\rho$ may be any uniform bounds in (2) across the stages. The term $n(n-1)m$ requires no extra assumption. Write $M_t$ for the sum of gains on the union of newly created cycles of the executed update. A fallback creating a cycle puts its maximum-gain action on that cycle, so the aggregate certificate covers the actual update in either branch. In particular, **conditional on the [separate aggregate mass estimate](../PROOF.md)** $\sum_t M_t/\Delta_t\le (m+1)n^2(2+\ln n)$ for action-dependent discounts, the certificate $M_t\ge\theta\Delta_t$ at every event gives
$$
 T=O(n^4m^2\log n/\theta).
$$
Using $\rho=1/2$ and the exceptional path count above gives also
$T=O(n^3m^2\log n\,(p+\log n)/\theta)$. Independently of (2), the number of accepted full updates, counting those that create cycles as well, is at most $n(K+1)-1$, hence $O(n^3m\log n/\theta)$ under the same mass estimate. Failed proposals which actually create cycles via the fallback belong to $K$.

**Uniform discounts.** The following consequence needs no action-dependent mass estimate. Under $\gamma_e=\gamma$ the aggregate gate gives
$$
 T=O(n^2m^2\log^2 n/\theta)
$$
for every admissible run satisfying the aggregate certificate. This improves the bound in [Qiao et al., Theorem 4.3(b)](https://arxiv.org/pdf/2612.19503v1#page=3) by a factor of $n$. For $d=1-\gamma\le1/(2n)$ take $p=0$, $\rho=1/2$ and use their [Lemmas 4.6 and C.1](https://arxiv.org/pdf/2612.19503v1#page=11), giving $K=O(nm\log n/\theta)$.

For completeness the same integral calculation gives the needed uniform cycle count without a separate elimination lemma. Use the optimal endpoint $v_*$ for the entire run and define $h_t,H_t,G_t,L_t$ with that endpoint. Write $q_e=-g_*(e)\ge0$. For every $t$ with $H_t>0$ there is a positive number $u$ in the fixed multiset of all $q_e$ and $q_e/(nd)$ such that
$$
 u\le H_t\le 2n^2 u.
$$
Indeed, follow the current policy from a maximum-gap state. If a path action has $q_e\ge H_t/(2n)$, use $u=q_e\le H_t$. Otherwise the first cyclic state has gap at least $H_t/2$ by expansion along the path. On its cycle $C$, summing $h_t(i)=q_e+\gamma h_t(j)$ gives $\sum_{e\in C} q_e=d\sum_{s\in C}h_t(s)$. Some $q_e$ on $C$ therefore lies in $[dH_t/(2n),ndH_t]$, as required.

For each such $u$ use the nonincreasing function $1/u$ on $[0,u]$, $1/x$ on $(u,2n^2u]$, and zero above $2n^2u$. Their sum at $H_t$ is at least $1/H_t$. Integrating as above gives $\sum_t L_t/H_t\le2nm(1+\ln(2n^2))$. At a maximum-gap state its optimal action gives $\Delta_t\ge dH_t$. On every newly created cycle, summing the value differences along its new actions gives that cycle's gain mass as $d$ times the sum of its state value increases. Disjointness and monotonicity give $M_t\le dL_t$. Consequently
$$
 \sum_t M_t/\Delta_t\le 2nm(1+\ln(2n^2)).
$$
The aggregate certificate gives the asserted cycle count.

For $d>1/(2n)$ the entire run, even without a certificate, takes at most $nm(1+\ln(1/d))/d$ steps. In the same notation, at a state of maximum gap the currently selected action $e$ has $q=-g_*(e)\in[dH_t,H_t]$. For each positive $q=-g_*(e)$ use the function $f(x)=1/q$ on $[0,q]$, $f(x)=1/x$ on $(q,q/d]$, and zero above $q/d$. Thus $1/H_t$ is bounded by the sum of these functions at $H_t$. Each contributes at most $n(1+\ln(1/d))$ to $\sum_t L_t/H_t$ by the same integral argument as in (4). Since $L_t\ge dH_t$, the claimed bound follows. This argument also works with $d=\min_e(1-\gamma_e)>0$ for different discounts.

**Few cycles.** Let $N$ count simple cycles of the transition graph by their actions. For strictly improving switches $K\le N$ by [Qiao et al., Lemma G.1 and Proposition G.2](https://arxiv.org/pdf/2612.19503v1#page=15). A broken cycle cannot recur because the value of a source that switched on it strictly exceeds its fixed cycle value. Thus (5) gives $O((N+1)n^2m)$ iterations for arbitrary discounts even without a gate. Under a common discount the two cases above give
$$
 T=O\big((N+n)nm\log n\big)
$$
without a gate. In particular for $m=O(n)$ and $N=O(n)$ the upper bound is $O(n^3\log n)$. The [lower-bound family](CUBIC.md) has exactly $k+1$ simple cycles, all vertex-disjoint, with every strongly connected component of cycle rank at most one. It attains $\Omega(n^3)$, leaving a factor of $\log n$ on this class.

## Dependence on parallel actions

Gated Howard always chooses a best action at the source of each switch, including a rejected proposal's fallback. This allows a second bound which is linear in the total number of actions for fixed $n$. Write $P$ for the number of distinct ordered source-successor pairs among all actions, so $P\le\min(m,n^2)$.

For a fixed pair $(i,j)$, the preferred action within the pair maximizes the affine function $r_e+\gamma_e x$ at $x=v_t(j)$, with a fixed tie order. Each action wins on an interval, possibly empty or a point, by intersecting its strict or weak affine comparisons with the other actions. Since $v_t(j)$ never decreases, there are at most $m_{ij}-1$ changes of winner in this pair over the run, where $m_{ij}$ is its number of actions. Every switched-in action is the current winner of its pair.

Split the path steps into the at most $K+1$ intervening stages, excluding the $K$ cycle events. For a stage $I$ let $A_I$ be the number of distinct actions used by all policies of the stage, including both endpoints. At most $n$ are present initially. Further distinct actions have to be switched in. Counting one winner per pair per stage and all within-stage winner changes gives
$$
 \sum_I (A_I-n)\le P(K+1)+(m-P)=m+PK.
$$
In the log-free proof one has $|Q_I|\le 2(A_I-n)$, since only used actions need be counted and a disappearing initial cycle requires one distinct action absent at the end. Consequently
$$
 T\le K+2n(n-1)(m+PK).                                      \tag{6}
$$
This applies to the specified tie-broken full and fallback branches. With the separate action-dependent mass estimate it yields $O(n^4 m P\log n/\theta)$ iterations, in particular $O(n^6m\log n/\theta)$ even for arbitrarily many parallel actions.

With a common discount, the best action within a pair is a fixed maximum-reward action. Retain one such tie-broken winner per pair and the initial policy. Every proposal and every executed policy in the specified gated run is preserved by this reduction. Thus its uniform-discount bound may use $m\le n+P\le2P$ after reduction, giving $O(n^2P^2\log^2 n/\theta)$ iterations irrespective of the number of parallel actions.

## A quadratic stage consisting entirely of rejected proposals

For every even $k\ge2$ and every $0<\theta\le1$ there is an instance with $O(k)$ states, at most two actions per state, a uniform discount, and nonnegative rewards on which the gate rejects the same single proposed cycle on **every** iteration. Exactly $k^2+2k+1$ single-switch iterations occur, including the last one. The algorithm reaches optimality without ever creating a cycle. This sharpens the linear worst-case lower bound for the gated rule in [Qiao et al., §8 and Appendix D.6](https://arxiv.org/pdf/2612.19503v1#page=7). A quadratic lower bound for Dantzig's rule on shortest paths is due to [Hansen, Kaplan and Zwick, SODA 2014](https://doi.org/10.1137/1.9781611973402.63). The construction below includes the proposed-cycle test and its disappearance.

Set
$$
 \gamma=1-\frac1{8(k+1)},\quad \delta_i=4^{-i}\ (0\le i\le k),
 \quad s=\delta_k/4,\qquad
 0<\varepsilon<\min\{\theta s,(1-\gamma)\gamma s\}.
$$
All actions have discount $\gamma$. Use a sink with a zero-reward self-loop. State $z$ has two actions to the sink of rewards $0,s$, initially the first. A guard state initially goes to $z$ for reward zero and can instead take a self-loop of reward $\varepsilon$.

Two disjoint chains with heads $A,B$ have $k$ links each, ending at $z$. Each link has two actions to the next state. The initial reward is zero except for both actions' common bonus of $1$ at the head $B$. The alternative adds a positive increment as follows. For each round $i=1,\ldots,k$ assign two successive unused links of chain $A$ when $i$ is odd and of chain $B$ when $i$ is even, proceeding from the heads. On an assigned link at depth $j$ from its head, starting at depth zero, set the increment to
$$
 c_{i,j}=\frac{\delta_{i-1}+\delta_i}{2\gamma^j}
        =\frac{5\delta_i}{2\gamma^j}.
$$
Finally $k$ follower states each choose between $A$ and $B$ with zero reward, initially choosing $B$. No action leads into a follower.

The current leader starts ahead by $\delta_0$ at $B$. Each unused link has gain exactly its increment, independently of all other link choices. By Bernoulli's inequality $\gamma^k>7/8$, so both increments in round $i$ exceed every later increment. The first switch in round $i$ raises the trailing head by $5\delta_i/2<\delta_{i-1}$ and the second raises it by the same amount, giving it a lead $\delta_i$. Now every follower has gain $\gamma\delta_i$, larger than all the remaining link gains since
$$
 \frac{5\delta_{i+1}}{2\gamma^j}
 \le \frac{5\delta_i}{8\gamma^{k-1}}<\gamma\delta_i.
$$
The gain also exceeds $s$. Thus every follower switches before any further link changes. This proves the order by induction, with arbitrary tie breaking among followers. After all rounds, changing $z$ increases both heads by the same amount and leaves follower choices optimal.

Until that final switch the guard's selected value is zero. Its alternative is the only new cycle of every full proposal and has mass $\varepsilon<\theta s\le\theta\Delta_t$. Every proposal is therefore rejected, including the one when $z$ switches. The guard's selected value then becomes $\gamma s$ and its self-loop has gain $\varepsilon-(1-\gamma)\gamma s<0$. All other states are optimal. The count is $2k$ link switches, $k^2$ follower switches and one switch at $z$, on $3k+3$ states and $6k+5$ actions. All rewards can be rational, since a sufficiently small rational $\varepsilon$ suffices. For rational $\theta$, taking $\varepsilon=\theta(1-\gamma)\gamma s/2$ gives polynomial encoding length.


## Scope

The action-dependent stage result is unconditional. Its full-run bound above uses a separate cycle estimate. The cubic family leaves a logarithmic gap for the sparse, few-cycle class under a common discount and a larger gap for unrestricted transition graphs. The quadratic all-rejection example and the sharp full-step chain are checked in [check.py](check.py). The same script checks a full step followed by a rejection and another full step, a rejection whose fallback creates a different cycle, and the depth, loss and clipped-distance inequalities on 98 nonempty path stages from 96 fixed-seed small runs. The exact three-rule comparison is checked in [binary.py](binary.py). Both scripts use only the Python standard library. Run `python3 -B check.py` and `python3 -B binary.py` in this directory. The finite tests supplement the proofs.
