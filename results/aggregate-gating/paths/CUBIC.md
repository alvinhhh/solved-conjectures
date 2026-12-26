# Cubic lower bound for gated Howard iteration with a uniform discount

**Theorem.** For every even $k\ge2$ and every $0<\theta\le1$, a deterministic instance with $n=19k-5$ states, $m=38k-17$ actions, at most two at every state, no parallel actions and a common discount $0<\gamma<1$ takes exactly
$$
 \boxed{\qquad k(k^2+4k)+4k-3\qquad}
$$
updates under [Qiao, Xu, Wang and Yao, Definition 5.1](https://arxiv.org/pdf/2612.19503v1#page=5). Of these, $k(k^2+4k)$ are actual rejections followed by one maximum-gain switch. Exactly $k$ full updates create a new cycle, and exactly $3(k-1)$ further full updates create none. Thus the rule has an $\Omega(n^3)$ lower bound even for $\theta=1$ and $m=O(n)$. Each full proposal on the gated run contains at most one new cycle. The count is independent of tie breaking. Varying the threshold on a fixed member of this family gives $\Theta(n^2)$ distinct iteration counts. On the same inputs, unrestricted Howard takes $4k-3$ steps and the cycle-veto anchored rule takes $5k-3$.

[Qiao et al., §8 and Appendix D.6](https://arxiv.org/pdf/2612.19503v1#page=14) give a linear lower bound. [Hansen, Kaplan and Zwick](https://doi.org/10.1137/1.9781611973402.63) give a quadratic lower bound for Dantzig pivots on shortest paths. The construction below reuses the same quadratic sequence of path switches $k$ times. A separate acyclic network controls when each two-cycle first appears in the full proposal. Three full steps between successive sequences restore the initial path choices.

## Costs and parameters

Write $x=-v$ and use costs $c=-r$. An action from $s$ to $u$ offers $c+\gamma x(u)$, with gain $x(s)-c-\gamma x(u)$. A full proposal minimizes offers at all states, retaining any selected minimizer. Accept it if it creates no new cycle or if the gains on its new cycles sum to at least $\theta$ times the maximum gain. Otherwise execute only one maximum-gain switch.

Take any rational $0<\eta\le\theta/1000$. Define
$$
 d=\frac{\eta}{1000 k^2 100^{4k}},\qquad \gamma=1-d,\qquad
 U_j=1-4kjd\quad(0\le j\le k),\qquad
 W_i=\eta\,100^{-i},\qquad w_i=dW_i.
$$
In particular
$$
 W_i\ge 1000 k^2 d\quad(0\le i\le 4k),\qquad
 U_k>0.999,\qquad \gamma^{2k+2}>0.999.
$$
The last inequality follows from Bernoulli's inequality. For rational $\theta$ take $\eta=\theta/1000$. Every coefficient then has bit length polynomial in $k$ and the encoding length of $\theta$.

A sink has a single zero-cost self-loop. A constant offer denotes an action of that cost to the sink. In an offer formula a state symbol denotes its current cost. Every action, including each self-loop, has the common discount $\gamma$.

## Two chains and their followers

States $X,Y$ defined below will both have cost $U=U_{j-1}$ during phase $j$. Two chains have states $A_0,\ldots,A_{2k}$ and $B_0,\ldots,B_{2k}$. Each terminal $S_{2k}$, $S\in\{A,B\}$, has just the offer $\gamma Y$. Order the $4k$ nonterminal links in $k$ rounds. In round $i$ take the next four unused links, in order from the head, of chain $A$ for odd $i$ and chain $B$ for even $i$. Number the links $r=1,\ldots,4k$ in this order.

For the link numbered $r$ at $S_l$, set $a_r=rd/(100 k^2)$ and $b_{S,l}=-2d$ at $B_0$, zero everywhere else. Its two offers are
$$
 b_{S,l}+\gamma X \quad \text{(direct, initially selected)},\qquad
 b_{S,l}+a_r+\gamma S_{l+1} \quad\text{(along the chain)}.
$$
There are $k$ followers with offers $\gamma A_0,\gamma B_0$, initially choosing $B_0$. No action leads to a follower.

**Path calculation.** Suppose $X=Y=U$ stays fixed, all links start direct, and the algorithm takes maximum-gain single switches while the paths improve. As long as the along-chain choices form prefixes in the two chains, each unused link has gain
$$
 \gamma d U-a_r>0.9d.
$$
Indeed, its successor is direct or terminal, of cost $\gamma U$. Thus the unused links have strictly decreasing gains in the prescribed order. A used link stays better than its direct offer as its successor's cost only decreases. Followers do not affect those gains. Consequently the links switch in order, possibly interleaved with followers.

If $p$ links of a chain have switched, its head has cost
$$
 b_{S,0}+\gamma^{p+1}U+E_S,\qquad 0\le E_S\le 2k\max_r a_r=0.08d,
$$
by expansion, including when $p=2k$. At the start and after every even round, the prefixes are equal in length, so $B_0$ leads (has smaller cost) by at least $1.92d$. After an odd round, the prefix of $A$ is longer by four. If the shorter length is $p$, the lead of $A_0$ is at least
$$
 \gamma^{p+1}U(1-\gamma^4)-2d-0.08d
 \ge 4\gamma^{2k}U d-2.08d>1.9d.
$$
At each round boundary any follower still choosing the more expensive head has gain greater than $d$, while every remaining link gain is less than $d$. During that round only the initially trailing head improves, so the preferred head changes only once, with retention at a possible tie. Every follower therefore switches exactly once per round and does so before the next round starts. The paths take $k^2+4k$ switches in total. At every such step the maximum gain is greater than $0.9d$, including any last followers after the final link. The chains finish pointing to their terminals and the followers to $B_0$.

## An acyclic network that delays cycle proposals

At each level $0\le i\le 4(k-1)$ use states $P_i,Q_i$. The two level-zero offers are constants $w_0$ and $0$, respectively. At level $i>0$ the offers are
$$
\begin{array}{c|cc}
 &\text{target }P_{i-1}&\text{target }Q_{i-1}\\ \hline
 P_i&w_i+\gamma P_{i-1}&\gamma Q_{i-1}\\
 Q_i&\gamma P_{i-1}&w_i+\gamma Q_{i-1}.
\end{array}
$$
Initially both select the second column. Call the level's type $P$ or $Q$ according to the common target column. Declare level zero of type $P$. In either type the state of that name costs exactly $w_i$ more than the other state. Since $\gamma w_{i-1}>w_i$, both vertices prefer the cheaper preceding state at every full proposal. Thus the proposed type is the opposite of the preceding level's current type. A change gains at most $\gamma w_{i-1}+w_i<2w_{i-1}$. All costs in these levels lie in $[0,2w_0]$ by the geometric sum.

Number configurations of the levels by $t$, initially one, advancing by one on each full update. A fallback in the links or followers leaves the levels unchanged. At configuration $t$, levels $i\le t$ have their permanent type, $P$ for even $i$ and $Q$ for odd $i$, and levels $i>t$ have the type of level $t$. This follows by induction from the opposite-type rule. The cheaper state at a permanent level has cost zero by induction from level zero.

For $1\le j\le k$ put
$$
 L_j=4(j-1),\qquad t_j=L_j+1,\qquad R_j=U_j,\qquad \xi_j=W_{L_j}/4.
$$
Introduce a pair $H_j^P,H_j^Q$. Each member $H_j^D$ for $D\in\{P,Q\}$ can exit to the corresponding level state $D_{L_j}$ or continue to the other member, denoted $H_j^{\bar D}$. Its offers are
$$
 R_j+\xi_j+\gamma D_{L_j}\quad\text{and}\quad
 dR_j+\gamma H_j^{\bar D}.
$$
Initially $H_j^Q$ exits and $H_j^P$ continues. If both continue, the resulting two-cycle has cost $R_j$ at both states, so neither will ever leave it.

**Before configuration $t_j$.** There is a single exit and it targets the more expensive of the two level states. This holds initially for $j>1$, since at positive levels the initial type is $Q$. Suppose the cheaper level state costs $z$ and the other costs $z+w_{L_j}$. Subtract $R_j$ from the pair's costs. The exiting state then has excess cost
$$
 b=\xi_j+\gamma(z+w_{L_j}),
$$
and its partner has excess $\gamma b$. The exiting state can gain $(1-\gamma^2)b>0$ by continuing. The partner gains
$$
 \gamma b-(\xi_j+\gamma z)=\gamma^2w_{L_j}-d(\xi_j+\gamma z)>0
$$
by exiting to the cheaper state. Indeed $d\xi_j=w_{L_j}/4$, $z\le2w_0$ and $2dw_0<0.01w_{L_j}$ by the parameter choices. Both gains are less than $2w_{L_j}$. The full proposal therefore swaps which member exits and creates no cycle at the pair. Up to the transition into configuration $L_j$ the preferred level state flips at the same time. This preserves the assertion.

**At configuration $t_j$.** The transition from $L_j$ to $L_j+1$ makes the exit point to the now permanent cheaper state, which costs zero. This holds from the start for $j=1$. Because $L_j$ is even, this is the exit from $H_j^Q$. Its partner prefers to continue, since $\gamma \xi_j<\xi_j+\gamma w_{L_j}$. The full proposal closes the pair with the sole positive gain
$$
 e_j=(1-\gamma^2)\xi_j=(1+\gamma)w_{L_j}/4.
$$
All changing levels have index at least $L_j+2$, hence gains below $2w_{L_j+1}<e_j$. Each later pair $h>j$ has gains below $2w_{L_h}<e_j$. A full update now activates the two-cycle permanently.

## Three full steps reset the paths

For $1\le j<k$ set $K_j=\gamma^{-j-1}$. Introduce two relay states $Z_j,T_j$ with the following offers, initially selecting the constants in the middle column.
$$
\begin{array}{c|cc}
 &\text{constant}&\text{alternative}\\ \hline
 Z_j& K_j(1+3jd)& K_j U_j+\gamma(H_j^P-R_j)\\
 T_j& K_j(1+jd)& dK_j U_j+\gamma Z_j .
\end{array}
$$
The alternative at $Z_j$ is an ordinary action with immediate cost $K_jU_j-\gamma R_j$. While the pair has an exit, $H_j^P-R_j\ge\gamma \xi_j$, so its alternative, divided by $K_j$, is at least
$$
 U_j+\gamma^{j+3}\xi_j>1+3jd.
$$
Indeed $1-U_j\le4k^2d$, $\xi_j\ge250 k^2d$, and $\gamma^{j+3}>0.999$. While $Z_j$ uses its constant, the alternative at $T_j$, divided by $K_j$, is $dU_j+\gamma(1+3jd)>1+jd$. Both relays therefore stay at their initial choices until the pair is activated. After activation, $Z_j$ takes cost $K_jU_j$ at the next full update. One full update later $T_j$ also takes cost $K_jU_j$.

Use two chains of states $X_0,\ldots,X_{k-1}$ and $Y_0,\ldots,Y_{k-1}$, with $X=X_0$ and $Y=Y_0$. At index zero the first offer is the constant $1$. At positive index $j$ the first offer is $\gamma Z_j$ on the $X$ chain and $\gamma T_j$ on the $Y$ chain. Except at the last index there is a second offer, $\gamma$ times the next state of the same chain. Initially all states choose the first offer.

Multiply the cost at index $j$ by $\gamma^j$. In these units taking the second offer just copies the next state. At positive index $j$, the first offer on the $X$ chain equals $1+3jd$ before its relay changes and $U_j$ afterwards. On the $Y$ chain these values are $1+jd$ and $U_j$. The initial first offers strictly increase with index, and the released values $U_j$ strictly decrease. Hence when the relay at $j$ changes, the state at $j$ automatically takes the new value. At the next full update the state at $j-1$ switches to it. All earlier states already copy their next state, so the new value reaches the head immediately. Later states still use their initial choices. This proves the claimed propagation inductively in $j$, including $j=1$ when the state at $j-1$ is the head.

## The gate and the complete run

Phase $j$ starts after the preceding reset, or at the initial policy for $j=1$, and ends with closure of pair $j$. At configuration $t_j$, phase $j$ starts with $X=Y=U_{j-1}$, all path links direct and all followers choosing $B_0$. Earlier pairs have closed and their relays have changed. These are the phase hypotheses for induction. In each relay chain, indices less than $j-1$ copy the next state. All indices from $j-1$ onward use their first offers. No relay or relay-chain state can improve. This holds initially.

The only possible cycles in the entire transition graph are the sink and the pairs. Indeed every edge between the listed parts goes from followers to paths, from paths to relay chains, from relay chains to relays, from relays to pairs, from pairs to levels, or to the sink, with no return. Within each acyclic part the indices determine an acyclic order. The level calculation shows that the full proposal introduces exactly the pair $j$ cycle and its mass is $e_j$. While the paths improve,
$$
 e_j<w_0/2=\eta d/2<0.9\theta d<\theta\Delta.
$$
All nonpath gains are at most $e_j$. Hence the gate rejects each of the proposals in the path calculation and the fallback performs precisely the stated switches. In particular the later pairs' proposed swaps do not take place. After these $k^2+4k$ switches the maximum gain is $e_j$ itself. The full proposal is accepted, closing pair $j$. The relays still use their previous choices because this proposal used the costs before the cycle closed.

For $j<k$, the next three configurations satisfy $t_j+1,t_j+2,t_j+3<t_{j+1}$. No new cycle is proposed in any of these steps. All three full updates are accepted.

1. $Z_j$ changes, and $X_j$ takes the new value in the normalized units. Neither head has changed yet.
2. $T_j$ changes, and $Y_j$ takes the new normalized value. State $X_{j-1}$ switches to $X_j$, so $X=U_j$. State $Y$ still has cost $U_{j-1}$. The path choices remain unchanged since the proposal used the previous head values.
3. State $Y_{j-1}$ switches to $Y_j$, so $Y=U_j$. At proposal time every path link still points along its chain to the old terminal value. Its old cost after subtracting the local bias is at least $\gamma^{2k+1}U_{j-1}$. The direct offer after subtracting the same bias is $\gamma U_j$, strictly lower since
$$
 \gamma^{2k}U_{j-1}\ge(1-2kd)U_{j-1}>U_{j-1}-4kd=U_j .
$$
Every path link switches to direct. The followers still choose $B_0$, which leads before and after the update.

This restores all phase hypotheses at configuration $t_{j+1}$. At the last cycle event, pair $k$ has no incoming actions from outside. All levels have stabilized, all pairs are closed, the relay choices have settled and the paths have no improvement. The run ends immediately.

## Proposal sizes

In each of the first $k/2$ rounds of each quadratic sequence, at least $2k$ links still have positive gain, even when the followers are switching. Hence at least $k(k/2)(k+4)$ rejected proposals each contain at least $2k$ profitable switches. Every one of these links has gain above $0.9d$, while the maximum gain is at most $2.08d$. Indeed the absolute lead is at most $2.08d$ at both ends of a round by the head formulas, and the signed difference is monotone during the round. During these path sequences all gains outside the followers are below $d$. Each such link therefore has gain at least $0.4\Delta$. Both the number of proposed switches and the sum of proposed gains divided at each step by its maximum gain are $\Theta(n^4)$ over the run. Even the **accepted full** proposals have mean size $\Theta(n)$, since there are $4k-3$ such proposals and each of the $k-1$ resets changes all $4k$ links. The fraction of steps accepting a full proposal is only $\Theta(1/n^2)$.

## Separation on the same instance

From precisely the same initial policy, unrestricted Howard iteration takes $4k-3$ steps. The cycle-veto anchored rule of [Qiao et al., Definition 3.1 and Algorithm 1](https://arxiv.org/pdf/2612.19503v1#page=3), with its prescribed decreasing-gain order, takes $5k-3$. Thus the aggregate gate costs a factor $\Theta(n^2)$ relative to **each** of these rules on this family.

For unrestricted Howard, one full update in place of the quadratic sequence takes every path link along the chain at once. The followers prefer $B_0$ both before and after it. The update also closes the current pair and advances the levels once. It has therefore reached precisely the same policy as the gated run after the cycle event, including the same follower choices. The three reset updates are unchanged. The count is $k+3(k-1)$.

For the anchored rule, start with the maximum-gain action and consider the remaining profitable choices in decreasing gain order, keeping a choice if every new cycle still contains the anchor state. The only potential new cycles are the separate pairs. In each pair still swapping its exit, the gain at the partner that changes to an exit is greater than $0.73w_{L_j}$, while the gain at the present exit is less than $0.52w_{L_j}$, by the two gain formulas above and $2dw_0<0.01w_{L_j}$. Hence the exit is opened at the partner first, and both changes pass. The level and relay networks and all paths lie outside the pairs, so all their profitable choices pass. An eligible pair stays at its permanent cheaper exit if its closing switch is vetoed. Thus the level configuration index advances on every anchored step, and each pair becomes eligible at $t_j$ and remains eligible until closed.

At the start of the $j$th sweep the index is $5(j-1)+1\ge t_j$ and the first $j-1$ pairs are closed. Initially this holds for $j=1$. The first step takes all path links along their chains and vetoes every eligible closure, because the anchor has path gain above $0.9d$. As before the followers keep $B_0$. At the next step the anchor closes pair $j$. This is the earliest eligible pair still open. Its gain exceeds the later $e_h$ and all remaining level and swap gains, while the paths and relays are stable. All other closures are vetoed. For $j<k$ the three reset steps follow as above, even if more pairs have become eligible. Each step has a gain above $d$ outside the pairs, from $Z_j$, then $T_j$, then a direct path link, respectively. The first two gains follow from the relay offers, and the third is at least $2k\gamma d$ by the reset inequality. All later closures have smaller gain and are vetoed. This establishes the induction and gives $2k+3(k-1)$ updates.

## Quadratically many counts on one fixed input

Fix the instance constructed with $\eta=1/1000$ and vary only the gate threshold, now denoted $\vartheta$. Keep the tie orders fixed. The number of distinct iteration counts on this one instance as $0<\vartheta\le1$ is $\Theta(k^2)$. The count is nondecreasing in $\vartheta$ on this family.

**Partial path sequences.** In the $j$th phase consider the prescribed $N=k^2+4k$ single switches on the paths, with the rest of the policy held fixed. Write $D_j(u)$ for the maximum gain at the links and followers after the first $u$ of them, so $D_j(N)=0$. The number of rejections before the cycle event is exactly
$$
 b_j(\vartheta)=\min\{0\le u\le N : \vartheta D_j(u)\le e_j\}.
$$
Indeed the nonpath maximum is $e_j$. Until this inequality holds, the full proposal fails and a maximum-gain path switch is taken. At acceptance, all remaining direct links simultaneously switch to along-chain choices, since each unused link still has gain above $0.9d$. The followers may choose the wrong head for the resulting policy. But $B_0$ leads after all links are taken, so the first of the three full reset steps corrects all such followers, independently of its other changes. Thus the initial phase policy for $j+1$ is unchanged. Only the last phase can require one extra step to correct followers, since it has no reset.

Consequently the total is $4k-3+\sum_j b_j(\vartheta)$ plus a possible final correction in $\{0,1\}$ determined by $b_k(\vartheta)$. Each $b_j$ is nondecreasing. If the correction drops by one, $b_k$ must have increased by at least one, which proves monotonicity of the total. At each fixed number of along-chain links, the next link gain is fixed and the possible positive follower gain is fixed. Thus $D_j(u)$ takes at most $2(4k+1)$ distinct values, counting zero. The only comparisons that can affect any $b_j$ are those at the resulting $O(k^2)$ positive thresholds $e_j/D_j(u)$. This gives the upper bound on the number of distinct counts.

**Distinct thresholds.** Define
$$
 q_j=e_j/d=(1+\gamma)W_{4(j-1)}/4,\qquad q_0=1,\qquad q_{k+1}=0.
$$
For $0\le h\le k$, throughout the nonempty interval
$$
 0<\vartheta\le1,\qquad \frac{10}{9}q_{h+1}\le\vartheta\le q_h
$$
the exact count is $4k-3+(k-h)N$. In phases $j\le h$ the initial maximum gain is below $d$, so $e_j\ge\vartheta d$ certifies the full update immediately. For $j>h$ every path improvement has maximum gain above $0.9d$ and $e_j\le0.9d\vartheta$, so all $N$ rejections occur. Neither extreme leaves a follower correction.

For $1\le j<k$ consider the intervening band $(q_j,10q_j/9)$. Only phase $j$ can be partial because $q_{j+1}=10^{-8}q_j$. For link $r=1,\ldots,4k$ take the threshold
$$
 \vartheta_{j,r}=\frac{e_j}{\gamma d U_{j-1}-a_r}.
$$
These thresholds lie strictly in the band and increase with $r$. At $\vartheta_{j,r}$ exactly $r-1$ links have switched before the event. While a prior link remains, its gain is larger than the denominator, so the gate rejects. Once link $r$ is next, only followers with larger gain can force further rejections. There are at most $k$ such switches before the gate passes, including equality in the acceptance test. Link $r$ itself is then taken as part of the full update.

At these thresholds $b_j$ takes $4k$ distinct values in the band, starting at zero and ending strictly below $N$. The upper endpoint of the band adds $N$ as another value. All earlier phases are immediate and all later phases finish their path sequences, so there is no last-phase correction. The $k-1$ resulting ranges of counts overlap only at consecutive endpoints. This gives at least $4k(k-1)+1$ different totals, proving the lower bound.

## Size and verification

The sink, $8k-6$ level states, $2k$ pair states, $2(k-1)$ relays, $2k$ relay-chain states, $4k+2$ path states and $k$ followers give $19k-5$ states. All have two actions except the sink, both states at level zero, the last state of each relay chain, and the two path terminals. These seven have one action, giving $38k-17$ actions. No two actions at a state have the same successor. There are $k$ cycle events, $3(k-1)$ full steps creating no cycle, and $k(k^2+4k)$ rejected proposals.

The inputs are rational. If nonnegative integer rewards are desired, multiply the rewards by a common positive denominator and add the same sufficiently large constant to each. Under the common discount this shifts all policy values equally after scaling and scales all gains by the same positive factor, preserving the entire branch sequence. The binary length stays polynomial because the common denominator may be taken as the product of the individual denominators.

[binary.py](binary.py) with [check.py](check.py) evaluates the policy and the gate in exact rational arithmetic. It checks the link order, one switch per follower per round, the identities of proposed and executed cycles, the mass test, the three reset steps and termination. At $(k,\theta)=(2,1),(4,1/7),(6,1)$ the results are as follows.

| $k$ | $\theta$ | States | Actions | Gated | Rejected | Howard | Anchored |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 33 | 59 | 29 | 24 | 5 | 7 |
| 4 | $1/7$ | 71 | 135 | 141 | 128 | 13 | 17 |
| 6 | 1 | 109 | 211 | 381 | 360 | 21 | 27 |

All three rules reached the same values with the predicted cycle-event indices. For $k=4$ the threshold check also covers the positive endpoints of the displayed intervals on a fixed input, returning $141,109,77,45,13$ as more phases take an immediate full update. It tests every link equality in the first band at $k=2$. A separate $k=2$ run reverses the state order at $\theta=10^{-8}$. These checks supplement the proof. Run `python3 -B binary.py` in this directory to reproduce them.
