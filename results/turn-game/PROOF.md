# When to pass in the adversarial last-success game

**Result.** Both implications in J. M. Grau Ribas, [Conjecture 1, §5, p. 9](https://arxiv.org/pdf/1812.05381v3#page=9) (also [journal version](https://doi.org/10.1007/s13235-019-00342-y)), fail strictly at the smallest possible horizon, even for stationary homogeneous Markov chains with all transitions positive. For arbitrary dependence, even knowing all proper marginal distributions cannot determine the first action. For homogeneous binary Markov chains there is nevertheless a one-switch rule, derived below.

## Two three-trial counterexamples

In the two-player game the current player must keep the turn after a zero, and may pass or keep after a one. On the final trial the holder wins on a one and loses on a zero. Observations are sequential and the law is known. The conjecture concerns the extension to dependent Bernoulli trials. At a success at time $k<n$ it prescribes passing exactly when every $p_{i,k}=P(I_i=1\mid I_k=1)$ for $i>k$ is below $1/2$.

Let $a=P(1\mid0)$ and $b=P(1\mid1)$ be time-independent transition probabilities. These are $a=\alpha$ and $b=1-\beta$ in the source's Markov notation. Start with $P(I_1=1)=a/(1-b+a)$, the stationary probability. Condition on $I_1=1$. Then
$$
p_{2,1}=b,\qquad p_{3,1}=(1-b)a+b^2.
$$
If the first player keeps, the next zero forces continuation with win probability $a$. A next one offers the choice of $b$ or $1-b$. Thus keeping wins with probability
$$
K=(1-b)a+b\max(b,1-b).
$$
Passing wins with $1-K$ by symmetry and optimal play.

| $a$ | $b$ | $p_{2,1}$ | $p_{3,1}$ | Keep | Pass | Prediction | Optimum |
|---|---|---|---|---|---|---|---|
| 9/20 | 2/5 | 2/5 | 43/100 | 51/100 | 49/100 | pass | keep |
| 1/10 | 3/5 | 3/5 | 2/5 | 2/5 | 3/5 | keep | pass |

The first case even has both transition probabilities below one-half. In the second, positive serial correlation does not rescue necessity. Both events have positive probability and neither comparison involves a tie. There is no earlier history to condition away. Each example persists on an open set by continuity. With just two trials the only comparison is $p_{2,1}$ against $1-p_{2,1}$, so no shorter strict counterexample exists.

## An impossibility for all proper marginals

For every $n\ge3$ there are two full-support exchangeable laws, each $(n-1)$-wise independent with success probability $1/3$, with opposite uniquely optimal actions after $I_1=1$.

Let $Q$ be the product law with success probability $1/3$. For $s=\pm1$ put
$$
P_s(x)=Q(x)+s\delta(-1)^{\sum_i x_i},\qquad
\delta=\frac{1}{2\cdot6^{n-1}}.
$$
The perturbation cancels on summing out any coordinate. This proves normalization and all proper marginal assertions. Its magnitude divided by the smallest product atom is $3/2^n<1$. Each law is symmetric in its coordinates and differs from the product law.

At a prefix $h$ of length $1\le t<n$ write $m=n-t$. Suppose every subsequent nonterminal success results in a pass. Then retaining the turn now wins exactly when the suffix contains an odd number of successes, by counting exchanges and applying the final payoff. Hence one minus twice the conditional win probability of keeping is
$$
D_s(h)=E_s[(-1)^{\sum_{i>t}I_i}\mid h]
=3^{-m}+s(-1)^{\sum h}\frac{2^m\delta}{Q(h)}.
$$
For $t\ge2$ the ratio of the magnitude of the correction to the first term is at most
$6^{n-t}\delta 3^t=3/2^t<1$. Consequently $D_s(h)>0$, so passing on success is strictly optimal. Backward induction from $t=n-1$ validates the assumed future play at every such prefix. At $h=(1)$ the exact expression is
$$
D_s(1)=3^{-(n-1)}(1-3s/2).
$$
Thus $P_+$ requires keeping and $P_-$ requires passing. Even the full collection of lower-order marginals, including every pairwise conditional probability in the conjecture, is identical. The indistinguishability is at the decision itself, before there can be any hidden earlier history.

## A replacement rule for homogeneous Markov chains

Let $0<a,b<1$. Count time by the number $m\ge1$ of trials remaining **after** the observed success. As $m$ increases, the sequence of strict preferences changes sign at most once, ignoring indifferences. If $a=b=1/2$ the player is indifferent at every horizon. The direction can be either way.

Let $u_m,v_m$ be one minus twice the win probability of retaining the turn given the last observation was one or zero respectively, with optimal play thereafter. Positive $u_m$ means pass, negative means keep. Set $u_0=v_0=1$ as a formal initial condition. Then
$$
u_{m+1}=(1-b)v_m-b|u_m|,\qquad
v_{m+1}=(1-a)v_m-a|u_m|.
$$
Indeed $u_1=1-2b$ and $v_1=1-2a$ encode the terminal payoff. At each earlier stage the player seeing a success can choose the better role, giving the term $-|u_m|$.

**If $b>1/2$**, write $\pi=a/(1-b+a)$. While keeping is optimal the recurrence is ordinary Markov prediction, giving
$$
u_m=1-2[\pi+(1-\pi)(b-a)^m].
$$
This formula holds through the first nonnegative term, since all preceding decisions keep. If $a\ge1/2$ both transition probabilities are at least half and $u_m<0$ forever by the recurrence. For $a<1/2$, $0<b-a<1$. If $a+b\ge1$, then $\pi\ge1/2$ and keeping is always strict. Otherwise the displayed sequence crosses zero in finite time. At the first nonnegative term, $v_m>0$ and
$0\le u_m/v_m\le (1-b)/(1-a)<(1-b)/b$.
Indeed $u_m\ge0$ requires $v_{m-1}>0$ here, and subtracting $b|u_{m-1}|$ in the numerator and $a|u_{m-1}|$ in the denominator only decreases the ratio since $b>a$. This interval is invariant with subsequent $u_m>0$, by the same calculation. Thus the first crossing settles all later actions.

**If $b=1/2$**, $u_1=0$. Starting at $m=2$ pass strictly for $a<1/2$, keep strictly for $a>1/2$, and remain indifferent for $a=1/2$. For $a<1/2$ use $0\le u_m<v_m$ inductively, and for $a>1/2$ use $v_1<0$.

**If $b<1/2$ and $a\le b$**, pass always. The cone $0<u_m\le v_m$ is invariant because $u_{m+1}\ge(1-2b)v_m$ and $v_{m+1}-u_{m+1}=(b-a)(v_m+|u_m|)$.

**If $b<1/2$ and $a>b$**, put $T=1-a-b$ and $d=a-b$. Pass always exactly when $T\ge2\sqrt d$. Otherwise pass until the first nonpositive term of
$$
z_0=1,\quad z_1=1-2b,\quad z_{m+2}=Tz_{m+1}-dz_m.
$$
At that index keep (either action if zero), then keep strictly forever.

To prove this, up to and including the first nonpositive $u_m$, the linear map on $(u,v)$ has trace $T$ and determinant $d$, so $u_m=z_m$ there. At a first nonpositive term, $v_m<0$. Indeed if $v_{m-1}\le0$ this follows directly from $u_{m-1}>0$, and otherwise $v_m<u_m$ since $a>b$. A negative $v_m$ forces both next entries negative and stays negative. It remains to test whether $z$ stays positive. Its successive ratios start at $T+d$ and iterate $r\mapsto T-d/r$. If $T\ge2\sqrt d$ they stay strictly above the larger root of $r^2-Tr+d=0$ by monotonicity. For $T\le0$, $z_2<0$. In the remaining case the map strictly decreases each positive input. If the ratios stayed positive forever, they would all exceed $d/T$ and converge to a positive fixed point, impossible. This completes the classification.

## Verification and scope

The original [game rules](https://arxiv.org/pdf/1812.05381v3#page=2) specify independent trials. The dependent variant is the question in §5. Both counterexamples use the first decision after an observed one. They have no implications for the paper's independent-trial results.

The Lean theorem `TurnGame.neither_direction` proves both failures on the three-trial game. A law assigns a positive integer weight to each of the eight outcomes. Dividing by the total gives its probabilities. The stationarity and Markov identities are checked after clearing their positive denominators, and the unequal conditional probabilities witness dependence. The predicate `ForecastPass` uses both later observations. At the second success the player holding the turn chooses the better of two terminal payoffs. The mixed-strategy inequalities in `first_strict` and `second_strict` give strict preference even if the players randomize. The general impossibility using proper marginals and the homogeneous one-switch classification are written proofs.

Run `python3 -IB verify.py` for exact finite tests of the three-trial games, proper marginals through nine trials and the decision rule on the interior twentieths grid.
