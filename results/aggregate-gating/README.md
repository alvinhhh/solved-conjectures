# Gated Howard iteration with action-dependent discounts

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/GatedPolicy.lean)

**✅ Fully Lean verified · Unrefereed · 26 December 2026 UTC**

**The aggregate gate gives a polynomial iteration bound even when each action has its own discount.** The key is to charge the gain of each newly created cycle to the value increases of its states. A single block of the run can be bounded using past and future occurrences of cycle actions, even if those actions never occur together again.

[Qiao, Xu, Wang and Yao, Table 1 and §8](https://arxiv.org/pdf/2612.19503v1#page=6) identify this case as open. Their [Definition 5.1](https://arxiv.org/pdf/2612.19503v1#page=5) tests one sum over the new cycles. Requiring a separate lower bound on every new cycle is stronger. A [five-state example](PROOF.md#exact-check-of-the-two-branch-rules) shows that the two tests can give different updates.

## Result

Let $n$ count states and $m$ count all available actions. Transitions are deterministic. Each action has a real reward and a discount in $[0,1)$. Fix $0<\theta\le1$. Start from any feasible stationary policy. At each nonterminal iteration propose a best action at every state of positive gain, keeping all other choices. Accept the proposal if there is no new cycle or if the sum of gains on its new cycles is at least $\theta$ times the maximum gain. Otherwise switch just one action of maximum gain.

Set
$$
K=\left\lceil\frac{(m+1)n^2(2+\ln n)}{\theta}\right\rceil,
\qquad L=n(n-1)m.
$$
Within $K+(K+1)L$ updates the policy is optimal simultaneously at every state. For $n\ge2$ this is $O(n^4m^2\log n/\theta)$, independent of the rewards and discounts. For one state the elementary bound is $m-1$. The arithmetic and encoding discussion for rational inputs is in the [proof](PROOF.md#scope). Strong polynomiality requires $1/\theta$ polynomially bounded in $n,m$.

## Formal scope

The [concrete policy theorem](../../lean/GatedPolicy.lean), `GateCycle.Model.optimize`, proves the displayed ceiling bound. It constructs the unique value of every feasible policy. Its iteration uses noncomputable choices of maximizers and fixes the policy once it stops. The stopped policy dominates every stationary deterministic policy componentwise.

The [execution relation](../../lean/GatedExecution.lean) also permits independent choices among ties at different steps. The [general stopping theorem](../../lean/GatedSharp.lean), `GateCycle.Run.reaches_optimum_fast`, proves the bound on reaching an optimum for any such execution. Its integer parameter must dominate the real expression inside the ceiling. The relation places no update requirement after a stop while the maximum gain is zero. Persistence belongs to the concrete iteration.

The formal argument includes the [cycle mass estimate](../../lean/GatedMass.lean), its [application to actual policy changes](../../lean/GatedHoward.lean) and the bound $L$ on all updates between cycle events. The rational bit complexity, separate per-cycle variant and supplements below are written arguments.

## Further results and checks

- The [scalar potential](SHARPNESS.md) attains its upper bound in the limit under the two scalar hypotheses alone.
- The [path estimates](paths/PROOF.md) give at most $n-1$ accepted full steps in a stage without a new cycle. They also give $O(n^2m^2\log^2 n/\theta)$ iterations for a common discount.
- The [cubic construction](paths/CUBIC.md) has at most two actions per state and a common discount. With $n=19k-5$, for even $k\ge2$, it takes $k(k^2+4k)+4k-3$ gated updates. Unrestricted Howard takes $4k-3$ and the cycle-veto anchored rule takes $5k-3$. At $k=6$ these counts are 381, 21 and 27.
- The [threshold analysis](paths/THRESHOLDS.md) fixes the instance at $\eta=1/1000$ and varies only the gate. It gives $1+(9k^2-k)/2$ distinct counts. The test at $k=6$ partitions $(0,1]$ into 163 intervals with 160 different totals.

Run these exact arithmetic checks with Python 3 from this directory.

```sh
python3 -IB verify.py
python3 -IB paths/check.py
python3 -B paths/binary.py
python3 -B paths/threshold_test.py
```
