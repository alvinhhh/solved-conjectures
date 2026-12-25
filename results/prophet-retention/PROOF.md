# What remains of the fixed-order prophet guarantee?

[Question and verification](README.md) · [Formal statements](../../lean/ProphetRetention.lean) · [Exact check](verify.py)

## Result

Banerjee, Jiang and Munagala ask in the [last paragraph of their open questions](https://arxiv.org/pdf/2612.18802v1#page=37) whether a constant fraction of the gain above one half survives when an adversary sees the values before choosing the order. We retain their [definition of the informed benchmark](https://arxiv.org/pdf/2612.18802v1#page=2).

An instance $I$ has finitely many labelled independent nonnegative random variables with known laws and maximum $M$. Utilities $u$ are nondecreasing with $u(0)=0$ and $0<\mathbb E u(M)<\infty$. There is positive probability of a positive value. Upon seeing each label and value the player must accept and stop, or reject irrevocably. Rejecting all gives zero. For a permutation $\sigma$ fixed before sampling, $V_\sigma(u)$ is the maximum expected utility when the order and utility are known in advance. Put
$$
\Delta(I)=\inf_{\sigma,u}\frac{V_\sigma(u)}{\mathbb E u(M)}-\frac12.
$$
Let $g_{\rm alm}(I)$ be the supremum, over rules using the laws, observations and private randomness, of the worst expected utility ratio to the prophet minus $1/2$. The utility is fixed before sampling. The worst case ranges over all such utilities and all ordering policies that see the entire value vector before choosing the permutation. The rule is told neither the utility nor the future arrivals.

**Theorem.** There are i.i.d. instances on three values with $\Delta(I)\to1/2$ and $g_{\rm alm}(I)\to0$. In fact, for independent items the exact lower envelope is
$$
\inf_{I:\ \Delta(I)=\delta}g_{\rm alm}(I)=
\begin{cases}
0 & 0<\delta<1/2,\\
1/2 & \delta=1/2.
\end{cases}
$$
For each interior value the instances need only three values and one extra deterministic item besides the i.i.d. items. The interpolation uses real probabilities.

Moreover $0<g_{\rm alm}(I)\le\Delta(I)$ for every instance. Thus zero is never an attained informed gain, and none of the zero infima in the display are attained.

This concerns the fixed-permutation benchmark. If the informed player must also face a value-dependent order and knows only the adversary's strategy and utility, its own worst-case gain can vanish on these examples. Comparing the two gains in that modified model is a separate question. We make no claim about multi-item or matroid retention for fixed orders.

## A strictly positive gain on every instance

If all values vanish almost surely there is no admissible utility, so that case is excluded as in the source. Let $t$ and $d$ be the lower quantiles of $M$ at $1/2$ and $1/4$ respectively. Thus $d\le t$, $\Pr(M\ge d)\ge3/4$ and $\Pr(M>d)\le3/4$.

Use a median test. Each value above $t$ passes, and each value equal to $t$ passes with a common probability chosen so that the chance of at least one pass is $1/2$. Such a choice exists by continuity between the two extreme tie policies, using independent coins for the labels. Write $p_i$ for each item's pass probability, and take
$$
m=\min_{i:p_i>0}p_i,\qquad \lambda=m/4.
$$
There are finitely many items, so $0<m\le1/2$. With probability $1-\lambda$ stop at the first pass. With probability $\lambda$ instead stop at the first value at least $d$. The coins are independent of the values. Both tests refer to the actual numerical value, so a zero can qualify when its threshold is zero. A branch that never accepts returns zero.

For the resulting value $Y$ we claim
$$
\Pr(Y\ge x)\ge(1/2+m/16)\Pr(M\ge x)\qquad(x>0).
$$
Indeed, consider the three ranges.

* If $x\le d$, the probability on the left is at least $(1-\lambda)/2+3\lambda/4=1/2+m/16$.
* If $d<x\le t$, the prophet's probability is at most $3/4$. The median branch alone gives at least $(1-\lambda)/2\ge7/16$, enough since $(3/4)(1/2+1/32)<7/16$.
* If $x>t$, use the disjoint events that item $i$ reaches $x$ and no other item passes. Such an item passes and is selected by the median branch in every order. Independence gives
  $$
  \Pr(Y\ge x)\ge (1-\lambda)\sum_{i:p_i>0}
  \Pr(X_i\ge x)\frac{1}{2(1-p_i)}
  \ge \frac{1-\lambda}{2(1-m)}\Pr(M\ge x).
  $$
  The last coefficient is at least $1/2+m/16$.

This proof includes $t=0$, when only the last range arises. The same bounds for strict upper tails follow by limits, including the strict tail at zero. Integrating the nonempty positive superlevel sets of $u$, which are upper intervals, proves $g_{\rm alm}(I)\ge m/16>0$. Fixed permutations are available to the adversary, and an informed optimum can emulate any universal rule, giving $g_{\rm alm}(I)\le\Delta(I)$.

## Nearly perfect fixed orders

Fix an integer $r\ge2$. Set
$$
n=r^4,\quad s=r^3,\quad p_*=r^{-2},\quad q=r^{-6},\quad L=r^2-1.
$$
There are $n$ i.i.d. ordinary items. Each has value $1$ with probability $p$, value $L$ with probability $q$, and value zero otherwise. Use $p=p_*$ for now. We allow either no extra item or one specially labelled item of deterministic value $1$.

Ignore the extra item when present. Take $L$ whenever seen and take $1$ only in the last $s$ ordinary positions. In any fixed order this rule satisfies
$$
\Pr(Y=L)\ge (1-1/r)\Pr(M=L).
$$
Indeed, conditional on any $L$ occurring, mark one such item uniformly. By exchangeability its position among the ordinary items is uniform. If it is among the first $n-s$ positions, the rule takes an $L$. Also, any positive value in the final $s$ positions ensures positive reward, so
$$
\Pr(Y\ge1)\ge 1-(1-p_*)^s\ge 1-e^{-r}\ge1-1/r.
$$
For $a=u(1)$ and $b=u(L)$ the expected utility is $a\Pr(Y\ge1)+(b-a)\Pr(Y=L)$. Both coefficients are nonnegative. Comparing with the same expression for $M$ gives
$$
\Delta(I)\ge\frac12-\frac1r.
$$

## One order chosen after sampling

Now allow $0\le p\le p_*$. Put all ones first, then all large values, then all zeros, in increasing label order within each group. Use the identity utility. Even a rule knowing this procedure and utility has expected reward at most one.

Let $S$ be the set of ordinary labels worth one. Given $S$ and the private coins, the full initial segment of ones is determined, including the extra item if present. Whether the rule accepts a one is therefore determined. This observation allows arbitrary use of labels and earlier decisions. For every possible $S$, each remaining ordinary item is large with conditional probability $q/(1-p)$. Consequently, if the rule skips the entire initial segment, its conditional expected reward is at most
$$
L\Pr(M=L\mid S)\le L(n-|S|)\frac{q}{1-p}
\le\frac{Lnq}{1-p}=\frac{1-p_*}{1-p}\le1.
$$
The alternative of accepting a one gives exactly one. Averaging proves the bound.

For the prophet, take either the original i.i.d. instance at $p=p_*$ or the instance with the extra item at any $p\in[0,p_*]$. Write $h=\Pr(M=L)$. Inclusion-exclusion through pairs gives $h\ge nq-\binom n2q^2\ge p_*(1-p_*/2)$. The chance that $M=0$ is at most $e^{-r^2}\le p_*/2$ in the first case, and zero in the second. Hence
$$
\mathbb E M=1+(L-1)h-\Pr(M=0)
\ge 1+(1-2p_*)(1-p_*/2)-p_*/2
\ge 2-3p_*.
$$
It follows that
$$
0\le g_{\rm alm}(I)\le \frac{1}{2-3/r^2}-\frac12=\frac{3}{4r^2-6}.
$$
Taking $p=p_*$ without the extra item proves the i.i.d. claim.

## Setting the informed gain exactly

Include the deterministic item. At $p=0$, present this item first in a **fixed** order. With identity utility the expected reward from continuing is at most $Lnq=1-p_*<1$. The informed optimum is exactly one. Thus at this endpoint $\Delta(I)\le3/(4r^2-6)$, whereas at $p=p_*$ we already proved $\Delta(I)\ge1/2-1/r$.

For fixed $r$ the function $p\mapsto\Delta(I)$ is continuous. Normalize $u(L)=1$, possible since $h>0$ and the expected utility of the maximum is positive. The remaining parameter $u(1)$ ranges over $[0,1]$. For each permutation the informed value is the maximum of finitely many deterministic stopping policies' expected utilities on the finite observation tree. These expectations are continuous in both parameters, and the denominator is at least $h>0$ throughout. Minimizing over the compact utility interval and finitely many permutations preserves continuity.

Given $0<\delta<1/2$, for every sufficiently large $r$ the endpoint values bracket $\delta$. Some $p$ therefore gives $\Delta(I)=\delta$ exactly. The bound $3/(4r^2-6)$ for the adversarial gain holds uniformly over that interval, proving the interior formula.

## The perfect endpoint

If $\Delta(I)=1/2$, consider the rule that accepts the first value $x$ at least as large as the essential supremum of every remaining item. The last item qualifies automatically. Only the remaining labels and their laws are needed.

Fix an order and the bounded strictly increasing utility $u(x)=x/(1+x)$. An optimal informed stopping rule exists by finite backward induction. Its expected utility equals the prophet's. Since its payoff never exceeds the prophet's, it must select a maximum almost surely. It cannot stop strictly before the proposed rule on a set of positive probability. At such a stop, some independent remaining item would have positive conditional probability of beating the current value. When the proposed rule stops, no subsequent item can beat it almost surely. Hence its reward is at least the informed rule's almost surely, and it selects a maximum.

There are only finitely many permutations. Off the union of the exceptional null sets, the same rule is perfect on every permutation of the realized items, including any order chosen after seeing them. This proves the endpoint. It also follows from the source's perfect fixed-order universal guarantee by the same finite-union argument.
