# How close is Shapley–Shubik power to voting weight?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/SSIOrder.lean) · [Example checker](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**Answer.** The worst-case error has square-root order. Fix a quota $0<q<1$ and a weight cap $0<\delta\le1$. In a uniform random order of the voters, let $\phi_i$ be the probability that voter $i$ first brings the running weight to at least $q$. Write $D(q,w)=\sum_i|\phi_i-w_i|$ and put

$$
\mu=\min(q,1-q),\qquad \rho=\min\{1,\sqrt{\delta/\mu}\}.
$$

Over all finite labelled electorates with nonnegative real weights summing to one,

$$
\frac{\rho}{512} \le
\sup_{\max_i w_i\le\delta} D(q,w)
\le \min\{2,512\rho\}.
$$

The result also holds if a voter must bring the weight strictly above the quota. One positive-weight example for each pair $(q,\delta)$ gives the lower bound for both conventions and has maximum weight exactly $\min(\delta,1/4)$. Thus both estimates remain true if the maximum must equal $\delta$ and $\delta\le1/4$.

The upper bound applies to every electorate. For the lower bound the number of voters can vary, and equal weights give zero error. The constants are not claimed to be optimal.

## Question and prior work

[Sascha Kurz, *Bounds for the diameter of the weight polytope*, §6, p. 17](https://arxiv.org/pdf/1808.03165v3#page=17) asks for the order of the Shapley–Shubik approximation error. The theorem answers this in the uniform worst-case sense, including quotas tending to zero or one. [Neyman’s renewal theorem](https://doi.org/10.1214/aop/1176993870) gives qualitative convergence even for varying quotas when $\max_i w_i/\min(q,1-q)\to0$. Here we give an explicit rate uniform in both the electorate and the quota. [Kurz’s Corollary 5.7](https://arxiv.org/pdf/1808.03165v3#page=15) rules out a general linear bound and already implies the square-root lower order at exactly half quota.

The main step is the uniform upper bound. The proof compares pivot probabilities with weights on successive ranges of voter sizes. It bounds the pivot probability left over at each smaller scale, so the estimate stays uniform even if the smallest positive weight is arbitrarily small. For the lower bound, two large groups have almost equal weights per voter. Two extra voters set the maximum and absorb the remaining weight. When an equal number from each group precedes the next voter and both extra voters are absent, only the higher weight crosses the threshold. This creates a gap in power between the groups much larger than the difference in their total weights.

Searches through December 12, 2026 UTC covered the source revisions, preprints, citation indexes, mathematical forums and public repositories. We found no earlier explicit upper estimate of this uniform order. Citation coverage was incomplete, and we could not inspect all the technical estimates in Neyman’s 1982 paper. Priority remains unconfirmed.

## Verification

[SSI.worst_case](../../lean/SSIOrder.lean) bounds the real supremum. [SSI.order_bridge](../../lean/SSIBridge.lean) and [SSI.strict_order_bridge](../../lean/SSIOrder.lean) identify the index in [SSIDefs](../../lean/SSIDefs.lean) with the average over uniform labelled permutations under each convention. [SSI.upper_small](../../lean/SSIUpper.lean) proves the estimate in the small-weight regime. [SSI.upper_both](../../lean/SSIOrder.lean) handles the full range. [SSI.lower_both](../../lean/SSILower.lean) constructs the witnesses.

All 20 modules passed a clean Lean 4.35.0 rebuild and kernel replay. The reports for the 92 audited declarations use only propositional extensionality, classical choice and quotient soundness. With [pinned dependencies](../../lean/README.md) installed, run from the repository root

    (cd lean && lake env python3 -B check.py SSIOrder)
    python3 -B results/shapley-rate/verify.py

The optional Python checker uses exact arithmetic. It tests 123 small games at 1,435 game–quota pairs, counts 183,021 labelled orders and checks 63 lower-bound constructions, including 28 by complete class counts. The general proof is independent of those samples.

AI systems derived the bounds, formalized the proof and checked the constructions.
