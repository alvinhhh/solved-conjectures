# A narrower interval for decreasing rows

For a nonnegative square matrix $S$ whose rows are weakly decreasing, set
$$
 F_k(\pi)=\sum_{a=1}^k\sum_{j=a}^k S_{\pi(a)}(j),\qquad
 M_k=\max_\sigma F_k(\sigma).
$$
Let $R_*$ be the infimum of the constants $R$ such that for every size and input a single permutation $\pi$ satisfies $M_k\le R F_k(\pi)$ for every $1\le k\le n$. This formulation also handles $M_k=0$. The benchmark can choose a different permutation for each $k$.

**Theorem.** For the [decreasing case of Born, Disser, Stahlberg and Thelen](https://arxiv.org/pdf/2612.24552v1#page=2),
$$
 \frac{1664069019}{10^9}\le R_*\le\frac{41}{19}.
$$

## One permutation for all horizons

Use the [36-window score and deterministic selection rule](equalization/PROOF.md) at each position, breaking ties by the original row index. Its windows and weights depend on the current position. They do not depend on the horizon to be tested. Computing prefix sums once and then scanning the unused rows at each position takes $O(n^2)$ arithmetic operations.

Fix a horizon and a benchmark permutation. Every decreasing row is a nonnegative combination of initial segments. In fact, appending a zero at $n+1$ gives
$$
 S_i(j)=\sum_{x=1}^n \big(S_i(x)-S_i(x+1)\big)\mathbf 1_{j\le x}.
$$
Both the score at a given position and the reward at a given horizon are linear in that row. The [comparison lemma](equalization/PROOF.md#2-comparison-lemma) therefore works first with one cutoff at a time. It accounts separately for benchmark rows already selected. Summation by parts turns the comparison into inequalities on prefixes of the winning scores. Sections 3–5 of that proof construct the required allocations, using a continuous argument for the tail and discrete equalization for the other horizons. The [exact calculation](equalization/verify.py) checks the remaining finite bounds.

It follows that $19F_k(\sigma)\le41F_k(\pi)$ for every $\sigma$ and $k$. Maximizing over $\sigma$ proves the upper bound. The [Lean statement](FORMAL.md) proves this implication under the specified shape and budget hypotheses. The written allocation and arithmetic discharge those hypotheses.

## A finite obstruction

Use the [60 repeated row types](prefix/instance.tsv) and the [instance proof](prefix/PROOF.md). A permutation with ratio strictly below $1664069019/10^9$ would have to meet a sequence of strict requirements at the indicated deadlines. Section “Excluding a smaller ratio” propagates the requirements through overlapping pairs of deadlines and gives a contradiction. The [integer checker](prefix/check.py) verifies the recurrence on the compressed input. This argument gives the lower bound on $R_*$ even if the ordering can be computed without a time limit. The final section also constructs an ordering attaining the stated factor on this input.

The endpoints answer the request to narrow the interval. Determining $R_*$ exactly, including whether $5/3$ suffices, remains open here.
