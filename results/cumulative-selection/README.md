# Cumulative incremental selection with decreasing rows

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC**

**A single ordering achieves a factor of \(41/19\) at every horizon. Some inputs require a factor of at least \(1.664069019\).** The exact deterministic ratio remains open.

Born, Disser, Stahlberg and Thelen ask in [§1.1](https://arxiv.org/pdf/2612.24552v1#page=2) to narrow the interval \((8/5,7]\) for the decreasing case. We obtain \([1.664069019,41/19]\) for the deterministic ratio in [Definition 2.1](https://arxiv.org/pdf/2612.24552v1#page=4). For a nonnegative \(n\times n\) matrix \(S\) with weakly decreasing rows, the score of a permutation \(\pi\) at horizon \(k\) is
\[
 F_k(\pi)=\sum_{a=1}^k\sum_{j=a}^k S_{\pi(a)}(j).
\]
The benchmark can change the permutation with \(k\). The algorithm must use one permutation for all \(k\).

[Proof of both bounds](PROOF.md) · [Formal scope](FORMAL.md) · [SelectionAnswer.lean](../../lean/SelectionAnswer.lean)

## Upper bound

At step \(t\), the [36-window rule](equalization/PROOF.md) takes the unused row with largest weighted sum of entries in 36 intervals beginning at column \(t\). The lengths scale with \(t\). Prefix sums give \(O(n^2)\) arithmetic operations over the entire ordering. The proof allocates comparison weights to all benchmark positions at a given horizon, equalizing the remaining deficits at the last cutoff. It gives \(19F_k(\sigma)\le41F_k(\pi)\) even when the score vanishes.

The [exact verifier](equalization/verify.py) checks the finite comparisons and the constants for the uniform argument, including 158,202 prefix budgets. The [independent calculation](equalization/audit.py) reads the displayed score table, uses a second logarithm expansion and checks the allocations directly at selected horizons.

## Lower bound

The [60-type instance](prefix/PROOF.md) has \(11{,}024{,}314{,}975\) rows including repetitions. A recurrence for overlapping deadlines certifies the lower bound. An explicit ordering attains that same ratio on this instance. The [integer table](prefix/instance.tsv) and [checker](prefix/check.py) use the repeated types, so neither the full matrix nor a list of all row copies is needed.

The [comparison obstruction](prefix/LIMIT.md) rules out proving \(5/3\) by the specified comparisons for two families totaling \(411{,}782{,}264{,}189{,}298\) choices of the first sixteen deadlines and targets. It permits arbitrary row shapes subject to active dominance. Different comparisons may use different orders. Whether a single ordering can attain a factor of \(5/3\) on every decreasing instance remains open.

## Reproduction

Run these commands from this directory with Python 3.11 or later. All tests use the standard library.

~~~sh
python3 -IB verify.py
python3 -IBO verify.py
python3 -BO equalization/audit.py
python3 -IBO prefix/barrier.py
~~~

## Other constructions and limits of the methods

* [One window](upper/SINGLE.md) gives \(12/5\). A [lower bound for prescribed single windows](upper/BARRIER.md) explains why changing only the window length has limited effect.
* Rules with [two](upper/PROOF.md), [four](mixture/FOUR.md) and [twelve](mixture/PROOF.md) windows give \(23/10\), \(9/4\) and \(11/5\). A [continuous allocation](windows/OPTIMUM.md) underlies the [\(87/40\) comparison](windows/PROOF.md).
* [Shared levels](lower/PROOF.md) give small finite lower examples. [Overlapping deadlines](overlap/PROOF.md) give \(133/80\) with just 1,791 rows. The [longer chain](long-chain/PROOF.md) and its [fixed-prefix limitation](long-chain/LIMIT.md) provide the starting point for the new deadline choices.

## Earlier bound

The [earlier argument](tripling/README.md) gives a factor of $10/3$ with a simpler greedy order. Its [complete Lean proof](../../lean/TriplingAnswer.lean) remains available. The green badge above describes the stronger bounds in this article.

The results improve the bounds in the original paper. A search through 27 December 2026 of the paper's revisions, citing work and public proof collections found no other proof of these two bounds. This recent preprint may have unindexed follow-ups.
