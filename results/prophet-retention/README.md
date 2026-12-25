# The value of knowing the order in a prophet inequality

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean statements](../../lean/ProphetRetention.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Banerjee, Jiang and Munagala ask whether a constant fraction of the gain above one half survives if an adversary sees the values before deciding which item to show next. See [The Price of Universality in Prophet Inequalities, p. 37](https://arxiv.org/pdf/2612.18802v1#page=37).

**No, with the paper's fixed-order benchmark.** Even with independent identically distributed items on three values, the informed guarantee against fixed orders can tend to one while the best guarantee against an adversary who sees all values tends to one half. The adversary uses no knowledge of the player's private coins.

More precisely, each finite instance admits a strictly positive gain against this adversary. Yet for **each** fixed informed ratio strictly between one half and one, that gain can be arbitrarily small. At an informed ratio of one, a universal rule still selects a maximum almost surely.

The example puts all ordinary positive rewards first. A player who waits for a rare large reward risks seeing only zeros. Against a fixed order the ordinary rewards are plentiful enough that waiting until the last few positions is safe.

The benchmark in the question is the informed optimum with a fixed permutation and known utility, minimized over both. The result leaves open a variant that would replace this benchmark by an informed optimum facing the same value-dependent ordering strategy.

## Related work

* [Kleinberg and Kleinberg, Appendix B, Proposition 1](https://arxiv.org/pdf/1806.06933#page=26) use the tradeoff between common modest rewards and rare high rewards in delegated search. In their two narrow bands an online player can take a high reward whenever possible and otherwise take the last item. Zeros in the present construction prevent this fallback.
* [Rubinstein, Wang and Weinberg, pp. 3–4](https://arxiv.org/pdf/1911.07945#page=3) already note that the usual i.i.d. prophet guarantee does not extend to this adversary. The question here concerns the gain on each particular instance.
* [Har-Peled, Harb and Livanos, Theorem 3.14](https://arxiv.org/pdf/2404.11853#page=15) put nonzero observations first in a block and allow knowledge of the adversary's strategy in an oracle model. An [active-elements-first ordering](https://arxiv.org/pdf/2309.10078#page=12) also occurs in online contention resolution.

The contribution is the separation for the informed gain defined by Banerjee, Jiang and Munagala and the sharp lower envelope at each attainable gain. Searches by paper, benchmark and adversary, including public problem and solution collections, found no earlier answer. Priority remains uncertain.

## Verification

From the repository root, using the [pinned Lean project](../../lean/README.md), run

```sh
(cd lean && lake env python3 -B check.py ProphetRetention)
python3 -IB results/prophet-retention/verify.py
```

The written proof is self-contained. In Lean, `ProphetRetention.prefix_bound` proves the expected payoff bound by partitioning a finite experiment according to the labels of the ones. For each fixed random seed the acceptance choice may depend on this entire set. The assumptions include the prefix payoff bound and the conditional union bound for each set. `separation` combines this with the two fixed-order tail comparisons and the prophet estimate. `strict_tail` proves the quantitative improvement for the median and quartile mixture given the three probability bounds.

The probability model, derivation of those inputs from independence and the arrival process, integration over coins and utilities, interpolation, limiting argument and perfect endpoint are proved outside Lean.

The optional Python checker uses rational arithmetic. It solves 12 small labelled observation trees, checks a control with a larger prize, and tests the two tail comparisons and numerical bounds on five members of the family. These checks are independent of the general proof.
