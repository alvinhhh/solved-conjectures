# When can one queue always go first?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Sharpness](SHARPNESS.md) · [Lean](../../lean/QueueSolution.lean)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

One server clears a backlog of jobs that may leave before service. Can a fixed order of the classes be optimal at every backlog size? In the independent exponential model, **four inequalities per ordered pair suffice**. Two are the necessary comparisons in the source. The other two control the cost of delaying the rest of the queue.

The [criterion](PROOF.md#statement) takes a constant number of arithmetic operations per pair. It handles, for example, the three classes with service, abandonment and reward triples $(2,4,3),(4,5,1),(1,3,1)$ in that order. The service rates change direction and the abandonment rates differ. The proof also gives optimal orders that fail the criterion.

[The supplement](SHARPNESS.md) shows how late a failure can appear. Under nonincreasing service rates and rewards and favorable two-job comparisons, six jobs are always safe. For each $N\ge7$ there are three equal-reward classes with strict rate and product comparisons for which the first failure has exactly $N$ jobs. Every two-class restriction is optimal for all backlogs in these examples.

## Source and scope

[When can one queue always go first? Exact priority thresholds for jobs that abandon](https://doi.org/10.5281/zenodo.25107988) (anonymous, 11 December 2026, unrefereed) asks in [§13, second question](https://github.com/ipitchford/when-one-queue-always-goes-first/blob/9c8a003a82f4035f03c8580f9942ec189418d2e0/priority.tex#L961-L964) for a simple sufficient strengthening of its two necessary conditions beyond Theorems 6–12. The proof uses the source's first-event equations and interchange identity. The two service losses are constrained jointly. Their feasible region lies in a quadrilateral, so a single affine comparison reduces to four vertex tests.

The question concerns a sufficient condition. A decision procedure for all ties is outside the claim. The source's Proposition 10 treats delayed failure with general rewards in two classes. Its two-class priority results are antecedents here. Searches for subsequent versions, citing papers and other public resolutions through 26 December 2026 UTC found no earlier equivalent of this criterion. Priority remains provisional.

## Verification

[QueuePriority.first_optimal](../../lean/QueueSolution.lean) proves that the first available label attains the maximum in the constructed Bellman solution for every nonempty finite set under the four tests. The interpretation for randomized policies, the passage from labels to class counts, the examples and all sharpness results are in writing.

[The seven-job check](verify.py) compares two exact recursions on 448 labelled state-action pairs. [The constructor](construct.py) takes a prescribed first failure size. Both use the Python standard library. Run from the repository root with Python 3.10 or later and the [pinned Lean environment](../../lean/README.md).

~~~sh
python3 -IB results/queue-priority/verify.py
python3 -IB results/queue-priority/construct.py 10
(cd lean && lake env python3 -B check.py QueueSolution)
~~~
