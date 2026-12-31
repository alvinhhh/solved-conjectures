# The cost of pairwise independence on six elements

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Six-row lemma](GEOMETRY.md) · [Certificate format](FORMAT.md)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 31 December 2026 UTC**

Suppose six items are selected at random. Keep each item's probability of selection fixed, but require every pair of items to be independent. How much can this reduce the best expected value of a nonnegative monotone submodular function?

**The sharp fraction retained is $230/311$.** Equivalently, the pairwise independent correlation gap is $G(6)=311/230$. The bound holds at every vector of marginal probabilities. For each original distribution, a single replacement distribution works for all such functions at once.

## Where equality comes from

Split the items into groups of three, two and one. There are six triples that take one item from each group. Score a selection by how many of those triples it meets. Choosing an entire group at random, with probabilities $99/311$, $95/311$ and $117/311$ respectively, always scores six. With the same item probabilities and pairwise independence, the best expected score is $1380/311$.

This example and the resulting lower bound are due to Reperta Laboratory and Jehu Lara. The new step is to prove the matching upper bound over **all** scores and marginals.

The [equality proof](EQUALITY.md) also shows that this is the only extremal example up to relabeling and positive scaling of the score. For a fixed extremal score the unrestricted maximizing law at the sharp marginals is unique. The pairwise independent optimizers have a separate description in terms of their support and first two moments.

## Why the calculation is finite

A putative worst violation can be chosen with at most five possible selections. The [six-row lemma](GEOMETRY.md) handles the last step of this reduction. Up to relabeling, 748 possible supports remain. Their probabilities are still arbitrary real numbers.

The proof keeps the inequalities obtained by moving probability to a selection outside the support. On each cell of a subdivision of the probability simplex, an integer combination of inequalities rules out a violation. The checker verifies all 5,228 cells, including the seven exact identities around the sharp example. It never samples probabilities.

## Source

[Reperta Laboratory and Jehu Lara, *The pairwise independent correlation gap for five elements* (2026), Question 1, p. 9](https://hexagonmath.org/pdf/2612.06735v1#page=9). We use their five-element theorem on the boundary. The three-block construction is in Theorem 3, equation (10) and Table 1. See also the [authors' version 2.1](https://github.com/Jehu-Lara/pairwise-gap-five/blob/1e90c80aed84d4f891bf1bc5d94a8a07e8c03d04/paper/Reperta-Mathematics-08-v2.1.tex).

## Reproduce the checks

In an unmodified copy of this directory, run `python3 -IB verify.py` with Python 3.10 or later. Only the standard library is needed. The [checker](verify.py) expects the complete directory, including the 29 [JSON files](FORMAT.md), with no extra files or subdirectories. It regenerates the support list, checks every subdivision and recomputes the coefficient inequalities using integers. A successful run prints a JSON object with `"verified":true`. The checks remain active with `python3 -IB -O verify.py`.

After [setting up Lean](../../lean/README.md), run the following from the repository root.

```sh
(cd lean && lake env python3 -B check.py GapSixSharp GapSixReplay)
```

[GapSixSharp](../../lean/GapSixSharp.lean) verifies the [sharp example](SHARP.md), including an attaining pairwise independent law. [GapSixReplay](../../lean/GapSixReplay.lean) proves the [residual bound for a single cell](REPLAY.md) under the stated row and normalization hypotheses. The global reduction is a written proof. Python checks the support cover and the concrete certificates.
