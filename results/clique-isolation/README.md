# Minimum order for a clique isolation sequence

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/IsoCliqueAnswer.lean) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

[AFTD OP-2629](https://rainwangphy.github.io/aftd-platform/problems/#OP-2629) asks for the least number of vertices realizing prescribed clique isolation numbers $a_1\ge\cdots\ge a_k\ge1$. The answer is **$a_1+\cdots+a_k$**. The question comes from the list. [Borg and Farrugia](https://arxiv.org/abs/2611.37864) give the realizing graph.

Delete the closed neighborhood of a maximum-degree vertex. One extra vertex in each isolating set suffices to undo that deletion. There are at most as many relevant clique sizes as deleted vertices.

[`CliqueIsolation.minimum_order`](../../lean/IsoCliqueAnswer.lean) proves the minimum over all finite simple graphs with the specified prefix. `minimum_order_exact` also requires a zero tail. Both use the actual minimum cardinality of an isolating set and allow zero entries. The [written argument](PROOF.md#minimum-and-uniqueness) also shows the minimizer is unique up to isomorphism.

## Verification

Follow the [pinned Lean setup](../../lean/README.md) and run from the repository root

```sh
(cd lean && lake env python3 -B check.py IsoCliqueAnswer)
python3 -IB results/clique-isolation/verify.py
```

The optional checker uses Python 3.10 or later. It computes isolation numbers as hitting-set minima for every labeled graph on at most six vertices. It checks the sum, the equality characterization, and the number of labelings for each minimizing sequence. The proof uses no enumeration.
