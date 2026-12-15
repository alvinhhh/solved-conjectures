# Prescribed orders in digraphs of minimum out-degree two

**✅ Fully Lean verified · Unrefereed · 15 December 2026 UTC**

[Proof](PROOF.md) · [Alon's question](https://web.math.princeton.edu/~nalon/PDFS/split.pdf#page=4) · [Exact formula](../../lean/OrderAnswer.lean) · [Checks](verify.py)

Noga Alon, *Splitting digraphs* (2006), closes §4 by asking for all $(N,m,s,d)$ such that every $N$-vertex digraph of minimum out-degree at least $s$ has an $m$-vertex subdigraph of minimum out-degree at least $d$. In the author's preprint the question follows Problem 3. We may take the induced subdigraph since restoring arcs only increases degrees.

**When $s=2$, the largest guaranteed $d$ is $\lfloor 2m/N\rfloor$** for every $N\ge3$ and $1\le m\le N$. In particular, on exactly half the vertices of an even-order graph the guarantee is one.

For any $1\le s<N$, the guarantee is at least one exactly when every graph in the class has a directed cycle of length at most $m$. This reduces the entire $d=1$ question to directed girth. This leaves the general four-parameter classification and the general Caccetta–Häggkvist conjecture unresolved.

The key is to look inside every set from which no arc leaves. Grow a cycle backwards one vertex at a time. If growth stops before $m$, the complement is closed. When both pieces are small, their attainable size intervals together reach $m$.

## Prior work

The minimum-out-degree-two short-cycle bound is classical, due to [Caccetta and Häggkvist](https://dwest.web.illinois.edu/openp/cacchagg.html). [Borradaile, Heeringa and Wilfong](https://www.cs.williams.edu/~heeringa/publications/knapsack.pdf#page=10), Lemma 5 and the algorithm preceding Theorem 5, already use shortest cycles and backward growth for directed one-neighbour knapsack. [Hao, Liu and Xu](https://arxiv.org/pdf/2612.16770#page=6), §3.1, Corollary 3.1, give the cyclic upper bound and settle the degree-two values below half order and at $N-1,N$. The additional step here is exact interpolation, yielding both the universal threshold and the matching lower bound throughout the middle interval. A bounded search found no earlier statement of these conclusions. Priority is unconfirmed.

## Verification

[OrderCore](../../lean/OrderCore.lean) and [OrderHalf](../../lean/OrderHalf.lean) give a self-contained proof of the short-cycle input. [OrderGrow](../../lean/OrderGrow.lean) proves the closed-set extension. [OrderThreshold](../../lean/OrderThreshold.lean) and [OrderCycle](../../lean/OrderCycle.lean) prove the redirection argument, `first_threshold` and the cyclic examples. The short-cycle condition uses a nonempty finite set with an internal successor at every vertex. The elementary equivalence with the usual cycle terminology is explained in the proof. `DigraphOrder.degree_two_formula` quantifies directly over all loopless arc relations, with both directions of an arc permitted, and over all target degrees.

The finite check enumerates every nonempty loopless row at orders two through four and every row of size at least two at order five. It compares shortest return times, closed sets and all induced subsets on 163,480 labelled graphs. The theorem uses no enumeration.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/prescribed-outdegree/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py OrderAnswer
```
