# A gap of two on a theta core

**✅ Fully Lean verified · Unrefereed · 24 December 2026 UTC**

**Question.** Must the vertex and edge metric dimensions of a graph with a theta core differ by at most one? See Mostafa Mohamed Samy Mostafa, [*Settling the Cyclomatic Bound for Metric and Edge Metric Dimensions of Bicyclic Graphs*](https://arxiv.org/pdf/2612.31371v1#page=8), §5, p. 8.

**No.** Attach two leaves at each of three vertices on $\Theta(1,2,4)$. The [12-vertex example](PROOF.md) has metric dimension 3 and edge metric dimension 5. Four edges at one pole require landmarks in at least three disjoint sets. Two further sibling pairs each require a separate landmark.

## Scope and prior work

Mostafa proves the bound two for bicyclic graphs and gives a cactus attaining it. His Theorem 5.1 leaves room for this gap when the theta core has branching attachments. The example realizes it. The path-attachment case of his theorem is unaffected.

[Knor, Sedlar and Škrekovski](https://arxiv.org/abs/2203.07335) study pure theta graphs. The [abstract of He's classification](https://api.datacite.org/dois/10.5281/zenodo.24958860) concerns equality in the individual cyclomatic bounds for graphs of minimum degree at least two. Our example has six leaves. Searches of the literature, repositories and preprint metadata through 24 December 2026 located no earlier answer to this further question. The full deposit for He's record was unavailable. Priority and minimality of the example remain unclaimed.

## Verification

[ThetaMetric](../../lean/ThetaMetric.lean) defines the graph, proves its exact edge list and connectivity, and identifies every table entry with the length of a shortest walk. [ThetaResolve](../../lean/ThetaResolve.lean) defines both types of generator and checks the witnesses. [ThetaAnswer](../../lean/ThetaAnswer.lean) proves the edge lower bound and combines the results in `ThetaGap.further_question`. The theorem certifies the concrete adjacency list, the six leaves, the minimum degree of the remaining induced graph and both minimum sizes. The first seven edges in the list explicitly give the three paths.

From the repository root, with the pinned Lean toolchain, run

```sh
cd lean
lake exe cache get
lake env python3 -B check.py ThetaAnswer
```

The optional [independent enumeration](verify.py) constructs the distances by breadth-first search and checks all 4,096 subsets for each objective. It finds eight minimum vertex generators and sixteen minimum edge generators. Run `python3 -IB results/theta-core-gap/verify.py` from the repository root.
