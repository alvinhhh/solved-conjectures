# A finite test for recolourability of all clique blowups

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Transfer theorem](../../lean/ColourRoute.lean) · [Cover criterion](../../lean/ColourCovers.lean) · [Checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Huang, Ma and Zhang, §8](https://arxiv.org/pdf/2610.27527#page=13) ask which graphs remain recolourable under every replacement of vertices by nonempty cliques. For a base graph on $n$ vertices, set

$$
B=3^n(n+1)n!+n+1.
$$

If the property fails, it already fails with at most $B$ colours and at most $B-1$ vertices in each replacement clique. If it holds, any two proper colourings with the same palette of size above the chromatic number are connected in at most $c_G N$ single-vertex changes, where $N$ is the number of vertices after replacement and $c_G$ depends only on the base graph.

The [equivalent incidence test](PROOF.md#an-obstruction-in-the-incidence-matrix-of-maximal-independent-sets) uses only maximal independent sets of the base graph. This is an algorithmic answer to the question. A structural description of the graph class remains open. The size bound is too large for practical enumeration.

The argument uses the independent sets in Huang, Ma and Zhang's §2. [Ohsugi and Tsuchiya](https://arxiv.org/html/2303.12824v3) treat the related problem of Kempe equivalence on replication graphs.

## Verification

[ColourPatch](../../lean/ColourPatch.lean) and [ColourRoute](../../lean/ColourRoute.lean) prove the passage from short transfer paths to a path on the whole palette. The theorem `ColourPatch.global_route` assumes the bounded zero-sum block property and the local paths. It applies to any predicate on entries, in particular independence in a graph. [ColourCovers](../../lean/ColourCovers.lean) proves the equivalence between a family satisfying the exit condition and failure to reach any extension of the shorter cover for some positive demands. The allowed members can be any specified family of sets.

The zero-sum bound, the correspondence between lists, labelled graphs and covers, the diameter estimate and the graph-level conclusions are written arguments.

The checker compares labelled colourings, lists and multisets in 404 instances, including all 75 labelled base graphs on one to four vertices with palettes of two to four colours and positive weights of total at most five whenever a colour can be spared. It also tests three cycles and the disjoint union of a six-cycle and an edge. It reconstructs 2,003 paths and tests the exit condition on explicit obstructions. These checks exercise the correspondence and construction on small examples.

From the repository root run `python3 -IB results/clique-recolouring/verify.py` and `(cd lean && lake env python3 -B check.py ColourRoute)`.
