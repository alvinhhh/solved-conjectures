# A finite test for recolourability of all clique blowups

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Finite test](../../lean/ColourAnswer.lean) · [Decision procedure](../../lean/ColourDecision.lean) · [Checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

Replace each vertex of a graph by a nonempty clique. Join two cliques completely if their original vertices were adjacent. [Huang, Ma and Zhang, §8](https://arxiv.org/pdf/2610.27527#page=13) ask which graphs have the following property. For **every** such replacement and **every** palette larger than the chromatic number of the resulting graph, any proper colouring can be changed to any other, one vertex at a time, through proper colourings.

**A finite test suffices.** On a base graph with $n$ vertices, check each palette up to the cutoff below. For a palette of size $k$, try replacement cliques of sizes $1$ through $k-1$. Discard a replacement if it cannot be coloured with $k-1$ colours. In all remaining cases check connectivity of the graph of proper $k$-colourings.

$$
F(0,a)=1,\qquad F(n+1,a)=(2a+1)F(n,a(2a+1)),\qquad
B_{\rm rec}=F(n,1)+n+1.
$$

The key is to group colours so that each group accounts for the same number of copies at each vertex in both colourings. Recolour one group at a time. At most $n$ borrowed colours cover missing vertices, and one extra colour lets us correct the order of the labels inside each clique.

[Two proofs of the cutoff](PROOF.md#two-cutoffs) give different bounds. Either works. The test is finite but grows too fast for large inputs. It gives an algorithmic characterization. A description by familiar graph structure or forbidden subgraphs would require further work.

## What Lean verifies

[`ColourPatch.finite_characterization`](../../lean/ColourAnswer.lean) proves the equivalence for every finite simple graph. The finite side uses at most $B_{\rm rec}$ colours and at most $n B_{\rm rec}$ labelled copies in total. The spare-colour hypothesis automatically limits every clique to $k-1$ vertices. [`checkBase_correct`](../../lean/ColourDecision.lean) proves that an exhaustive Boolean test accepts exactly the required graphs.

The [written proof](PROOF.md) also gives a factorial cutoff $3^n(n+1)n!+n+1$, a linear distance bound for each passing base graph, and an [incidence criterion](PROOF.md#an-obstruction-in-the-incidence-matrix-of-maximal-independent-sets). Those refinements are separate from the formal decision theorem.

The argument uses the independent sets in Huang, Ma and Zhang's §2. [Ohsugi and Tsuchiya](https://arxiv.org/abs/2303.12824) study Kempe changes on replication graphs. A [general congruence theorem](PROOF.md#related-decision-method) also yields a decision method after passing to multisets of supports.

## Reproduction

Follow the [Lean setup](../../lean/README.md) and run these commands from the repository root.

```sh
(cd lean && lake env python3 -B check.py ColourDecision)
python3 -IB results/clique-recolouring/verify.py
```

The checker compares labelled colourings, lists and multisets in 404 instances, including all 75 labelled base graphs on one to four vertices with palettes of two to four colours and positive weights of total at most five whenever a colour can be spared. It also tests three cycles and the disjoint union of a six-cycle and an edge. It reconstructs 2,003 paths and tests the exit condition on explicit obstructions. These checks exercise the correspondence and construction on small examples.
