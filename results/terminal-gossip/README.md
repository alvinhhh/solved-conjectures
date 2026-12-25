# Directed gossip for prescribed pairs

**✅ Fully Lean verified · Unrefereed · 25 December 2026 UTC**

**A single gathering point can fail as soon as there are three terminals.** For a fixed directed network and arbitrary requests we give an exact test using arc-disjoint out-forests. Each forest carries a group of messages. Its roots can assemble that group from their own messages and incoming groups that are proper subsets. If there are $s$ requested sources, at most $2^s-1$ forests are needed.

[Morawietz, §5, p. 16](https://arxiv.org/pdf/2612.31750v1#page=16) asks about a terminal analogue of the two-branching theorem and about coverage of prescribed directed pairs. Extra connections are allowed. The [proof](PROOF.md) gives a normal form for a feasible labeling. It shows exactly when the simpler one-pivot test is guaranteed to work for terminal sets by size. The forest criterion does not give a polynomial-time recognition algorithm or a new proof of the stronger two-branching result for complete requests.

## Formal results

* [GossipAnswer](../../lean/GossipAnswer.lean) gives `Gossip.Calls.positive_iff` for arbitrary requests, `pair_iff` for two terminals and `terminal_failure` for each terminal count $k\ge3$. The negative examples are oriented graphs, and even a nonterminal pivot with arbitrary disjoint gathering and broadcast subnetworks is impossible.
* [GossipForest](../../lean/GossipForest.lean) defines the packing and proves `requests_iff` and `terminals_iff`. The depth function witnesses ordinary acyclicity. Reachability from seeds is included explicitly. The chain condition on unused triples is harmless since those colors can all be taken empty.
* [GossipMulti](../../lean/GossipMulti.lean) indexes an arc by its endpoints and a tag. Using one tag per arc allows arbitrary parallel copies. Only values on existing arcs matter. [GossipPaths](../../lean/GossipPaths.lean) relates message delivery to strict paths without repeated vertices. Adding one to all natural times gives positive times without changing any comparisons.

The formal scope covers Theorems 1 and 2. The bounded path description and size examples in §5 are written supplements. The path argument uses the established consistent tie-breaking technique. A bounded search found no earlier statement of the requested-pair forest test or this terminal obstruction. Priority remains unconfirmed.

## Reproduction

Run from the repository root

```sh
cd lean
lake exe cache get
lake env python3 -B check.py GossipAnswer
```

For optional finite checks from the repository root, use

```sh
python3 -IB results/terminal-gossip/verify.py
python3 -IB results/terminal-gossip/check_colors.py
```

[The pivot checker](verify.py) includes all $2^{18}$ arc splits of the three-terminal example and a separate family for comparison. [The color checker](check_colors.py) compares coverage with direct scheduling for all loopless simple digraphs up to three vertices, tests parallel arcs, and checks pruning and rescheduling. It uses the sender-containing colors for the larger enumerations with all vertices as potential sources. Neither program is needed for the theorems.
