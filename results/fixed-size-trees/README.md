# Fixed-size connected subtraction on trees

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/FixedTree.lean) · [Algorithm and exact check](verify.py)

**✅ Fully Lean verified · Unrefereed · 11 December 2026**

Antoine Dailly asks in [Open Question 5.37, §5.6.2, p. 138 of his 2018 thesis](https://daillya.github.io/Manuscrit.pdf#page=147) whether the outcome theorem for deleting two vertices extends to all fixed sizes $d\ge3$. See also his [English summary after Theorem 5.21](https://daillya.github.io/Summary.pdf#page=56) and [CGTC IV talk, question 8](https://daillya.github.io/Slides/CGTC2023.pdf#page=69).

**Yes.** A move removes exactly $d$ vertices inducing a connected subgraph and leaves a connected tree or nothing. For every finite tree and every integer $d\ge1$, all maximal plays have a common length $L$. The Grundy value is $L\bmod 2$. Each nonterminal tree therefore offers only winning positions or only losing positions for the next player.

When more than $2d$ vertices remain, two different legal cuts are disjoint and can be made in either order. The resulting tree is the same. Small trees can instead leave different terminal sets, but their play lengths still agree.

## Verification

After the [pinned Lean 4.35.0 setup](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py FixedTree)
python3 -B results/fixed-size-trees/verify.py
```

`FixedTree.dailly_537` proves the unique length and all three outcome cases for actual finite trees. `FixedTree.value_of_maximal` proves the parity formula. The move definition tests induced-graph connectivity, including the case of an empty remainder. `FixedTree.forest_sum` treats a list of component positions as a disjunctive sum. Extracting the components from a disconnected graph is outside that theorem. The checked declarations use only `propext`, `Classical.choice` and `Quot.sound`.

The [linear-time algorithm](PROOF.md#counting-the-length-in-linear-time) is a separate written result. The Python test independently enumerates all legal moves at every reachable position for 2,010 pairs of unlabelled trees and deletion sizes through order 10. The general proof does not use this enumeration.

## Prior work checked on 11 December 2026

Dailly’s [2015 report, Theorem 27 and Corollaries 28–29](https://daillya.github.io/Papers/rapportM2.pdf#page=15) and [thesis, Theorem 5.36](https://daillya.github.io/Manuscrit.pdf#page=146) already handle size two. The proof here extends his persistence argument. [Beaudou et al., Definition 5](https://arxiv.org/pdf/1612.05772#page=4) give the graph rules. [Burke, Dailly and Oijid, §3](https://arxiv.org/pdf/2404.10390v2#page=7) already note a linear-time tree algorithm for size two. Their hardness result for arbitrary fixed sizes concerns split graphs.

We checked the thesis, subsequent talks, publication lists, preprint revisions and citing papers. Searches included *connected subtraction games*, *singleton move sets*, *non-disconnecting Arc-Kayles*, *strategy-free trees*, *jeux de soustraction connexes*, the question number, and Grundy values. We also searched forums, public repositories and the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/68cd93d755cb0263d3aaec2acce9d6334cb2c87e). We found no earlier all-size tree theorem. Indexing and citation searches cannot establish priority.

AI systems developed the extension, formalized the tree theorem and independently checked the proof and algorithm.
