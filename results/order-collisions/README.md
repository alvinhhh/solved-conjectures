# When cycle profiles determine distinct excedance polynomials

🟡 Partial Lean · Unrefereed · 27 December 2026 UTC · [Catalogue](../../README.md)

[Yaqubi and Mirzavaziri, Question 8.4, p. 12](https://arxiv.org/pdf/2612.39302v1#page=12) ask which finite simple graphs yield exactly $N(G)$ different polynomials $E_{G,<}(x,y,t)$ as the vertex order varies. Here $N(G)$ is the product of $\lceil T_B(1,0)/2\rceil$ over blocks, where $T_B$ is the Tutte polynomial. Call such a graph **separating**. The authors' similarity theorem counts the possible absolute cycle profiles. The issue is whether two different profiles can give the same polynomial when the edge weights are forgotten.

## Answer

[The criterion and proof](PROOF.md) give necessary and sufficient tests on matching counts of vertex deletions. At cycle rank $r$ it suffices to test pairs of integer vectors with $r$ coordinates of absolute value at most
$$
 H=4[4(2r+1)]^{2r}.
$$
This bound is independent of the lengths of the cycles. The algorithm uses $2^{O(r^2\log(r+1))}$ times polynomial work in the graph size, and a failed test recovers two orders witnessing the collision.

[Two structural classifications](FAMILIES.md) follow.

* Through cycle rank two, separation holds exactly when the length and the matching counts of the complementary induced graph distinguish every pair of distinct cycles of length at least four. Arbitrary tree attachments and disconnected graphs are allowed.
* For a simple graph consisting of at least three internally disjoint paths with the same endpoints, separation holds exactly when the path lengths are all distinct or are $1,2,2$.

[The leaf attachment theorem](LEAVES.md) answers a related question. Some collisions survive every attachment of leaves. They prevent separation precisely when a component has a partition with crossing edges forming a complete bipartite graph and, on each side, two of its boundary vertices joined by a path within that side. In the absence of this obstruction there is a finite choice of leaves giving separation. The original graph may still fail the criterion.

## Formal scope

The four Lean modules contain 46 registered declarations. [CollisionRound](../../lean/CollisionRound.lean) and [CollisionShrink](../../lean/CollisionShrink.lean) prove the integral compression lemma. [CollisionTest](../../lean/CollisionTest.lean) preserves a collision through compression. [CollisionHistogram](../../lean/CollisionHistogram.lean) proves `OrderCollision.bounded_test`, the equivalence of the full and bounded separation tests for finite tables of ternary rows with arbitrary integer limits and parity data.

In the graph application, the coordinate type indexes chords, the constraint type indexes simple cycles and the records are supported permutations. A constraint uses the signed chord vector of the cycle and limit $|C|-2$. The parity of a chord coordinate is the length parity of its fundamental cycle. Each record carries its flow vector and the pair (cycle count, fixed-point count). Its signed value is $2e-(n-f)$ for $e$ excedances and $f$ fixed points. Thus equal frequencies at every tag and signed value give exactly the coefficient equalities. The graph interpretation, realization of the allowed vectors, matching-count algorithm, complexity and structural theorems are written proofs.

## Reproducible checks

Run from this directory with Python 3.10 or later and the standard library.

```sh
for file in verify examples blocks
do
    python3 -IB "$file.py"
    python3 -IBO "$file.py"
done
```

* [verify.py](verify.py) compares supported permutations, orders, feasible vectors and matching counts on all 1,100 labeled graphs through five vertices. It also checks the small-rank criterion and the obstruction to separation by leaves.
* [examples.py](examples.py) checks leaf expansions directly, distinguishes repeated paths from repeated cycle lengths and compresses a collision on two disjoint cycles of length 705,604.
* [blocks.py](blocks.py) enumerates connected graphs through seven vertices up to isomorphism and selects the 2-connected ones. For these sizes a permutation has at most one cycle of length at least four. Contributions with only shorter cycles are order independent after summing both orientations. For a longer cycle the remaining graph has at most three vertices, so its entire contribution is also independent of the order. The program packs coefficients into integer digits with base greater than $n!$, ruling out carries.

On seven vertices, **58 of the 468** unlabeled 2-connected graphs separate. In increasing edge counts from 7 through 15, the numbers are $1,2,4,12,14,15,7,2,1$. No graph with more edges qualifies. These counts illustrate the general test.
