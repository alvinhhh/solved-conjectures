# Finding a threshold-stable roommates matching

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean lower bound](../../lean/RoomProbeAdversary.lean) · [Algorithm and checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Given strict preference lists for $2n$ agents, find a perfect matching in which no pair could each improve by at least $n-1$ places by switching to each other. [Hegarty, end of §4](https://arxiv.org/pdf/2612.27472v1#page=28) asks for the optimal running time, starting from $O(n^5)$.

**The optimum is $\Theta(n^2)$ on explicit lists with one entry per word.** For $n\ge4$, a deterministic algorithm uses a constant number of quadratic passes. It adapts Hegarty’s exchanges, avoiding a maximum matching computation and reducing a search over triples to at most two third choices per pair.

The [lower bound](PROOF.md#1-lower-bounds) allows both rank and list queries and free computation between them. Even an algorithm that succeeds with probability at least $2/3$ on each input needs quadratically many expected probes in the worst case.

The search question is separate from Question 4.9 about deciding existence at smaller thresholds. A limited search through 25 December 2026 found the source’s existence proof and related threshold results, with no matching optimal search bound located.

## Verification

[Lean setup](../../lean/README.md). From the repository root run

```sh
(cd lean && lake env python3 -B check.py RoomProbeAdversary)
python3 -IB results/roommates-search/verify.py
```

[`RoomProbe.worst_case_probes`](../../lean/RoomProbeAdversary.lean) proves that for $n\ge8$ every correct deterministic adaptive decision tree uses at least $n^2/32$ probes on some input. It constructs consistent replies to both kinds of query, completes the rows to genuine rankings and proves the bound for the [matching and stability definitions](../../lean/RoomProbeModel.lean).

The algorithm, its running time, the existence of a correct tree and the randomized lower bound have written proofs. The Python function `solve` implements the algorithm. The checks test its output against all pairs in each example and exercise intermediate constructions. They are supplementary.
