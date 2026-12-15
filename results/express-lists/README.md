# Two-pointer paths with double-logarithmic overhead

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ExpressBound.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

The first question of [Sergio Demian Lerner and Ariel Eitán Lerner, *ExpressLists*, §9, pp. 29–30](https://arxiv.org/pdf/2612.15821#page=29) asks for a smaller additive overhead above the counting bound for two-pointer paths. The same section asks about retained hashes during append and growth without a fixed capacity.

A single construction gives worst-case distance at most $\lg n+O(1+\lg\lg(n+2))$ on $n$ vertices. One pointer goes to the predecessor. The other can be computed from the index and capacity with a constant number of operations on $O(1+\lg n)$-bit words and a fixed table of $O(1+\lg n)$ words. At most $O(1+\lg n)$ hashes must be retained to append. The growing version replaces $n$ by the source index in the distance bound and never changes an old pointer.

The key is to select labels with a pair of consecutive zeros inside each digit. The two spare pointers then provide fast routes inside a block while the remaining tree pointers support long descents. The construction builds on the persistent tree proposed for three pointers in [Sergio Demian Lerner and Ariel Eitán Lerner, *ExpressLists*, §9](https://arxiv.org/pdf/2612.15821#page=30) and on the binary routing of [Abraham, Malkhi and Manku, Papillon](https://arxiv.org/abs/cs/0507034), as adapted to finite intervals in the source paper.

The pointer cost assumes integer division, shifts, arithmetic, Boolean operations and table access. The growing version additionally uses bit length and retains $O((1+\lg a)^2)$ public table words for all epochs up to index $a$ so old pointers can still be queried in constant time. Its append history uses $O(1+\lg a)$ hashes. The bounds concern graph distances and address computation. No claim of constant additive overhead, small practical constants or a specific script implementation is made.

Run `python3 -IB verify.py`. The program checks ranks and selection, compares 6,975,350 shortest distances with the bounds, validates 20,952 explicit paths and measures the number of distinct historical targets needed across cuts. It includes shorter digit variants for exhaustive checks and large integer indices for the specified parameters. Python timings do not measure the word-operation cost.

## Formal scope

[ExpressTree](../../lean/ExpressTree.lean) treats paths on the actual vertex indices. `tree_route` proves descent in at most $B$ steps given the ordered labels and tree jumps. `one_live` proves that references at one level with overlapping leaf intervals share a target. [ExpressPhase](../../lean/ExpressPhase.lean) proves the local phase schedule, including the two physical steps used by a long move. [ExpressBound](../../lean/ExpressBound.lean) proves `ExpressPath.two_pointers`. Given the two layout conditions, increasing labels below $2^B$ on the relevant indices and $B=JL$, any earlier vertex can be reached in at most $B+8L+8D+1$ edges. The label map may be extended increasingly beyond the indices used.

The digit construction satisfying the layout, storage across physical cuts, resource estimates, constant-time operations and growing version are proved in writing. A search through 15 December 2026 for the source, the corresponding questions, back-reference paths, spanners and append state found no matching construction in the papers, repositories and deposits checked. The search is incomplete.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/express-lists/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py ExpressBound
```
