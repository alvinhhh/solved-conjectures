# Exchange paths on single-crossing profiles

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Reservations](../../lean/SingleCrossing.lean) · [Connectivity theorem](../../lean/SingleCompletion.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 27 December 2026 UTC**

[Dong and Peters, §7, p. 21](https://arxiv.org/pdf/2612.13647v1#page=21) ask whether local stability can be preserved when exchanging committee members on a single-crossing profile. Voters are ordered so that their preference between each pair of candidates changes at most once. Each ranking is strict. A committee of size $k$ is locally stable if no group of at least $n/k$ voters unanimously prefers the same outsider to every committee member.

**Yes. Any two such committees can be joined by at most $4k$ exchanges.** Each step removes one member and adds one candidate. Every intermediate committee has size $k$ and satisfies the original threshold, including equality.

For a voter threshold $q=\lceil n/k\rceil$, mark voters $q,2q,3q,\ldots$ in the single-crossing order. All supporters of a given challenge form an interval. Any successful challenge therefore has $q$ consecutive supporters. Thus including all the marked voters’ favourites suffices. [Aziz and coauthors, Proposition 5](https://arxiv.org/pdf/1701.08023), use spaced favourites for an existence result with a different quota. The difficulty here is reaching a committee containing those favourites while keeping stability. The proof first reserves candidates in decreasing order of their position in the first ranking. It then installs the marked voters’ favourites in the opposite order.

The theorem allows any positive integer threshold $q$ with $\lfloor n/q\rfloor\le k$. The bound need not be sharp. Single-peaked preferences use a different restriction, treated [separately](../committee-line/README.md).

## Verification

[SingleCrossing.lean](../../lean/SingleCrossing.lean) proves that the reservation procedure preserves stability. [SingleCompletion.lean](../../lean/SingleCompletion.lean) proves the installation of favourites, the passage to full committees and the exchange bound.

The main theorem, `SingleCrossing.local_stability_connected`, assumes strict rankings with the single-crossing interval property on the ordered voters. It derives a candidate order from the first ranking. The predicate `Local` counts all voters who prefer an outsider to every member, then multiplies the count by $k$ and requires it to be strictly less than $n$. The inductive relation `Walk` records the exact number of exchanges and checks both the size and stability of each committee. The theorem `SingleCrossing.stable_committees_connected` covers the general integer threshold.

Run the [Python checker](verify.py) with Python 3.10 or later from this directory. It constructs paths and tests each committee against the voter-count definition. Its finite checks include all single-crossing profiles on three candidates with at most three voters up to relabelling the first ranking, as well as examples with repeated rankings and inactive members.

```sh
python3 -IB verify.py
python3 -IBO verify.py
```

From the repository root run `(cd lean && lake env python3 -B check.py SingleCrossing SingleCompletion)` to check the formal part.
