# Exchange paths on single-crossing profiles

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/SingleCrossing.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Dong and Peters, §7, p. 21](https://arxiv.org/pdf/2612.13647v1#page=21) ask whether local stability can be preserved when exchanging committee members on a single-crossing profile. Voters are ordered so that their preference between each pair of candidates changes at most once. Each ranking is strict. A committee of size $k$ is locally stable if no group of at least $n/k$ voters unanimously prefers the same outsider to every committee member.

**Yes. Any two such committees can be joined by at most $4k$ exchanges.** Each step removes one member and adds one candidate. Every intermediate committee has size $k$ and satisfies the original threshold, including equality.

For a voter threshold $q=\lceil n/k\rceil$, mark voters $q,2q,3q,\ldots$ in the single-crossing order. All supporters of a given challenge form an interval. Any successful challenge therefore has $q$ consecutive supporters. Thus including all the marked voters’ favourites suffices. [Aziz and coauthors, Proposition 5](https://arxiv.org/pdf/1701.08023), use spaced favourites for an existence result with a different quota. The difficulty here is reaching a committee containing those favourites while keeping stability. The proof first reserves candidates in decreasing order of their position in the first ranking. It then installs the marked voters’ favourites in the opposite order.

The theorem allows any positive integer threshold $q$ with $\lfloor n/q\rfloor\le k$. The bound need not be sharp. Single-peaked preferences use a different restriction, treated [separately](../committee-line/README.md).

## Verification

In the [Lean module](../../lean/SingleCrossing.lean), `SingleCrossing.reserve_pivot` proves stability and protection in the replacement step. `SingleCrossing.reserve_committee` iterates this step for consecutive windows and supplies ordered reservations and a stable route with at most one exchange per reservation. The formal proof prunes to a smallest stable residual set before selecting its active member.

The equivalence of window stability to the voter-count test, the installation of unrestricted favourites, the lift to fixed size and the diameter estimate are written proofs in [§§1, 4 and 5](PROOF.md).

Run the [Python checker](verify.py) with Python 3.10 or later from this directory. It constructs paths and tests each committee against the voter-count definition. Its finite checks include all single-crossing profiles on three candidates with at most three voters up to relabelling the first ranking, as well as examples with repeated rankings and inactive members.

```sh
python3 -IB verify.py
python3 -IBO verify.py
```

From the repository root run `(cd lean && lake env python3 -B check.py SingleCrossing)` to check the formal part.
