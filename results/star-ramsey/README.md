# Three two-leaf stars and a triangle

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/StarRamsey.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Counterexample · Unrefereed · 26 December 2026 UTC**

[Miralaei and Shahsiah, Conjecture 5.4, p. 12](https://www.researchgate.net/publication/340234993_On_the_multicolor_size_Ramsey_number_of_stars_and_cliques) predict a restricted size Ramsey number of 30 when three colors each target a two-leaf star and the fourth targets a triangle. The [published paper](https://doi.org/10.1016/j.disc.2020.111899) gives an upper bound which remains valid.

**The equality fails.** On nine vertices, delete the edges of two disjoint four-cycles from the complete graph. Every coloring of the 28 remaining edges gives a target in its assigned color. Eight vertices still permit avoidance, so this is a counterexample at the required Ramsey order.

[Low’s Theorem 2.3 in the first version](https://arxiv.org/pdf/2612.04750v1#page=3), retained as [Theorem 7.1 in the revision](https://arxiv.org/pdf/2612.04750v2#page=14), already implies forcing by this deletion pattern. The proof here uses a direct five-vertex argument. No historical priority is claimed.

## General odd capacities

A [written supplement](ODD.md) gives an exact formula for arbitrary positive star capacities with an odd number of odd entries, apart from two remaining ranges. It includes infinitely many counterexamples with pairwise distinct star sizes. For example, three stars with 2, 4 and 6 leaves versus a ten-clique have restricted size 4,048, two below the prediction.

Two ranges remain open for a formula uniform in the auxiliary palette. With three two-leaf stars they start at auxiliary threshold seven, and with five they start at threshold eight. The general argument cites external graph theorems, including a proof of the Borodin–Kostochka conjecture in the large-degree range.

| Two-leaf stars | Auxiliary threshold | Order | Restricted size | Proof |
|---:|---:|---:|---:|---|
| 3 | 5 | 17 | 120 | [Computer-assisted](FOUR.md) |
| 3 | 6 | 21 | 190 | [Computer-assisted](FOUR.md) |
| 5 | 5 | 25 | 276 | [Written](SIX.md) |
| 5 | 6 | 31 | 435 | [Written](SIX_MORE.md) |
| 5 | 7 | 37 | 630 | [Written](SIX_MORE.md) |

## Scope

`StarRamsey.counterexample` proves the three Ramsey orders, evaluates the predicted size and disproves that value. `StarRamsey.host_forces` covers every coloring of the host, and `StarRamsey.restricted_upper` proves that the minimum is at most 28. The [written proof](PROOF.md) also establishes the matching lower bound of 28, uniqueness up to isomorphism, and a separate boundary example with a four-clique. These additional statements and the supplements are outside the formal theorem.

From the repository root run `(cd lean && lake env python3 -B check.py StarRamsey)` for the formal verification and `python3 -IB results/star-ramsey/verify.py` for the finite checks.

The [arithmetic and small cases](odd_check.py) and [four-cycle enumeration](four_check.py) use the Python standard library. Run `python3 -IB results/star-ramsey/odd_check.py` and `python3 -IB results/star-ramsey/four_check.py` from the repository root.
