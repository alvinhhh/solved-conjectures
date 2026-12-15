# One approval and the Simpson index

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/HousingVacancy.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

## Question and answer

Paula Böhm, Robert Bredereck, Tom-Lukas Breitkopf, Till Fluschnik and Leon Kellerhals, [*Stable Housing Allocation with Diversity Indices*](https://arxiv.org/abs/2612.16908v1), [§5, p. 9, immediately after the proof of Theorem 7(iv)](https://arxiv.org/pdf/2612.16908v1#page=9), ask whether the polynomial-time result for agent stability with one approval per agent extends from Richness to the Simpson index.

**Yes.** A stable assignment can be found in polynomial time whenever one exists. Applicants may have at most one approved unit each. A unit may have arbitrarily many applicants. This is a separate question from the parameter bounds in §6.

A vacant unit can be stable when filling it would lower the diversity of its house. The algorithm tries a short list of prices for leaving a unit vacant. At each price it minimizes the sum of squared final label counts plus a vacancy charge. A suitable price exists whenever the house admits a stable assignment. At that price even an arbitrary tied optimum works. For example, with initial counts $(1,1)$ and two applicants of the first label for one unit, leaving it vacant is stable. Choosing either applicant allows the other to replace them at equal score.

## Sources and search scope

The proof uses the [model in §2](https://arxiv.org/pdf/2612.16908v1#page=5) and the independent-house observation in Theorem 7(iv). The new argument uses a vacancy inequality, a bound on occupied counts obtained by removing selected occupants, and a quadratic identity for all tied minimizers. The optimization step uses standard [polynomial-time weighted bipartite assignment](https://math.mit.edu/~goemans/18453S17/matching-notes.pdf#page=7).

On 15 December 2026 the [arXiv record](https://arxiv.org/abs/2612.16908) listed v1, submitted 10 December. Searches covered the title and identifier, the authors, the stability terminology, citations, preprints, public discussion and repositories. The [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/26e8ea0280ab43a5507e500fb890d152258134fd), [Flare](https://github.com/FlareZ123/sniper/tree/953b5481022c7dfae42c68a216a0e22bad615907), [TrureTuring](https://github.com/the-omega-institute/trureturing/tree/2d94fb70c0e1ab5367888eae0915eb9f305f6265), [AFTD](https://github.com/rainwangphy/aftd-platform/tree/c98cdd45ea4fad6d9ad0cac28188c81e762c9b87) and [SCOPE](https://github.com/SCOPE-Science/SCOPE2026/tree/213b68b61c092f4355816dd0f2f5120641e70332) were among the collections checked. We found no earlier matching resolution. The paper is recent, citation indexing may lag, and some forum pages were inaccessible. These searches cannot establish priority.

## Verification

[HousingVacancy.lean](../../lean/HousingVacancy.lean) treats one house after reducing the applicants to two relations. A label is offered if present and eligible if present exactly once at that unit. `Stable` tests occupied counts and strict vacancy inequalities against all offers. `HousingVacancy.one_approval` proves equivalence of existence in this model and success of at least one trial for any optimizer satisfying `Best`. It includes price selection, capping, preservation of the strict inequality and the proof for arbitrary tied optima. `optimum_exists` proves existence of a minimizer. Two algebraic lemmas check the score comparisons.

The [written proof](PROOF.md) supplies the passage from the original individual matching and real scores to these integer tests, the implementation of `Best` by weighted matching, the combination of houses and the polynomial time and bit bounds. Those steps remain outside Lean.

All 15 registered declarations passed a clean Lean 4.35.0 build, fresh import and kernel replay. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup](../../lean/README.md), then run from the repository root.

```sh
(cd lean && lake env python3 -B check.py HousingVacancy)
python3 -B results/housing-vacancy/verify.py
```

The optional Python 3.10+ checker uses integer assignment costs and exact rational deviations by individual applicants. On 2,162 small houses it compares the matching algorithm with exhaustive enumeration and checks all tied optima. There are 744 infeasible houses and 1,602 ties among the 12,331 price trials. The tests include repeated labels, units without applicants, an empty label set and 51-digit initial counts. The proof does not rely on these finite checks.
