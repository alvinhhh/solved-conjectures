# Raw voting scores and local monotonicity

[Catalogue](../../README.md) · [Four-score proof](PROOF.md) · [Shift counterexample](SHIFT.md) · [Lean](../../lean/JohnstonRegion.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

How much weight must a blend of two voting scores put on the first score to ensure that heavier voters never score lower? Freixas and Kurz study this cost over games with **at most** a specified number of voters. All scores here are raw. Normalizing the scores separately can change the answer.

* **Johnston and Deegan–Packel.** For weighted games and strong weighted games on at most $n$ voters the exact minimum Johnston share is the maximum of zero and $1-(n+k+1)/((k+1)(n-k))$ over $1\le k<n$. For proper games omit $k=1$. At nine voters the value is $11/24$, improving the $11/25$ lower bound in [Lemma 15](https://arxiv.org/pdf/1411.0944v1#page=21). The [proof](PROOF.md) also characterizes all admissible blends of Banzhaf, Johnston, Public Good and Deegan–Packel on weighted and proper weighted games.
* **Banzhaf and Shift.** The construction discussed [after Lemma 10](https://arxiv.org/pdf/1411.0944v1#page=19) falls short at 39 voters. The game with quota 765 and weights 391, 390, eleven copies of 34 and twenty-six copies of 15 requires a strictly greater Banzhaf share. The [counterexample](SHIFT.md) compares exact game costs. It leaves the global optimum open.

## Earlier work

The [preprint](https://arxiv.org/abs/1411.0944v1) supplies the numbering used here. See also the [author revision](https://upcommons.upc.edu/bitstream/handle/2117/86881/cost-local-monotonicity_rev3.pdf) and [journal article](https://doi.org/10.1016/j.ejor.2015.11.030). The [Banzhaf and Public Good proof](https://github.com/alvinhhh/solved-conjectures/blob/b5f3a8655c188f5489379d9f61acc9a42090c5a1/results/local-monotonicity/PROOF.md) already uses substitution witnesses and one-player extensions. The four-score argument also tracks changes in the number of critical players. The Shift question concerns exact tightness of the proposed construction. It is separate from the paper’s numbered Conjecture 1.

## Verification

[JohnstonRegion](../../lean/JohnstonRegion.lean) proves the rational inequalities and the sum over an injective assignment of exceptional coalitions to extensions. The theorem `region_iff_universal` characterizes the region on this abstract finite data. The theorems `cost_isLeast_universal` and `nine_ten_costs` give the least rational share in this model and the evaluations at nine and ten voters. The module also proves the two quota tests. It uses only `propext`, `Classical.choice` and `Quot.sound`.

The extraction of this data from games, realization of the witnesses as games in each class, proper singleton case, real coefficients, asymptotic estimates and Shift argument are written proofs. The [exact checker](verify.py) enumerates all 7,768 labelled simple games through five players and checks both sharp families through twelve. The [Shift checker](verify_shift.py) enumerates the two 39-voter games by coalition type. The [range check](verify_range.py) compares the integer sums in the extension.

From the repository root run

~~~sh
(cd lean && lake env python3 -B check.py JohnstonRegion)
python3 -B results/johnston-deegan-packel/verify.py
python3 -B results/johnston-deegan-packel/verify_shift.py
python3 -B results/johnston-deegan-packel/verify_range.py
~~~
