# Fractional and integral online matching at every bounded arrival degree

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/BoundedMatching.lean) · [Quantitative bound](SHUFFLE.md) · [Limit](LIMIT.md) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

The verification covers the strict separation conjecture and the exact fractional optimum for pure competitive ratios.

[Bhangale, Chakraborty and Harsha, §6](https://arxiv.org/pdf/2511.16025#page=16) conjecture that the best fractional and randomized integral competitive ratios for unweighted online bipartite matching differ at every online degree bound $d\ge2$. **They do.** For $a=1-1/d$ the ratios satisfy

$$
 I(d)<F(d)=1-a^d .
$$

The authors settled $d=2$. The separation for every $d\ge3$ concerns the two **optimal** ratios. It does not determine the optimal integral ratio for these degrees.

The algorithm knows the offline vertices. Each arriving vertex reveals at most $d$ neighbors, and both sides have unit capacity. Fractional algorithms can split an arrival across neighbors. Integral algorithms can take one free neighbor or skip. Every decision is irrevocable. The input is fixed independently of the algorithm's random choices. The ratio compares expected matching size with the maximum offline cardinality. The upper bounds hold even with a known horizon, equal sides and a perfect-matching promise.

## The obstruction

Start with groups of size $d$ and remove one member of each group after its arrival. If the policy often skips, it has already paid a cost. Otherwise, with uniformly positive probability, enough of the survivors are already matched to fill a group. Choose such a group to be the next arrival. The choice uses the probability distribution at the prefix and can be made before play. A loss bounded below independently of the policy survives the supremum over policies.

[Buchbinder, Jain and Naor, Theorem 5.1](https://theory.stanford.edu/~tim/f07/bjn.pdf#page=9) give the fractional guarantee. [Azar, Cohen and Roytman, Theorem 2](https://arxiv.org/pdf/1604.01697#page=9) give the corresponding non-strict ceiling. [Xu, Lemma 20](https://arxiv.org/pdf/2610.17545#page=34) proves a strict bound for Ranking. The [stronger written estimate](SHUFFLE.md) uses hidden permutations to make Xu's expected bound apply to every integral policy, giving
$$
 F(d)-I(d)\ge \frac{a^{2d-1}}{d^2}.
$$
The [second-order calculation](LIMIT.md) gives $\liminf_{d\to\infty} d^2(F(d)-I(d))\ge\kappa$, with $0.346278469404<\kappa<0.346278469406$. The coefficient is exact for the layered upper bound on $I(d)$.

A targeted search on 29 December 2026 for the cited papers, bounded online degree and the separation of optimal ratios found no earlier argument covering all integral policies at every degree. Priority remains unconfirmed.

## Verification

[BoundedMatching.lean](../../lean/BoundedMatching.lean) uses offline labels from a finite set of natural numbers and stores the revealed neighborhoods newest first. A fractional policy records the cumulative load after each prefix. The differences between consecutive loads are its allocations. A randomized integral policy records the distribution on used sets after each prefix and the joint distribution on old and new used sets at the next step. The support of the latter allows at most one previously unused neighbor to be added, with skipping allowed.

Every algorithm, including one with persistent private memory, supplies those laws by running on each prefix. Conversely, sample the new used set conditionally on the old one using the joint distribution divided by its row sum. Skip on zero-mass rows. The column sums give the prescribed next law by induction. This realizes all the stated expectations. The conditional laws may depend on the entire prefix. A policy defined only for the promised horizon and valid inputs can be extended by skipping when its promise first fails.

The endpoint is `DegreeGap.degree_gap`. The horizon-independent fractional guarantee is `DegreeGap.uniform_fractional`. The integral ceiling and its positive deduction are `DegreeGap.integral_bound`, `DegreeGap.gap_pos` and `DegreeGap.gap_formula`. The fractional part proves a continuous water-filling guarantee against every offline matching and a matching ceiling. For the integral bound it gives a policy-independent positive loss on $N=4d^d$ vertices per side, with a perfect comparison matching. Both ratios take suprema over guaranteed constants, allowing a separate policy for each known offline set and horizon.

The sharper quantitative gap, shuffled-grid distribution, asymptotic coefficient and extension to an additive allowance are written results. The [finite checker](verify.py) enumerates small labelled instances and tests the recurrence and sample policies. It also checks the rational enclosure for the coefficient. The universal separation follows from the Lean proof.

From the repository root with the [pinned Lean setup](../../lean/README.md) run

```sh
(cd lean && lake env python3 -B check.py BoundedMatching)
python3 -IB results/bounded-matching/verify.py
python3 -IBO results/bounded-matching/verify.py
```
