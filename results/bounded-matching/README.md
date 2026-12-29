# Fractional and integral online matching at every bounded arrival degree

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/BoundedMatching.lean) · [Regrouping](REGROUP.md) · [Quadratic size](QUADRATIC.md) · [Shuffled grid](SHUFFLE.md) · [Limit](LIMIT.md) · [Finite checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 29 December 2026 UTC**

The verification covers the exact fractional optimum and the finite lower bound on the gap, including the integral ceiling with an additive allowance.

[Bhangale, Chakraborty and Harsha, §6](https://arxiv.org/pdf/2511.16025#page=16) conjecture that the best fractional and randomized integral competitive ratios for unweighted online bipartite matching differ at every online degree bound $d\ge2$. **They do.** For $a=1-1/d$ the ratios satisfy

$$
 I(d)\le F(d)-\frac1{119d},\qquad F(d)=1-a^d .
$$

The authors settled $d=2$. For every $d\ge3$ the two **optimal** ratios differ. The exact integral optimum for these degrees remains undetermined here.

The algorithm knows the offline vertices. Each arriving vertex reveals at most $d$ neighbors, and both sides have unit capacity. Fractional algorithms can split an arrival across neighbors. Integral algorithms can take one free neighbor or skip. Every decision is irrevocable. The input is fixed independently of the algorithm's random choices. The ratio compares expected matching size with the maximum offline cardinality. The upper bounds hold even with a known horizon, equal sides and a perfect-matching promise.

## Finite constructions

The [basic proof](PROOF.md) uses $4d^d$ vertices on each side and an offline degree bound of $d+1$. It retires a least-likely matched vertex in each group, then uses a positive probability of a fully occupied group to separate the two ratios.

The [quantitative proof](REGROUP.md) uses $d^{2d}$ vertices on each side and an offline degree bound of $2d$. One row in each block supplies a new member to every other row. A quadratic score tracks the number of free labels in a row. Its average over regroupings leaves a nonnegative square, so one fixed regrouping works against the policy's law at the prefix. The construction can be fixed before play and works for arbitrarily large multiples of this size.

The [quadratic-size construction](QUADRATIC.md) uses $65{,}536d^2$ labels on each side, offline degree at most $3d-1$ and a deduction of $1/(256d)$. Two opportunities to serve a row allow us to work with complete blocks without carrying an exponentially large population through successive layers.

Together with the [classical guarantee for Ranking](https://ics.uci.edu/~vazirani/KVV.pdf), this proves that the gap has order $1/d$. The exact leading constant remains open.

[Buchbinder, Jain and Naor, Theorem 5.1](https://theory.stanford.edu/~tim/f07/bjn.pdf#page=9) give the fractional guarantee. [Azar, Cohen and Roytman, Theorem 2](https://arxiv.org/pdf/1604.01697#page=9) give the corresponding non-strict ceiling. [Xu, Lemma 20](https://arxiv.org/pdf/2610.17545#page=34) proves a strict bound for Ranking. The [shuffled grid](SHUFFLE.md) uses hidden permutations to extend Xu's bound to every integral policy. The [limit calculation](LIMIT.md) gives the exact coefficient of $1/d^2$ in the loss for that particular grid.

A targeted search on 29 December 2026 for the cited papers, bounded online degree and the separation of optimal ratios found no earlier argument covering all integral policies at every degree. Priority remains unconfirmed.

## What changes when there are only two choices?

For unweighted requests with two possible neighbors, the best rule is often to take a free neighbor and flip a fair coin if both are free. Even then, the guarantee depends on what the algorithm is told.

* [Maximum degrees on both sides](CAPS.md). If each offline label appears at most $k$ times, the fractional optimum uses $\min(k,d)$ in place of $d$. The integral optimum falls short exactly when $k\ge3$ and $d\ge2$.
* [Exact size versus a size bound](DUEL.md). Suppose $d=2$. If the maximum matching has size exactly five, the sharp integral ratio is $59/80$. If its size is at most five, the sharp ratio is $23/32$. A four-edge optimum gives the worse case. A recurrence gives the answer for every size.
* [Knowing the size](JOINT.md). Now also limit each label to three appearances. At size five the optimum rises to $26/35$. A policy that attains it must bias a particular decision. That bias costs matches on another input with the same first two requests.
* [Known vertex weights](PAIRS.md). With nonnegative offline weights, two choices and fractional allocation, the sharp ratio is $3/4$ at two arrivals and $\sqrt{3}-1$ at three. The best guarantee uniform in the horizon is about $0.73172183$.

## How many vertices are needed?

The [two-stage construction](CARRY.md) and its [finite estimate](FINITE.md) retain information about how many free vertices each group has left. A [linear-size construction](LINEAR.md) gives a gap of at least $0.0008/d$ on $\lfloor 1.8d\rfloor$ vertices per side for all sufficiently large $d$, even with degree at most $d$ on both sides. These three arguments are written proofs.

## Verification

[BoundedMatching.lean](../../lean/BoundedMatching.lean) uses offline labels from a finite set of natural numbers and stores the revealed neighborhoods newest first. A fractional policy records the cumulative load after each prefix. The differences between consecutive loads are its allocations. A randomized integral policy records the distribution on used sets after each prefix and the joint distribution on old and new used sets at the next step. The support of the latter allows at most one previously unused neighbor to be added, with skipping allowed.

Every algorithm, including one with persistent private memory, supplies those laws by running on each prefix. Conversely, sample the new used set conditionally on the old one using the joint distribution divided by its row sum. Skip on zero-mass rows. The column sums give the prescribed next law by induction. This realizes all the stated expectations. The conditional laws may depend on the entire prefix. A policy defined only for the promised horizon and valid inputs can skip forever from the first prefix with no promised completion.

The original endpoint is `DegreeGap.degree_gap`. The horizon-independent fractional guarantee is `DegreeGap.uniform_fractional`. The integral ceiling and its positive deduction are `DegreeGap.integral_bound`, `DegreeGap.gap_pos` and `DegreeGap.gap_formula`. The fractional part proves a continuous water-filling guarantee against every offline matching and a matching ceiling. For the integral bound it gives a policy-independent positive loss on $N=4d^d$ vertices per side, with a perfect comparison matching. Both ratios take suprema over guaranteed constants, allowing a separate policy for each known offline set and horizon.

[DegreeRegroup.lean](../../lean/DegreeRegroup.lean) proves the finite witness in `DegreeGap.Flow.obstruction`, the additive-error version in `DegreeGap.Flow.additive_bound` and the factor $1/(119d)$ in `DegreeGap.Flow.degree_rate`. The same module proves the quadratic-size guarantee at the displayed population in `DegreeGap.Flow.Small.quadratic_population`. It imports [BoundedMatching.lean](../../lean/BoundedMatching.lean).

The new quantitative endpoint is `DegreeGap.Flow.degree_rate`. The proofs for [the two degree bounds](../../lean/DegreeCaps.lean), [weighted fractional requests](../../lean/PairCapacity.lean), [unweighted integral requests](../../lean/DuelExact.lean) and [the effect of hiding the size](../../lean/JointUnknown.lean) each have a separate Lean statement. The linked articles identify the exact statements and distinguish the written extensions.

The comparison with Ranking, shuffled-grid distribution and asymptotic coefficients are written arguments. The [finite checker](verify.py) enumerates small labelled instances, tests the recurrence and sample policies, and checks the rational enclosure for the shuffled-grid coefficient.

From the repository root with the [pinned Lean setup](../../lean/README.md) run

```sh
(cd lean && lake env python3 -B check.py BoundedMatching DegreeRegroup DegreeCaps PairCapacity DuelExact JointUnknown)
for check in results/bounded-matching/*.py
do
    python3 -IB "$check" && python3 -IBO "$check" || exit 1
done
```
