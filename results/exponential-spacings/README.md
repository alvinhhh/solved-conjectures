# Dependence between the gaps in an exponential race

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Deletion](ASSOCIATION.md) · [Triples](TRIPLES.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Start independent exponential clocks of positive rates. Each clock rings once. Write $D_1$ for the wait until the first ring and $D_i$ for the wait between rings $i-1$ and $i$.

**A long wait makes another long wait more likely.** For any $1\le i<j\le n$ and $x,y>0$,
$$
 \Pr(D_j>y\mid D_i>x)\ \ge\ \Pr(D_j>y).
$$
The same two waits have nonnegative covariance. Both inequalities are strict whenever $i>1$ and the rates are not all equal. In either exceptional case the waits are independent.

The [proof by insertion](PROOF.md) gives more. Any two increasing square-integrable functions of the entire list of gaps have nonnegative covariance. When the rates differ, the covariance is positive as soon as each function depends on at least one wait after the first. The two functions can depend on different waits. The theorem gives the exact equality criterion, including for equal rates.

## Why the fastest clock comes last in the construction

Generate the order of the rings first. At each ring the chance that a particular remaining clock wins is its rate divided by the remaining total. Given this order, successive waits are independent unit exponentials divided by the successive totals.

Build the order one clock at a time, inserting a fastest clock into the existing list. Moving that clock earlier in the list can only lower the total rate left after each ring. The insertion probabilities have a useful feature too. Lowering the old totals makes early insertion more likely. A single uniform draw per insertion can therefore move all the waiting times in the same direction.

For example, start with two clocks of rate $1$ and add one of rate $3$. The three possible sequences of remaining totals before each ring are $(5,2,1)$, $(5,4,1)$ and $(5,4,3)$. Putting the fast clock first instead of last leaves the first wait unchanged and stretches both later waits. The strictness proof tracks this effect through every later insertion.

## Other proofs and prior work

[Khaledi and Kochar (2000), pp. 466 and 472](https://web.pdx.edu/~kochar/Papers/d_papers/PEIS2000.pdf#page=6) conjectured nonnegative covariance for each pair and treated three clocks. [Hu, Wang and Zhu (2006)](https://doi.org/10.1080/03610920600672237) studied the multiple-outlier model. [Ireland (2026)](https://aixiv.online/abs/2612.12135) gave several further cases, including every pair through four clocks. His Theorem 4 and the [rank-unimodality result](../exponential-ranks/README.md) already imply the covariance inequality.

The insertion proof uses [Gnedin’s conditional insertion probabilities](https://arxiv.org/html/2309.15799v1). The passage from increasing functions of independent variables to association is classical, see [Esary, Proschan and Walkup, §2](https://www.stat.cmu.edu/~brian/720/week02/esary-proschan-walkup-1967.pdf#page=3). Inserting in order of weight gives the monotonicity needed for the full vector and the equality cases. Two other arguments help separate the conclusions.

* [Deletion and weighted averages](ASSOCIATION.md) proves association directly by conditioning on the first clock and comparing mixtures of smaller races.
* [Cancellation on triples](TRIPLES.md) proves the two-gap inequalities. It develops [Ireland’s first-failure argument](https://github.com/dylanireland/exponential-spacings-covariance/blob/fe7b4cff981513e1f463cc57ae44fa0c4d25e223/paper.tex) and gives a separate algebraic explanation of the sign.

A search of public papers, citations and repositories on 31 December 2026 found no earlier proof of the full association and equality theorem for arbitrary rates. The accessible material for [Zhang and Wu](https://doi.org/10.1177/1748006X251362521) and [Zhang, Chapter 7](https://doi.org/10.1007/978-981-96-7151-9_7) concerns conditional spacings. The full assumptions of those results could not be verified.

## Verification

[RaceInsert.lean](../../lean/RaceInsert.lean) proves that the insertion probabilities sum to one and that the residual update is monotone, for rational inputs under the stated inequalities. [RaceTripleCore.lean](../../lean/RaceTripleCore.lean) checks the rational comparison steps, six-term cancellation and sign tests for the proof on triples. The joint density, the construction for real rates, the probability inequalities, the passage to arbitrary populations and the equality criterion for general tests are proved in writing.

After the [Lean setup](../../lean/README.md), run from the repository root

```sh
(cd lean && lake env python3 -B check.py RaceInsert RaceTripleCore)
python3 -IB results/exponential-spacings/verify.py
python3 -IB results/exponential-spacings/insertion.py
```

[The moment checks](verify.py) compare small races with an independent inclusion–exclusion calculation. [The insertion checks](insertion.py) compare the two order laws, exhaust the uniform intervals between thresholds for small lists and exhibit positive-probability changes at each later gap. Both scripts use exact arithmetic on finite examples.
