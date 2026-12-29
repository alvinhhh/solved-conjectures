# Three counterexamples for correlations of adjacent order statistics

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Formal statements](FORMAL.md) · [Lean theorem](../../lean/HungStatements.lean) · [Sources](SOURCES.md)

**✅ Fully Lean verified · Three shape conjectures · Unrefereed · 29 December 2026 UTC**

Take four independent draws from the same distribution. Sort them and compare the three correlations between consecutive observations. Can a symmetric distribution with a single peak at its centre have its **weakest** correlation in the middle?

**Yes.** In fact, examples with just three or four observations disprove all three conjectures in Section III of [Hung, Chen and Balakrishnan (2016)](https://doi.org/10.3103/S1066530716030030). In each example the correlation is the population Pearson correlation of two ranks from the same sample. The lag is one.

1. **Monotone densities.** For $n=4$ the quantile $Q(u)=u^{11}$ gives a strictly decreasing density, yet the three correlations rise strictly to the last position. Reflection gives the increasing-density counterexample. For $n=3$, $Q(u)=u^2$ reverses the separate two-entry comparison. [Chen (2015), Conjecture I](https://arxiv.org/pdf/1503.01075v1#page=15) gave an earlier formulation.
2. **Symmetric densities.** For $n=4$, set $v=2u-1$ and $Q(u)=v+21v^3$. The density has a unique central maximum. The correlations have a strict central minimum.
3. **Concavity.** The same minimum violates the midpoint inequality for the correlations themselves.

## How many peaks are possible?

The [written proof](PROOF.md) goes further. It constructs, for each integer $M\ge 1$ and $n=3M+1$, exactly $M$ strict interior peaks at $2,5,\ldots,3M-1$. This holds both for strictly decreasing densities and for symmetric densities with a strict central mode. The proof also gives a mode rule for power quantiles at every lag.

The [source notes](SOURCES.md) identify the author manuscript used for the conjectures and describe the limits of the literature search. The exponential theorem and Chen’s separate uniform upper-bound question are outside the disproof.

## Verification

From this directory, run the [exact calculation](verify.py) with Python 3.13 and the standard library.

```sh
python3.13 -IB verify.py
python3.13 -IBO verify.py
```

Both commands print [the expected JSON](results.json), including seven profiles of squared correlations, the three peaks at ranks 2, 5 and 8 for $n=10$, and the count of 702 power profiles tested.

The [Lean theorem](../../lean/HungStatements.lean) begins with independent observations from a common law. It checks the density shapes, the distribution of the ranks and all comparisons needed for the three disproofs. The [formal statements](FORMAL.md) describe where the general results go beyond these examples.

From the [Lean directory](../../lean/) with the pinned toolchain and dependencies, run

```sh
lake env python3 -B check.py HungStatements
```
