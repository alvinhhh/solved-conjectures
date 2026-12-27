# Which paired ranks preserve total positivity?

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

Draw $n$ independent pairs $(X_i,Y_i)$ and sort the two columns separately. Take the $r$th smallest $X$ and the $s$th smallest $Y$. The two values can come from different pairs. [Huang, Dou, Kuriki and Lin (2013), §4](https://doi.org/10.1016/j.jmva.2012.07.009) ask three questions about this construction.

A nonnegative function is **TP₂** if its values at the four corners of every rectangle, arranged by increasing row and column coordinates, form a matrix with nonnegative determinant.

1. **Joint CDF.** If the input CDF is TP₂, so is the output CDF for every rank pair. This includes distributions with atoms.
2. **Density.** For each $n\ge 2$, only $(1,1)$ and $(n,n)$ preserve the existence of a TP₂ density for every input with one. Already at $n=2$, taking the larger $X$ and the smaller $Y$ can give a law with no TP₂ density.
3. **Pearson correlation.** Choose one rank uniformly and independently of the sample and use it in both columns. This preserves both marginal laws but can reverse the ordering of two input correlations. The same two polynomial copulas give a strict reversal for every $n\ge 2$. Both have uniform margins and strictly TP₂ densities on the unit square.

The [short examples](short/README.md) give the two negative answers using a nine-cell density and two four-point distributions. The [proof](PROOF.md) treats all sample sizes. The [source notes](SOURCES.md) give the original statements, earlier formulas and related results.

## Verification

From this directory, run the two exact calculations with Python 3.13 and the standard library.

```sh
python3.13 -IB verify.py
python3.13 -IBO verify.py
python3.13 -IB short/check.py
python3.13 -IBO short/check.py
```

[verify.py](verify.py) checks 285 density determinants for $2\le n\le 10$ and integrates the size-two correlation difference. Both modes print [the same four lines](results.md). [short/check.py](short/check.py) enumerates the two short examples and prints [the expected JSON](short/results.json).

Lean covers **only the size-two counterexamples to Conjectures 2 and 3**. [PairedLaw](../../lean/PairedLaw.lean) rules out every Borel measurable TP₂ density for the mixed extremes of the nine-cell example. [PairedPearson](../../lean/PairedPearson.lean) proves strict reversal for the four-point laws. The CDF theorem, the full density classification and the smooth reversal for all sizes are proved in writing. See [formal scope](FORMAL.md).

From the [Lean directory](../../lean/) of the full checkout with the pinned toolchain and dependencies, run

```sh
lake env python3 -B check.py PairedPearson PairedLaw
```
