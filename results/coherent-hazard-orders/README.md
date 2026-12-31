# Which coherent systems preserve power-mean failure-rate order?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/ClockDual.lean)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

With a common working rule and a common copula, **the system must reduce to one component** if it admits all smooth positive inputs. This holds for every fixed $r>0$ other than one, when the usual stochastic and power-mean failure-rate premises hold separately for each matched component pair.

For two different systems let $A$ and $B$ be their cumulative hazards as functions of the component cumulative hazards. Let $I$ be the set of components relevant to the second working rule. When both systems allow all inputs as defined in the [proof](PROOF.md), the complete test is

- $\partial_i A\ge1$ for every $i\in I$ almost everywhere, and
- for $r>1$, $\|\nabla B\|_{r/(r-1)}\le1$ almost everywhere. For $0<r<1$, the second rule must instead use just one component.

Theorem 1 also covers systems whose admissibility conditions rule out some paths. For each pair of paths ordered on an initial interval it asks for fixed nonnegative weights comparing the component and system hazard powers. If no weights exist, a separating argument gives finitely many intervals on which to spend nearly all the power. Traversing the first path ahead of the second keeps every marginal prefix ordered.

Even knowing both failure and survival diagonals can give the wrong verdict. In a two-component series comparison with $r>1$, a perturbation invisible on both diagonals changes the answer. The proof distinguishes deciding preservation from recovering the entire output law.

## Source and prior work

Ibrahim A. Nafisah and Thamer Manshi, [*Rigidity and Exact Preservation Criteria for Power-Mean Failure-Rate Orders in Reliability Systems*](https://www.mdpi.com/2227-7390/15/1/55), Mathematics 15(1), 55 (2027), [published online 25 December 2026](https://doi.org/10.3390/math0004744793). We address the heterogeneous structure–copula question in §6 Open Problem 1 and the off-diagonal question in Open Problem 2. The example shows diagonal insufficiency in general. It does not classify each set of copulas sharing a prescribed diagonal.

[Navarro and coauthors](https://doi.org/10.1007/s11009-015-9441-z) develop multivariate distortion representations. [Navarro and del Águila](https://doi.org/10.1007/s00184-017-0619-y) study order preservation for heterogeneous systems. The source gives nonunit counterexamples for independent series. A search on 31 December 2026 of the source, related papers, preprints, forums and problem catalogues found no earlier characterization for the two simultaneous componentwise prefix premises. The source had appeared only six days earlier.

## Verification

[ClockDual.weights_iff](../../lean/ClockDual.lean) proves the equivalence between avoiding the strictly positive orthant and admitting normalized nonnegative weights for a convex set containing zero and a point positive in every component coordinate. Its proof uses [separation](../../lean/ClockCone.lean) and [normalization](../../lean/ClockNormalize.lean). Lean also verifies [finite weighted comparisons](../../lean/ClockWeights.lean) and [strict power inequalities](../../lean/ClockSwitch.lean).

The identification of the generators, realization by smooth clocks, derivative tests, Boolean arguments and copula construction are proved in writing. The [exact arithmetic check](verify.py) verifies polynomial identities and bounds in the perturbation example.

From the repository root run

```sh
python3 -IBO results/coherent-hazard-orders/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py ClockDual
```
