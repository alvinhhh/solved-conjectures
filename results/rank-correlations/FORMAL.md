# Formal scope of the adjacent-rank counterexamples

The Lean statements use the normalized marginal and joint integrals for the ranks of a uniform sample. They include the inequalities for the three small counterexamples.

* [HungBeta](../../lean/HungBeta.lean) evaluates the normalized monomial integrals over the unit interval and the triangle $0<u<t<1$.
* [HungProfile](../../lean/HungProfile.lean) defines the correlation of a polynomial quantile in terms of these moments. It proves strict increase of the power and cubic quantiles, symmetry of the cubic, positivity and the exact squared correlations. Theorems `endpoint_reversal`, `offcenter_maximum` and `symmetric_valley` give the strict inequalities between the correlations themselves.
* [HungBridge](../../lean/HungBridge.lean) identifies the finite sums with the corresponding integrals of the polynomial, its square and its adjacent-rank product. Theorem `corr_eq_integral` gives the complete normalized integral formula for the correlation.

The checked cases are $Q(u)=u^2$ at $n=3$, $Q(u)=u^{11}$ at $n=4$, and $Q(u)=128u-252u^2+168u^3$ at $n=4$. The last polynomial is $v+21v^3+22$, $v=2u-1$. Translation leaves correlation invariant.

The derivation of these rank densities from independent uniforms, the density shapes and reflection argument, the other examples, the rule for the mode of a power quantile, and the construction with an arbitrary number of peaks are in the [written proof](PROOF.md). The Lean files start with the rank integrals.
