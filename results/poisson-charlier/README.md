# The Poisson–Charlier divergence bound fails at order three

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/PoissonMatch.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

**A two-point law matches the Poisson mean and variance and violates
the proposed lower bound.** Assign probability $1/97$ to zero and
$96/97$ to 97. The mean and variance are both 96, and the expected
third normalized Poisson–Charlier polynomial is $-4$. The conjecture
would force the divergence from this law to Poisson(96) to be at
least $8$. In fact it is below $768/97<8$.

The [proof](PROOF.md) also shows that for each order $k\ge3$,
no positive constant depending only on $k$ works uniformly in
the Poisson parameter. These counterexamples match the mean.
For $k\ge4$ the construction matches the first $k-3$ factorial moments.

## Sources

Peter Harremoës, Oliver Johnson and Ioannis Kontoyiannis,
*Thinning and Information Projections*, [ISIT 2008, Conjecture 5,
equation (5)](https://ir.cwi.nl/pub/13853/13853A.pdf#page=2) and
[2016 extended version, Conjecture 17, equation (9)](https://arxiv.org/pdf/1601.04255v1#page=6).
The [normalization on page 4](https://arxiv.org/pdf/1601.04255v1#page=4)
uses falling factorials. The conjecture concerns the global inequality
for nonpositive expected coefficients. The fixed-parameter local
theorem and the order-two result are consistent with these examples.

Harremoës and Vignat gave a related [order-three counterexample for
Laguerre polynomials and a Gamma reference law](https://arxiv.org/pdf/1102.2536v1#page=5).
We found no earlier counterexample to the Poisson–Charlier assertion
in the sources checked.

## Verification

[PoissonMatch.matched](../../lean/PoissonMatch.lean) checks the entire
two-point counterexample, including normalization, both factorial
moments, the coefficient and the strict divergence comparison.
[PoissonLarge](../../lean/PoissonLarge.lean) proves both log estimates.
[PoissonAtom](../../lean/PoissonAtom.lean) defines the Poisson masses,
normalized polynomial, expectation and divergence, and checks a
second counterexample concentrated at zero. The extension to every
order is a separate written argument.

From `lean` run `lake env python3 check.py PoissonMatch`.
Run `python3 -IB verify.py` here for the [independent rational check](verify.py).
It evaluates the coefficients in two ways and bounds logarithms by
a convergent series with a remainder estimate. It checks both
third-order laws and examples at orders 4 through 10.
