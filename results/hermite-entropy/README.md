# A Gaussian entropy bound at the first differing moment

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/HermiteEntropy.lean)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 31 December 2026 UTC**

**Yes, with orthonormal Hermite polynomials.** Suppose $X$ agrees with a
standard normal $G$ in all moments below an even order $m$, and that
$\Delta=\mathbb E G^m-\mathbb E X^m>0$. Then
$D(X\Vert G)\ge\Delta^2/(2m!)$. For normalized sums of $n$ independent
copies the deficit is $n^{1-m/2}\Delta$, so the inequality holds at
every sample size.

This answers the first conjecture following (13) in
[Harremoës, Johnson and Kontoyiannis, §VII, pp. 8–9](https://arxiv.org/pdf/1601.04255v1#page=8).
The proof explains the normalization and gives a counterexample if
one substitutes monic polynomials while leaving the denominator unchanged.
The separate question about the asymptotic rate is outside this result.

## Argument

One can change all lower coefficients of a polynomial test without
changing its expectation gap. Holding the Hermite recurrence coefficient
fixed past a selected degree controls the negative part of the test.
A convexity argument reduces the continuum of possible deficits to
endpoint inequalities.

* [Orders 2 through 158](FINITE.md) use a [table of intervals](grid.json)
  and two independent rigorous integration methods. The
  [second method](ALTERNATE.md) uses complex Taylor remainder bounds.
* [Orders 160 and above](EFFECTIVE.md) use uniform estimates for Hermite
  polynomials and an explicit Chebyshev recurrence. Two tables of
  constants have a rational arithmetic check.


## Reproduction

In this directory, with Python 3.11 or newer in a virtual environment,
run

```sh
python -m pip install python-flint==0.9.0
python -IBO finite_check.py
python -IBO verify.py
python -IBO check_constants.py
```

The first two commands after installation each check 79 even orders,
450 intervals and 821 positive endpoint tests. They share the interval
choices and the Arb arithmetic library. They use separate polynomial
and integration implementations. The last command uses only the
standard library.

## Formal scope

[HermiteEntropy.lean](../../lean/HermiteEntropy.lean) proves
`HermiteDeficit.entropy_bound` for probability measures, using extended
real relative entropy. It assumes the integrability conditions, the test
expectation gap and the exponential remainder estimate.
[HermiteConvex.lean](../../lean/HermiteConvex.lean) proves the kernel
identity, continuity, convexity and passage from two integral bounds
to the entire closed interval. The moment reduction, polynomial construction,
analytic estimates and computer certificates are outside Lean.
