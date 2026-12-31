# The quadratic Laguerre bound fails for small Gamma shapes

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/LagUniform.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

**No.** The uniform law on $[1/2,3/2]$ has negative expected
normalized second Laguerre polynomial at shape $1/100$.
Its divergence from the Gamma law is at most $7$, while the proposed
lower bound is at least $8$.

The [proof](PROOF.md) also gives counterexamples for every shape
$0<s\le1/100$. For this single uniform law the squared expectation
grows like $1/s$, while the divergence grows at most logarithmically.
No positive constant in front of the square works for all shapes.

## Question and scope

Peter Harremoës and Christophe Vignat,
[*Lower bounds on Information Divergence*, 2011, Conjecture 9,
equation (2), page 3](https://arxiv.org/pdf/1102.2536v1#page=3).
For $\alpha>-1$ and Gamma shape $s=\alpha+1$ with unit scale, must
the divergence to that Gamma law be at least half the square of
the expected normalized second Laguerre polynomial whenever this
expectation is nonpositive?

The source specifies order two in its introduction to the conjecture
and in the formula. Its spare $k$ does not occur in the inequality.
Our uniform law has mean one. The conjecture allows a mean different
from $s$. The argument leaves open any further restriction requiring
a matching mean or restricting the shapes to $s\ge1/2$ beyond
the cases already proved.

## Related results

The authors give a local inequality in Theorem 12 and prove the
quadratic bound for large $\alpha$ and for integral $2\alpha$
in [Theorems 15 and 16](https://arxiv.org/pdf/1102.2536v1#page=4).
Their [counterexample in Section V](https://arxiv.org/pdf/1102.2536v1#page=5)
concerns the third Laguerre polynomial. The present example concerns
the second. A search on 31 December 2026 of the
[preprint record](https://arxiv.org/abs/1102.2536), citing works,
preprints, mathematics forums and public solution catalogues turned
up no previous resolution of this second-order question for all shapes.

## Verification

* [LagUniform.lean](../../lean/LagUniform.lean) proves
  `LagCounter.laguerre_counterexample` at $\alpha=-99/100$ with
  Mathlib's extended-real `klDiv`. It checks the strict sign and
  strict comparison, including integrability.
* [LagDensity.lean](../../lean/LagDensity.lean) identifies the Radon–Nikodym
  derivative on the interval and checks the probability law.
* [LagPolynomial.lean](../../lean/LagPolynomial.lean) and
  [LagGamma.lean](../../lean/LagGamma.lean) prove the pointwise estimates.

Run `lake env python3 check.py LagUniform` from `lean`.
For the independent [rational calculation](verify.py), run
`python3 -IB verify.py` here. It integrates the polynomial exactly and
bounds the logarithms by convergent series with explicit remainders.
The interval of shapes and the limiting argument are written proofs.
