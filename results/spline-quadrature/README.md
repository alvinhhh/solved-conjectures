# A counterexample to the interpolatory spline quadrature bound

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Identity map](../../lean/SplineAffine.lean) · [Nonlinear map](../../lean/SplineMapped.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**Answer.** The conjectured upper bound fails on a single cubic element with constant density and identity geometry. At the four nodes $0,1/6,5/6,1$, the unique weights are $-1/10,3/5,3/5,-1/10$. Their absolute values sum to $7/5$, while the alternating cubic has maximum absolute value $7\sqrt{21}/27<7/5$.

There is also a failure at mapped Demko points. For the regular cubic map $F(t)=(20t^3+3t)/23$ the alternating spline has norm one, but the first weight is $-1/138$. Both constructions use the physical interval $[0,1]$ with density one.

## The conjecture

Yannis Voet and Espen Sande, [*On the prospects of interpolatory spline bases for accurate mass lumping strategies in isogeometric analysis*, arXiv:2510.13510v2, §4.2, Conjecture 4.20 and Remark 4.21](https://arxiv.org/html/2510.13510v2#S4.Thmdefinition20) (2025). The [published version](https://doi.org/10.1016/j.cma.2026.118762) states the bound as [Conjecture 4.1, followed by Remark 4.3, p. 13](https://infoscience.epfl.ch/server/api/core/bitstreams/db4f0530-9e9a-43a7-8737-7c6871f351d9/content#page=13). The same bound appears in [v1 as Conjecture 4.19](https://arxiv.org/html/2510.13510v1#S4.Thmdefinition19).

At an ordered set of unisolvent nodes let $c$ interpolate alternating signs, and let $w_i$ be the integrals of the cardinal splines. The proposed bound is
$$
I(1)\le\sum_i|w_i|\le\|c\|_\infty I(1).
$$
The lower inequality follows from exactness on constants. The examples violate the upper one. The key distinction is between the sign pattern of the actual weights and the prescribed alternating signs. For the first example the pattern is $(-,+,+,-)$, so the alternating interpolant misses the full variation.

The geometry convention comes from [§2](https://arxiv.org/html/2510.13510v2#S2) and the nodes and physical moments from [§4.1](https://arxiv.org/html/2510.13510v2#S4.SS1). The second example uses this convention. It leaves positivity at ordinary Demko nodes under constant density and identity geometry as a separate question.

## Earlier work and scope

Negative interpolatory weights are familiar. In particular [Calabrò and Corbo Esposito (2009), §3.2 and §5](https://doi.org/10.1016/j.cam.2008.10.022) give negative endpoint weights at Chebyshev extrema for binomial measures. For unit density an ordinary Clenshaw–Curtis rule on the reference cubic is positive. The Jacobian of a non-affine geometry changes the cardinal moments. The ordinary cubic example already refutes the stated bound without any change of measure.

A search on 12 December 2026 UTC checked both arXiv versions, the published paper, later references, public problem and solution collections, and the terminology of Demko points, alternating splines, interpolatory mass lumping and quadrature stability. No earlier answer to the specific bound was located. Citation coverage was incomplete, and the full text of [Voet’s thesis](https://doi.org/10.5075/epfl-thesis-11727) was unavailable. No claim of priority is made.

## Verification

The [model](../../lean/SplineModel.lean) expresses the single cubic span as all polynomials of degree at most three pulled back through the geometry. Its identification with the open Bernstein span is the usual basis equivalence spelled out in the proof. Both examples prove regular geometry, ordered nodes including endpoints, unique interpolation on the interval for arbitrary data, exactness on the whole space, unique weights, alternation, the actual uniform norm and strict failure of the bound.

* [`SplineBounds.identity_counterexample`](../../lean/SplineAffine.lean) disproves the identity-map bound.
* [`SplineBounds.mapped_answer`](../../lean/SplineMapped.lean) gives the nonlinear example, including its negative weight and variation $70/69$.

Follow the [Lean reproduction instructions](../../lean/README.md). The [registry](../../lean/proofs.json) lists 47 names in five modules. From the repository root, run `(cd lean && lake env python3 -B check.py SplineMapped)` for both examples. An independent exact check uses only the Python standard library. From this directory run

```sh
python3 -B verify.py
```

This reconstructs the cardinal functions and Bernstein systems, checks the moments and norm identities, and verifies the additional one-parameter family and two-piece quadratic in the proof. These last two extensions are outside the Lean claims.

AI systems developed and formalized the proofs and performed independent checks. The result has not been peer reviewed.
