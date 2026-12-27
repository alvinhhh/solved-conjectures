# When wrapped ranks have a uniform weak limit

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

The empirical rank process in [Lalancette and Zimmerman, Conjecture 1](https://arxiv.org/html/2509.26635v1#Thmconj1) has a weak limit in the supremum norm **exactly when the generator has a continuous representative on the circle**. Equivalently, the density must agree almost everywhere with a continuous function on $[0,1]$ whose endpoint values coincide.

For $f(t)=2t$ and signature $(0,1)$, the laws have no weakly convergent subsequence in the supremum norm. Replacing observations by [marginal ranks](https://arxiv.org/html/2509.26635v1#S4.E31) reverses enough pairs near the diagonal to move appreciable mass across the cut at zero. The [counterexample](PROOF.md) gives a uniform lower bound on the probability of this excursion.

## The corrected statements

* The [limit theorem](LIMIT.md) covers every fixed signature in dimension $d\ge2$. The limit is a Brownian bridge evaluated at the generator CDF $F$, plus $(f(0)-f(t))\xi$ for an independent centered Gaussian variable $\xi$.
* For $0<r<1/6$, an [error of order $O_{\mathbb P}(n^{-r})$](REGULARITY.md) is possible exactly for circular Hölder regularity of order $2r$. Thus the requested improvement over $n^{-1/10}$ is possible exactly for densities with a circular Hölder representative of some order strictly greater than $1/5$. These couplings preserve the iid law at each sample size. Requiring nested iid prefixes and the same limit random variable changes the conclusion.
* The [local Wiener representation](REGULARITY.md) has an additional condition. At a point where $f(x)>0$ it is equivalent to absolute continuity and a square-integrable derivative on some neighborhood. The proof gives the criterion at zeros as well.
* A [direct argument](DENSITY.md) establishes the interior density estimator's normal limit from [Proposition 12](https://arxiv.org/html/2509.26635v1#Thmprop12) for a fixed true signature under the stated local, kernel and bandwidth hypotheses. It allows unequal endpoint limits.

## Verification

[WrapMoment.lean](../../lean/WrapMoment.lean) proves finite-law probability bounds under moment, symmetry and deterministic hypotheses. [WrapWeak.lean](../../lean/WrapWeak.lean) proves a closed-set obstruction to weakly convergent subsequences, including a version for differences of evaluations. The rank model, verification of those hypotheses, application to the counterexample and the corrected statements are written proofs.

Follow the [Lean instructions](../../lean/README.md) for both modules. The [finite checker](verify.py) tests the constants and convolves twelve conditional rank laws exactly. Run both commands from this directory with Python 3.9 or newer.

```sh
python3 -IB verify.py
python3 -IBO verify.py
```
