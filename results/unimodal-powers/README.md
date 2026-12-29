# Which positive variables have unimodal powers?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Possible sets of powers](SETS.md) · [Lean theorem](../../lean/PowersConstant.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed**

[Thomas Simon, Remarks 5(b)](https://arxiv.org/pdf/1002.3813v3#page=8) asks whether a positive random variable is multiplicatively strongly unimodal exactly when all its real powers are unimodal.

**Yes for nonconstant variables under [Simon’s density definition (1.1)](https://arxiv.org/pdf/1002.4977#page=2).** A positive constant also passes every power test but has no density. Under the unrestricted product definition the answer is **no**, even for a mixture of two uniform laws.

For $X>0$ almost surely, all powers are unimodal exactly when the law of $\log X$ is log-concave. In fact it suffices to test the rational powers. The decisive quantities are
$$
 M_h(t)=\Pr(e^t<X\le e^{t+h}),\qquad h>0.
$$
Every one of these functions must be log-concave in $t$. A failure gives an open interval of nonzero exponents for which the ratios of interval probability to interval length have a strict dip.

The set of exponents that work is closed and contains zero. **Every such closed set occurs**, even for a variable with a strictly positive continuous density on its compact support $[1,e]$. Thus density of the tested exponents is both necessary and sufficient for a universal test.

## Conventions and prior work

* The [question](https://arxiv.org/abs/1002.3813v3) is in the third version, dated 15 November 2013. [Version 2](https://arxiv.org/abs/1002.3813v2) was a withdrawal notice. The [journal article](https://doi.org/10.1002/mana.201000062) is associated with this preprint. The precise wording used here is from v3.
* Simon's [earlier article](https://doi.org/10.1090/S0002-9939-2010-10697-4) explicitly sets aside the extra mode-zero cases allowed by the unrestricted product definition of MSU. For nonconstant positive variables his criterion is that there be a density $f$ with $t\mapsto f(e^t)$ log-concave. This is equivalent to log-concavity of the density of $\log X$. With the measure or strong-unimodality convention a point mass also qualifies. If one literally requires an absolutely continuous law, a positive constant is the sole exception.
* Simon already explains the forward implication and treats the positive stable family. The converse here uses all interval probabilities and does not assume a density, smoothness or a strict mode. The [direct density proof](PROOF.md#a-direct-proof-of-the-density-criterion) uses the power at exponent one to get a right derivative everywhere. The [log-concavity results of Saumard and Wellner](https://arxiv.org/pdf/1404.5886#page=6) supply the standard identification in the final step.
* Rational exponents also suffice by the [weak closure of unimodal laws](https://arxiv.org/pdf/1811.02873v3#page=68), since $X^{r_n}\to X^r$ almost surely when $r_n\to r$. The interval proof gives a direct test and identifies the class of laws.
* The proof applies a classical characterization of convexity by linear perturbations to the negative logarithm of each interval mass on its positive set. [Khanh and Lassonde](https://arxiv.org/pdf/1502.03897#page=1) trace this principle to Crouzeix. [Apetrii, Proposition 1(iv) and Theorem 13](https://ictp.acad.ro/jnaat/journal/article/download/2007-vol36-no1-art3/Apetrii-pdf/853) gives related density tests for families of functions. The construction in [the second note](SETS.md) realizes each allowed exponent set by a single probability distribution.

## The unrestricted product definition

Under this convention $XY$ must be unimodal for every independent unimodal $Y$. [Ferreira and Simon](https://arxiv.org/pdf/2212.07974v2#page=20) distinguish this property from the density condition, which they call MSU*.

Take $X=UB$ with $U$ uniform on $(0,1)$ and $B$ independently equal to 1 or 2 with equal probabilities. For any independent $Y$, we can sample the pair $(U,B)$ independently of $Y$. Conditional on $BY$, the product $U(BY)$ is uniform between zero and $BY$, or constant at zero. Its CDF is convex to the left of zero and concave to the right. Mixing preserves those properties. Yet $\sqrt X$ has density $3y/2$ on $(0,1)$ and $y/2$ on $(1,\sqrt2)$. The downward jump followed by a strict increase rules out unimodality.

For an exact check, the successive CDF slopes of $\sqrt X$ on $0.9,1,1.1$ are $57/40,21/40$. A mode at or above $1.1$ would require these slopes to increase weakly. On $1.1,1.2,1.3$ they are $23/40,25/40$, which rules out any smaller mode.

## What Lean checks

* [The classification](../../lean/PowersConstant.lean) applies to every probability measure giving full mass to the positive half-line. It splits off point masses and proves they cannot have a density.
* [The density equivalence and the rational test](../../lean/PowersSimon.lean) use pushforwards by real powers and an actual Lebesgue density. The proof bounds [moving probabilities](../../lean/PowersBound.lean) uniformly, constructs [right derivatives](../../lean/PowersRight.lean) and verifies the [change of variables](../../lean/PowersSubstitution.lean).
* [The product counterexample](../../lean/PowersProduct.lean) works for every independent real multiplier, including those with atoms or both signs. Its square root fails the [CDF test](../../lean/PowersBlendRoot.lean).
* The [interval criterion](../../lean/PowersAnswer.lean) and [closedness of the exponent set](../../lean/PowersClosed.lean) hold without a density assumption. The separate [measure-theoretic identification](PROOF.md#standard-identification-of-the-measure-condition) and [realization of prescribed closed sets](SETS.md) are written proofs.

Run the [Lean checker](../../lean/README.md) from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py PowersProduct PowersConstant PowersClosed)
~~~

From this directory, `python3 -IB verify.py` checks examples involving atoms, tilted interval probabilities and finite exponent sets using rational arithmetic.
