# Which positive variables have unimodal powers?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Possible sets of powers](SETS.md) · [Lean theorem](../../lean/PowersAnswer.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed**

Lean covers the equivalence for interval probabilities, the dense-set test and closedness. The density interpretation and the construction realizing arbitrary closed sets are proved in writing.

Thomas Simon asks in [Remarks 5(b), p. 8](https://arxiv.org/pdf/1002.3813v3#page=8) whether multiplicative strong unimodality (MSU) of a positive random variable is equivalent to unimodality of all its real powers. **Yes for every nonconstant positive variable under [Simon's density definition (1.1)](https://arxiv.org/pdf/1002.4977#page=2).** Under the unrestricted product definition the answer is **no**, as the example below shows.

For $X>0$ almost surely, all powers are unimodal exactly when the law of $\log X$ is log-concave. In fact it suffices to test the rational powers. The decisive quantities are
$$
 M_h(t)=\Pr(e^t<X\le e^{t+h}),\qquad h>0.
$$
Every one of these functions must be log-concave in $t$. A failure gives an open interval of powers for which the density averages on moving intervals have a strict dip.

The set of exponents that work is closed and contains zero. **Every such closed set occurs**, even for a variable with a strictly positive continuous density on its compact support $[1,e]$. Thus density of the tested exponents is both necessary and sufficient for a universal test.

## Conventions and prior work

* The [question](https://arxiv.org/abs/1002.3813v3) is in the third version, dated 15 November 2013. The withdrawn second version was an earlier text. The [journal article](https://doi.org/10.1002/mana.201000062) is associated with this preprint. The precise wording used here is from v3.
* Simon's [earlier article](https://doi.org/10.1090/S0002-9939-2010-10697-4) explicitly sets aside the extra mode-zero cases allowed by the unrestricted product definition of MSU. For nonconstant positive variables his criterion is that there be a density $f$ with $t\mapsto f(e^t)$ log-concave. This is equivalent to log-concavity of the density of $\log X$. With the measure or strong-unimodality convention a point mass also qualifies. If one literally requires an absolutely continuous law, a positive constant is the sole exception.
* Simon already explains the forward implication and treats the positive stable family. The converse here uses all interval probabilities and does not assume a density, smoothness or a strict mode. The [log-concavity results of Saumard and Wellner](https://arxiv.org/pdf/1404.5886#page=6) supply the standard identification in the final step.
* The proof applies a classical characterization of convexity by linear perturbations to the negative logarithm of each interval mass on its positive set. [Khanh and Lassonde](https://arxiv.org/pdf/1502.03897#page=1) trace this principle to Crouzeix. [Apetrii, Proposition 1(iv) and Theorem 13](https://ictp.acad.ro/jnaat/journal/article/download/2007-vol36-no1-art3/Apetrii-pdf/853) gives related density tests for families of functions. The construction in [the second note](SETS.md) realizes each allowed exponent set by a single probability distribution.

## The unrestricted product definition

Under this convention $XY$ must be unimodal for every independent unimodal $Y$. [Ferreira and Simon](https://arxiv.org/pdf/2212.07974#page=19) distinguish this property from the density condition, which they call MSU*.

Take $X=UB$ with $U$ uniform on $(0,1)$ and $B$ independently equal to 1 or 2 with equal probabilities. For any independent $Y$, we can sample the pair $(U,B)$ independently of $Y$. Conditional on $BY$, the product $U(BY)$ is uniform between zero and $BY$, or constant at zero. Its CDF is convex to the left of zero and concave to the right. Mixing preserves those properties. Yet $\sqrt X$ has density $3y/2$ on $(0,1)$ and $y/2$ on $(1,\sqrt2)$. The downward jump followed by a strict increase rules out unimodality.

## Formal scope

[PowerLaw.all_powers_iff](../../lean/PowersAnswer.lean) uses an actual probability measure on the real line assigning full mass to positive numbers. Its powers are pushforwards by real exponentiation. [Unimodality](../../lean/PowersLaw.lean) means a CDF convex up to a mode and concave thereafter. [Reflection](../../lean/PowersReflect.lean) accounts for atoms, including at the mode. The formal conclusion is log-concavity of the masses of every translated half-open interval for the pushforward by the logarithm. No regularity of the input law is assumed. The same file proves `dense_powers_iff` and `rational_suffices`. [PowerLaw.closed_spectrum](../../lean/PowersClosed.lean) proves closedness. The formal tests quantify over nonzero exponents. The spectrum includes zero by definition because the zero power is constant.

The equivalence to the classical density convention uses [two established measure theorems](PROOF.md#standard-identification-of-the-measure-condition) outside Lean. The [realization theorem](SETS.md) is separate. From this directory, `python3 -IB verify.py` checks dyadic intervals with seam atoms, exact tilt inequalities on a finite family of densities, and the signs in the construction for finite prescribed sets. These are finite checks. For compilation and kernel replay see the [Lean instructions](../../lean/README.md).

From the repository root, run the pinned Lean checker.

~~~sh
(cd lean && lake env python3 -B check.py PowersClosed)
~~~
