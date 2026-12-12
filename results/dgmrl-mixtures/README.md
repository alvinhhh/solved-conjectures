# Which finite mixtures preserve decreasing generalized mean residual life?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [All weights](../../lean/MixtureFamily.lean) · [Specified weights](../../lean/MixtureWeights.lean) · [Uniform example](../../lean/MixtureExample.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

For a finite family of laws, **every mixture has decreasing generalized mean residual life (DGMRL) exactly when every mixture of each pair does**. The test permits overlapping supports. For ordered supports we obtain a sharp criterion at a specified mixing probability. In the published example the two laws are uniform on $[1,2]$ and $[3,4]$. With probability $p$ on the first interval the full answer is
$$
p\in[0,7/13]\ \cup\ \{1\}.
$$

## Source question

Stefanos Leonardos, Constandina Koki and Costis Melolidakis, [*A generalization of the increasing generalized failure rate unimodality condition*](https://doi.org/10.1007/s10479-023-05425-z), Annals of Operations Research **336** (2024), 1661–1679. The question following [Example 2 and Fig. 3, §3.1](https://wrap.warwick.ac.uk/id/eprint/177817/1/s10479-023-05425-z.pdf#page=12) asks for conditions under which a mixture retains the DGMRL property. The paper checks $p=1/4$ and $p=3/4$. The [earlier demand formulation, Example 3.3 and following paragraphs](https://arxiv.org/pdf/1805.06327v5#page=8) explicitly considers arbitrary finite mixtures and three ordered components.

A nonnegative random variable $X$ with finite mean is DGMRL when $\mathbb E[X-x\mid X>x]/x$ is nonincreasing for $x>0$ with $\Pr(X>x)>0$. We keep the strict event $X>x$ throughout. This covers the original continuous setting and also permits atoms.

## Choosing the test

* **A specified vector of weights.** Equation (1) in the [proof](PROOF.md) uses two tail statistics per law at each age, the survival probability and the first tail moment. It is a quadratic inequality in the weights.
* **All choices of weights.** Equation (2) eliminates the weights entirely. For each pair of laws it compares one cross term with the geometric mean of the two diagonal terms. The key is that any failure at two ages can be witnessed by a mixture of at most two laws.
* **An ordered pair.** Suppose the lower law lies in $[0,b]$ and the upper DGMRL law is strictly above $b$ almost surely. Only the upper mean matters. Equation (3) gives the exact mean threshold, and (5) decides whether any interior weight works. The lower law need not itself be DGMRL.
* **A convex lower distribution function.** In this case (7) gives a sharp weight cutoff using the supremum of the lower interval slopes. The same formula holds under the weaker terminal chord condition (6). The uniform case (8) is explicit.

## Earlier work

[Navarro and Hernández (2008), especially Proposition 5](https://doi.org/10.1007/s00184-007-0133-8), analyze ordinary mean residual life of finite mixtures, including a derivative decomposition involving pairs. [A later study of residual lifetime and inactivity time](https://www.mdpi.com/2227-7390/10/15/2795) also treats mixture ageing properties. The terminology *anti-star-shaped mean residual life* occurs in [Kayid, Izadkhah and Alhalees (2014), Definition 14](https://doi.org/10.1155/2014/142169).

Our argument compares two ages directly. The planar reduction is an elementary instance of conical Carathéodory, and the two-by-two copositivity criterion is classical. We include both short arguments. Searches through 12 December 2026 located no earlier statement of the DGMRL family test or of the exact cutoff for the example. The searches were limited by indexing and access, and do not establish priority.

## Verification and scope

The [Lean proof registry](../../lean/proofs.json) covers the measure definitions, survival and moment identities, the two-age determinant, both finite-family tests, the ordered-pair criteria, the uniform lower-tail formula and the complete example including pure weights. The general uniform cutoff assumes the displayed uniform survival formula. The example constructs the actual restricted Lebesgue measures. The final written corollary about several ordered uniform intervals is a separate application of the proof, outside the formal claims.

See the [Lean reproduction instructions](../../lean/README.md). From the Lean directory run `lake env python3 -B check.py MixtureWeights`. For independent checks, run the following from this result directory.

```sh
python3 -B verify.py
```

For each rational mixture of uniforms tested, the checker maximizes a quadratic over each entire endpoint interval. It also tests the ordered criterion on 374 mixtures, 1,800 inequalities for separated supports and 7,700 cases of the finite-age reduction. These counts describe diagnostics. No numerical sampling enters the proof.

AI systems developed and formalized the proof and performed independent checks.
