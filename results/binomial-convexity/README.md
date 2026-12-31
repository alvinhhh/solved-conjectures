# Strict convexity of binomial divergence to Poisson

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/BinConvex.lean)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

**Yes.** Fix a mean $\lambda>0$. For integer $n\ge\lambda$, let
$$
F_\lambda(n)=D_{\rm KL}\big(\operatorname{Bin}(n,\lambda/n)\,\Vert\,\operatorname{Pois}(\lambda)\big).
$$
Increasing the number of trials by one makes a strictly smaller improvement at each step,
$$
F_\lambda(n)-F_\lambda(n+1)>F_\lambda(n+1)-F_\lambda(n+2).
$$
This includes $n=\lambda$ when $\lambda$ is an integer. At mean zero the divergence vanishes identically.

The [proof](PROOF.md) differentiates in the mean. A positive integral
then replaces the changing binomial support with a fixed domain.
Its integrand has positive second derivative in the trial count even
when that count is allowed to vary continuously.

## The question

Chin Wa Lau, Chandra Nair and David Ng, [*A Mutual Information Inequality
and Some Applications*](https://doi.org/10.1109/TIT.2023.3285928) (2023),
single out convexity at fixed mean in
[§III-B(3), p. 10 of the author manuscript](https://davidng-dn.github.io/papers/mutual_information_inequality_journal.pdf#page=10).
Their Corollary 6 fixes the number of trials and varies the success probability.
[Lau’s thesis, p. 49](https://chandra.ie.cuhk.edu.hk/group/thesis/ken_thesis.pdf#page=62)
restates the fixed-mean problem in 2025.

[Yu’s equation (2.6)](https://doi.org/10.3150/09-BEJ216) gives a first-order
comparison. His [Conjecture 1](https://arxiv.org/html/0810.5203v4#S8)
asks for alternating signs at every order.
The binomial assertion fails at high orders, as shown by
[Badalov, Theorem 1](https://doi.org/10.6084/m9.figshare.35204458.v1)
at order 55 and a [separate calculation at order 84](https://github.com/PrincipiaMathOrg/math-solutions/blob/a1b33719539381f690f2658716ce496d796bd7c9/site-backup/mathdb-317893/mathdb-317893-solution.tex).
Those failures leave the sign at order two undecided. We found no
earlier resolution of the fixed-mean convexity question in the sources checked.

## Verification

[BinPositive.pos](../../lean/BinPositive.lean) proves the scalar curvature
inequality for every $s,t>0$ and every real $n\ge1$ with $n>s$.
[BinConvex.strict](../../lean/BinConvex.lean) deduces strict second differences
for any sequence with the stated integrable representation over a nonzero
measure. In (5) the domain is $(0,\lambda)\times(0,\infty)$ with
measure $ds\,dt/t^2$. The derivation of (5) from relative entropy, the
boundary limit, integrability and the interpolation argument are written proofs.

From `lean` run `lake env python3 check.py BinConvex`. Run
`python3 -IB verify.py` here for [independent sample checks](verify.py)
using rational masses and bounds on logarithms. The 289 test cases include
27 boundary cases. The theorem uses no numerical estimates.
