# Formal proof for the reciprocal quadratic in degree seven

All names below belong to the `JacobiCritical` namespace. The two root
modules are [JacobiInterlace](../../lean/JacobiInterlace.lean) and
[JacobiEnclosure](../../lean/JacobiEnclosure.lean). They share the first
eight modules. The [registry](../../lean/proofs.json) lists the 71 definitions
and theorems.

## What the statements mean

The [original conjecture](https://arxiv.org/pdf/1303.2479#page=10)
includes the case $\alpha=\beta=0,\ n=7,\ m=2$. Here $b>0$
and $d\mu=dx/(x^2+b)$ on the closed interval $[-1,1]$.
The ordinary monic polynomial $L_7$ is called `p` and the monic
differential polynomial $Q_7$ is called `q`. The formal operator is
$((1-X^2)q')'$, and its value on $q$ is $-56p$.

* [JacobiMoments](../../lean/JacobiMoments.lean) and
  [JacobiBounds](../../lean/JacobiBounds.lean) evaluate the necessary moment
  recurrences and bound the coefficient of the degree-five Legendre
  polynomial. In the [short calculation](PROOF.md)
  the scale is $a=\sqrt b$, with $J_j(b)=2I_j(a)$.
* [JacobiPolys](../../lean/JacobiPolys.lean) and
  [JacobiMeasure](../../lean/JacobiMeasure.lean) construct the denominator,
  restricted positive measure and monic polynomials. `Admissible`
  includes the degree and positivity of the denominator, finiteness,
  positivity of the integral of every nonzero polynomial square, both
  monic degrees, the operator identity and both lists of integrable
  vanishing moments of orders zero through six.
* [JacobiStructure](../../lean/JacobiStructure.lean) proves uniqueness of the
  ordinary polynomial and of the derivative, and defines `critical`
  by scalar extension of the polynomial derivative to the complex field.
  The pattern predicates give equalities of complete root multisets.
* [JacobiExamples](../../lean/JacobiExamples.lean) proves
  `interval_conjecture_false` by taking $b=10^{-8}$ and $q(0)=0$.
  The theorem `forced_pattern` covers every $0<b\le10^{-4}$.
  `normalization` gives a zero at any chosen complex point by subtracting
  the value there and proves equality of the derivatives. `double_zero`
  and `multiplicity_example` describe a second weight for which the
  derivative has a zero of multiplicity two at an ordinary zero.
* [JacobiNorm](../../lean/JacobiNorm.lean) and
  [JacobiPhase](../../lean/JacobiPhase.lean) prove strict decrease of the
  mixing coefficient, `transition_parameter` (existence and uniqueness
  of the positive $B$ where the coefficient equals $105/572$) and
  `classification` for all positive parameters. The latter contains both
  existence and the conclusion for every admissible real pair.
* `interlacing_iff` identifies strict interlacing with the coefficient
  inequality $c(b)<105/572$, equivalently $b>B$.
  `scale_bracket` certifies
  $159036544329/10^{12}<\sqrt B<159036544330/10^{12}$
  from the arctangent integral and rational bounds on $\pi$.

The statements concern the specified degree and weight family.
The computation $L_7'(0)=-5/132$ at the collision is given in
the [written classification](classification.md).
The formal collision theorem records ordinary root membership.
There is no separate predicate for every complex admissible pair.
The case with the real normalization already refutes the conjecture,
and the normalization lemma transfers the critical points to any
prescribed complex zero. The [extension to variable degree](transition.md)
has a written proof.
