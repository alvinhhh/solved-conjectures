# When does averaging increase a Lévy law?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [One copy](ADDITIVE.md) · [Projections](PROJECTIONS.md) · [Sharp thresholds](MIXED.md) · [Lean theorem](../../lean/LevyDrift.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed**

[Liu and Mao, *Risk diversification for infinitely divisible distributions*, conclusion, p. 22](https://arxiv.org/pdf/2609.25452v2#page=22) ask for characterizations allowing infinite variation and multidimensional jumps in unrestricted directions. We compare laws at every positive time. The components may have infinite means.

## Answer for independent copies

Let $h_+(u)=\nu((1/u,\infty))$ and $h_-(u)=\nu((-\infty,-1/u))$ for $u>0$, with both functions zero at zero. Write $c_\pm=\lim_{u\to\infty}h_\pm(u)/u$.

* For **every majorization comparison**, relation (2), require $h_+$ concave and $h_-$ convex.
* For **a single copy versus any weighted average**, relation (1), replace those requirements by subadditivity of $h_+$ and superadditivity of $h_-$.

In either line the exact additional requirements are a zero Gaussian part and $h_+\ge h_-$, equivalently a zero Gaussian part and finite slopes $c_+\ge c_-$. The drift is arbitrary. If $a$ is the more concentrated probability vector and $b$ the more balanced one, the largest rate $d$ for which adding $dt$ to the first weighted sum still gives stochastic domination by the second for all $t>0$ is
$$
 d=(c_+-c_-)\,[H(b)-H(a)],\qquad H(w)=-\sum_i w_i\log w_i.
$$
In the second line take $a$ to be a vertex. No optimality claim is made for a shift tested at one time.

The [main proof](PROOF.md) also supplies a sufficient condition on the whole line for [Chen, Hu, Shneer and Zou, §5, p. 20](https://arxiv.org/pdf/2505.01739#page=20), with a nonstable example of full support. This application concerns infinitely divisible laws. It does not classify all laws at one time.

## Dependent components

[The projection criterion](PROJECTIONS.md) tests the projected Gaussian variances, both projected tails and the drift difference left by clipping. For a [mixed-direction stable family](MIXED.md), the one-coordinate and majorization comparisons start at two different explicit thresholds. The same thresholds hold after adding independent, asymmetric components of infinite variation.

## Scope of verification

* [LevyBalance](../../lean/LevyBalance.lean) proves the finite majorization inequalities for tails and entropy, with majorization expressed by a doubly stochastic matrix. [LevyLimit](../../lean/LevyLimit.lean) proves existence of both finite slopes from the shape and order assumptions and a chord test for pointwise order.
* [LevyIntegral](../../lean/LevyIntegral.lean) treats the actual real interval integrals, including the zero-weight case, and proves convergence to the entropy term. [LevyDrift](../../lean/LevyDrift.lean) proves monotonicity of the clipped drift difference and identifies the exact admissible rates in the deterministic tests in `LevyWeights.Mixing.sharp`. See [reproduction instructions](../../lean/README.md).
* The conversion between stochastic order and these tests, the small-time generator argument, the coupling and the extensions in the three companion notes are written proofs. The Lean result concerns the deterministic tests for relation (2).
* From the repository root run `(cd lean && lake env python3 -B check.py LevyDrift)`. Run `python3 -IB verify.py` in this directory. The checker uses rational arithmetic to test 630 transfers at five radii, the sharp-rate identities for the asymmetric example and five hard-cutoff comparisons. Integer fourth-root enclosures check 494 weight vectors at $\alpha=1/2$ and a strict failure of (5) with $K=c=1$ when $(9/16,7/16)$ is averaged. The finite checks illustrate the formulas. The proofs cover all dimensions and parameters.

## Earlier results and limits of the search

[Liu and Mao, Theorems 1–2 and Proposition 1](https://arxiv.org/pdf/2609.25452v2#page=7) give the bounded-variation and symmetric cases and the necessity of the two shape conditions for each order without assuming bounded variation. Their [Proposition 5](https://arxiv.org/pdf/2609.25452v2#page=12) and [Proposition 14](https://arxiv.org/pdf/2609.25452v2#page=39) give the bounded-variation projection test and the spectral comparison for arbitrary directions at stable index below one. [Chen et al., Theorems 4–5](https://arxiv.org/pdf/2505.01739) treat compound Poisson and stable comparisons, including the entropy translation at index one.

The [projection proof](PROJECTIONS.md) details how sufficiency follows from [Criens, Theorem 4.5](https://arxiv.org/pdf/1606.04993#page=15). We use the zero-padding coupling of [Bergenthum and Rüschendorf, Lemma 3.2](https://arxiv.org/pdf/math/0703793#page=17). The emphasis here is on the additional tail balance condition, the sharp all-time entropy rate and the explicit thresholds. No general comparison priority is claimed. The search did not establish the full scope of earlier comparison results of [Samorodnitsky and Taqqu](https://doi.org/10.1214/aop/1176989397) or [Wang](https://doi.org/10.1007/s10114-009-7670-1).
