# Exactly two modes in Simon's exceptional region

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Stationary points](STATIONARY.md) · [Threshold estimates](THRESHOLD.md) · [Earlier work and the log-slope question](PRIOR.md) · [Lean theorem](../../lean/StableLaw.lean) · [Exact tests](verify.py)

**🟡 Partial Lean · Unrefereed**

Let $0<a<1$ and $\mathbb E\exp(-tZ_a)=\exp(-t^a)$. [Simon, Theorem (b)–(c) and p. 3](https://arxiv.org/pdf/1002.3813v3#page=3) determines the failure of unimodality for $Z_a^r$ and asks whether the exceptional powers are bimodal. The answer is **yes**. For $a>1/2$ and $a<-r<R(a)$ the density decreases from infinity at zero to one valley, increases to one interior peak, then decreases to zero. These are the only turns. Zero is a boundary mode.

The [main proof](PROOF.md) also classifies powers of ratios of two independent positive stable variables. By [Simon's positive-branch factorization, (7.1)](https://arxiv.org/pdf/1310.1888v2#page=24), this addresses the adjacent question for the strictly stable family conditioned to be positive. The result uses an exact score threshold, given by a one-dimensional supremum. The boundary cases are included. The classification covers the strictly stable family in that factorization. Arbitrary location shifts and the extra logarithmic skew term for index one are outside its scope.

The [stationary point argument](STATIONARY.md) rules out additional horizontal shoulders in the exceptional region and determines the double zero at the transition. The [threshold estimates](THRESHOLD.md) include the first correction $R(a)=a+\pi(a-1/2)^2+o((a-1/2)^2)$ as $a\downarrow1/2$ and an asymptotic equivalent as $a\uparrow1$.

## Scope of verification

* [StableSeed](../../lean/StableSeed.lean) proves a finite exponential mixture inequality and the sign restriction for the starting profile. [StableIntegral](../../lean/StableIntegral.lean) and [StableConvolution](../../lean/StableConvolution.lean) prove preservation under convolution with exponentials on either side.
* [StableLimit](../../lean/StableLimit.lean) passes the sign restriction to pointwise limits and derivatives of exponential tilts. [StableShape](../../lean/StableShape.lean) and [StableScore](../../lean/StableScore.lean) turn it into strict monotonicity results and an interval property for the score.
* [StableAnswer](../../lean/StableAnswer.lean) and [StableLaw](../../lean/StableLaw.lean) give the bimodal density and its interval masses. The theorem `StableModes.exceptional_power` assumes a positive analytic density approximable pointwise by the indicated finite constructions, a tilt below the score supremum and the two tilted endpoint limits. The conclusion includes the infinite boundary limit, both strict turns and decay at infinity.
* The Mellin representation, Euler approximants, identification of their limit as the stable log-density, contour shifts and resulting verification of the hypotheses for stable laws are written arguments. The stationary point, threshold and log-slope arguments are written proofs.
* From the repository root run `(cd lean && lake env python3 -B check.py StableLaw)` for the formal statements.
* Run `python3 -IB verify.py` in this directory. It checks pole interlacing, partial fractions by exact polynomial interpolation, total mass, cancellations and 1,908 finite sign sequences. The finite tests do not establish the limiting theorem.

## Relation to earlier work

The structure behind the proof is classical. See the exponential factorization in [Simon, *Positive stable densities and the bell-shape*](https://arxiv.org/pdf/1302.0956#page=3), variation diminution in [Kwaśnicki, §4](https://arxiv.org/pdf/1710.11023#page=10), and the decomposition into a Pólya frequency factor and a function absolutely monotone on the left and completely monotone on the right in [Kwaśnicki and Simon, Propositions 1.7–1.8 and Corollary 1.9](https://arxiv.org/pdf/1910.07752#page=4). In the exceptional region the exponential tilt grows without bound on the right. The argument here takes **tilted differences** of the original density before passing to the derivative. It does not require the tilted profile to be an integrable bell-shaped density.

The [comparison with Fourati](PRIOR.md) explains why the monotonicity stated in her Theorem 5.1(1) would already give a short route to the single-variable conclusion. We give an independent proof because a supporting lemma appears to fail as printed. We make no priority claim. The comparison also proves the decrease followed by increase conjectured for the [logarithmic slope after (12)](https://arxiv.org/pdf/1412.0132#page=14).
