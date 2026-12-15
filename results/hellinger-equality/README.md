# When does a binary channel attain the Hellinger bound?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/AffinityAnswer.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

[Vu Khac Ky, *The Hellinger Conjecture for Antipodal Boolean Functions*, §6.2, p. 12](https://arxiv.org/pdf/2610.10618#page=12) discusses equality and stability for the Hellinger inequality. Under independent uniform inputs, flipping a fixed nonempty set $S$ reverses the Boolean sign, or the conditional mean of a randomized sign. [Theorem 4.1 and Proposition 4.2](https://arxiv.org/pdf/2610.10618#page=8) bound the induced affinity below by the least coordinate affinity on $S$.

For arbitrary independent binary-input channels with all coordinate affinities strictly between zero and one, **only signed coordinates of least affinity in $S$ attain the bound**. This includes unequal channels and channels with partially revealing outcomes. When some coordinates are perfectly revealed, the extremizer may choose a different minimizing coordinate and sign on each revealed slice. The proof treats both endpoint values of the minimum explicitly.

The underlying theorem for balanced signs is stronger at the first step. Equality in the nuclear-norm comparison of [Ky, Proposition 2.1](https://arxiv.org/pdf/2610.10618#page=4) alone forces a signed coordinate for interior affinities, with no sign-reversal assumption. One polar isometry must agree at every posterior in the support. On a product grid this makes the posterior odds multiplicatively separable. An identity inside each coordinate then forbids variation in two directions. A separate quantitative bound for unequal binary symmetric noise controls the mismatch probability by the affinity deficit. Its constants depend on the dimension and correlations.

The lower inequality belongs to Ky in the sign-reversing setting. For equal binary symmetric noise the [September 2026 preprint on Hellinger contraction with arbitrary Boolean output bias](https://doi.org/10.83295/6ymg-f42p) proves an inequality for general Boolean functions. Its proof also yields balanced uniqueness under equal interior noise, as detailed [in the note on prior work](PROOF.md#relation-to-the-equal-noise-proof). Comparison of channels then covers unequal binary symmetric noise with sign reversal. We make no priority claim for those special cases. The arguments here concern rigidity in the Gram bound for all balanced signs, arbitrary independent channels in the reversal problem and a quantitative estimate without a claim of optimal constants.

Run `python3 -IB verify.py`. The exact controls check all balanced signs through four input bits with six channel grids, including erasures and asymmetric cases. The 77,688 tests give 120 equalities, all signed coordinates. There are 193,560 Fourier rounding checks and 412,706 edge identities. A parity case verifies that checking only edges can miss a failing diagonal. These finite tests supplement the analytic proof.

## Formal scope

The Lean proof starts with a two-point parameter grid for each bit. [AffinityTensor](../../lean/AffinityTensor.lean) proves an explicit inverse for the tensor of the observation matrices and shows that dependence on a single grid coordinate pulls back to that same input coordinate. [AffinityEdge](../../lean/AffinityEdge.lean) takes the common odds ratios and interpolation equations of §1 as hypotheses. It proves (3) and that each varying direction forces constant odds on its two faces. [AffinityAnswer](../../lean/AffinityAnswer.lean) combines these facts. For every nonconstant Boolean indicator with the given grid probabilities, `ChannelGrid.coordinate` identifies its true set as one coordinate half-cube.

The reduction from equality in the integral Gram bound to positive grid odds and these edge hypotheses is written. The extension to randomized outputs and boundary channels, and the stability estimate, are also written. The finite checks do not enter these arguments.

Searches through 15 December 2026 covered the source, extremizers, noisy Boolean functions, contraction, the Gram argument and heterogeneous channels in papers, public solution collections and preprint records. They found no earlier classification in this scope. Coverage is incomplete.

From the repository root with the [pinned setup](../../lean/README.md), run

```sh
python3 -IB results/hellinger-equality/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py AffinityAnswer
```
