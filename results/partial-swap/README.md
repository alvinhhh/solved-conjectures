# Partial swaps of two qutrits

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/SwapSign.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

[Zhang, Wang and Chen](https://arxiv.org/pdf/1708.02487v2#page=8) ask whether the output mutual information of a partial swap of two fixed input states is always largest at half mixing. Their Proposition 3.5 treats qubits. The question for general dimension also appears [on page 19](https://arxiv.org/pdf/1708.02487v2#page=19).

**No.** For two explicit positive definite states of dimension three the entropy sum has strictly positive derivative at the midpoint. The calculation uses two real resolvents. Their determinants differ by a positive constant and their relevant cofactors coincide, giving a derivative of definite sign. The proof also shows that the midpoint fails for almost every pair of positive definite inputs in each dimension at least three. The input states are held fixed throughout the optimization. No historical priority is claimed.

## Verification

The [Lean proof](../../lean/SwapSign.lean) verifies the two real determinants, diagonal cofactor calculation and strict resolvent sign for every nonnegative shift. Given integrability of the kernel and the stated derivative formula, it deduces failure of local maximality in `SwapSign.no_midpoint_max`.

The state and channel calculations, entropy derivative and matrix logarithm argument, integrability and higher-dimensional claims are proved in writing. A separate standard-library Python checker uses rational arithmetic and a series tail bound to certify a strict gain at one specified mixing parameter. The sign proof works without that computation.


From the repository root run `python3 -IB results/partial-swap/verify.py` with assertions enabled and `(cd lean && lake env python3 -B check.py SwapSign)` for the formal part.
