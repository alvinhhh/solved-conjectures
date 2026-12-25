# Coherent systems and the support of their signatures

[Catalogue](../../README.md) · [Written proof](PROOF.md) · [Finite checks](verify.py) · [Counting in Lean](../../lean/SignatureCounts.lean) · [Score in Lean](../../lean/SignatureScore.lean)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Both conjectures on [page 170 of Amini-Seresht, Khaledi and Kochar](https://web.pdx.edu/~kochar/Papers/d_papers/2020/JAP%202020.pdf#page=15) fail. Three six-component systems suffice. The examples leave the conditional conclusions of Theorem 2.1 intact.

The Lean files prove the three six-component counterexamples using the finite signature formula. They enumerate the 64 Boolean states without duplication and check monotonicity and relevance coordinate by coordinate. After k component failures, each surviving set represents k! (6−k)! permutations. Successive differences in surviving counts yield signature masses out of 720. The first two tests cross multiply only at positive denominators. The last test differentiates the six-term signature polynomial and rules out every positive interval starting at zero on which the required score is nonincreasing.

The standard passage from independent identically distributed continuous lifetimes to equiprobable failure rankings, the full family for all larger sizes and the stochastic comparisons are in the written proof. The [independent finite check](verify.py) uses only Python 3.10 or later. From the repository root run `python3 -IB results/system-signatures/verify.py` with assertions enabled and `(cd lean && lake env python3 -B check.py SignatureScore)`.

The [original article](https://doi.org/10.1017/jpr.2019.89) already lists smaller examples as well as a failure for a different support. Earlier work on system distortions includes [Navarro et al.](https://doi.org/10.1002/asmb.1917). No claim of historical priority is made.
