# Suzuki’s complex induction problem

**✅ Fully Lean verified · Counterexample · Unrefereed · 26 December 2026 UTC**

[Tomoharu Suzuki, Remarks 1.7–1.8](https://arxiv.org/pdf/2611.28196v3#page=5) asks if statement (H) holds for complex matrices. The answer is **no** for every $d>1$. In dimension three take
$$
D=\operatorname{diag}(d,1,1),\qquad X=E_{23},\qquad Y=E_{31}+E_{12}.
$$

The ranges of $X$ and $Y$ span the space, and the quotient is stationary under arbitrary complex perturbations. Along every permitted line the gap between denominator and numerator is a nonnegative multiple of the fourth power of the parameter. The second derivative at zero always vanishes.

The [proof](PROOF.md) also classifies a block family and compares the real case. Suzuki reports a real obstruction in dimension four and mentions work in preparation. This example addresses the complex induction step only. The weighted Böttcher–Wenzel inequality stands, and Conjecture 5.1 is separate.

## Verification

[SuzukiMatrix.counterexample](../../lean/SuzukiMatrix.lean) proves the counterexample for arbitrary real $d>1$, including the support, positive denominator, unrestricted criticality and failure of the proposed second-order increase. The block classification and additional examples are written arguments.

Follow the [Lean setup](../../lean/README.md). From the repository root, run

~~~sh
(cd lean && lake env python3 -B check.py SuzukiMatrix)
python3 -IBO results/suzuki-induction/verify.py
~~~

The [symbolic check](verify.py) uses polynomials over the Gaussian integers. It tests unrestricted first variations and the quartic identity for all five real parameters of an admissible generator.
