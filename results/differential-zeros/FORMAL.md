# Formal scope of the two low-degree obstructions

The entry point in [SharpZeros.lean](../../lean/SharpZeros.lean) is `SharpZeros.sharp_examples`. It uses Lean and mathlib 4.35.0.

The two hypotheses spell out the moment bounds and the linear orthogonality equations used in the explicit examples. In `LaguerreData` take \(t=1/4096\), \(y=x-1\), and integrate \(1,y,y^2\) against \(e^{-x}/(y^2+t^2)\,dx\) on the positive half-line to obtain \(I,J,h\). In `HermiteData` take \(t=1/256\) and use \(M_j\) from the quintic example. The elementary estimates give \(M_2>256/12>21\) and \(M_6\ge(1-t^2)/2>49/100\). The quintic's linear coefficient in \(P_5\) is called `E` in the combined statement.

From these hypotheses Lean proves the Laguerre and Hermite differential identities for the indicated polynomials, with `deriv` for the actual real derivative. For every choice of additive constant the derivative is greater than one on the entire line, and each polynomial has exactly one real zero. Thus no real critical point is possible. The lower bounds follow by eliminating the linear moment systems, without assuming the signs of the Hermite coefficients.

The definitions of the measures, the integral estimates verifying the hypotheses, and the identification of the normalized orthogonal polynomials are in the written proof. The sharp all-degree constructions and the separate centered-Hermite transition are also written results.
