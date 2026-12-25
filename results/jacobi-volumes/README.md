# Jacobi polynomials as volumes in the original dimension

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Convex model and recurrence](COMPANIONS.md) · [Lean theorem](../../lean/JacobiVolume.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified · Jacobi volume formula · Unrefereed · 25 December 2026 UTC**

[M. Nevskii, §4 after (4.8)](https://arxiv.org/pdf/2405.01254#page=13) asks whether his volume formula for Legendre polynomials extends to Chebyshev and Jacobi polynomials. **Yes. The original set itself occurs at the Legendre parameters.** A second construction gives convex polytopes for the entire Jacobi range.

For $t\ge1$ put $u=(t+1)/2$ and $v=(t-1)/2$. Write $x_i^\pm=\max(\pm x_i,0)$ and $h_c(y)=\sum_i y_i+c\max_i y_i$ for $y\ge0$. In dimension zero set $h_c=0$. For any $a,b>-1$ set

$$
K_{n,t}^{a,b}=\{x\in\mathbb R^n:h_b(x^+)\le u,\ h_a(x^-)\le v\}.
$$

With $(z)_m=z(z+1)\cdots(z+m-1)$, the result is

$$
\boxed{\displaystyle P_n^{(a,b)}(t)=
 \frac{(1+a)_n(1+b)_n}{n!}\operatorname{vol}_n K_{n,t}^{a,b}.}
$$

When $a=b=0$, this becomes $n!$ times the volume of $\{x:\sum_i |x_i|+|1-\sum_i x_i|\le t\}$. For the two Chebyshev families the factors multiplying volume are $(1/2)_n$ at $a=b=-1/2$ for $T_n$, and $(n+1)(3/2)_n$ at $a=b=1/2$ for $U_n$. The first of these regions is nonconvex for $n\ge2$.

## Sources and scope

- The question also appears in [§5 after (5.6)](https://arxiv.org/pdf/2402.11611#page=26) and in the [journal article, p. 328, after (27)](https://www.mathnet.ru/php/getFT.phtml?jrnid=mais&option_lang=rus&paperid=830&what=fullt#page=13). These are versions of one question. The problem asks for a general pattern and leaves the choice of sets open.
- The proof combines classical binomial coefficients, the sorted-coordinate volume calculation and a decomposition by signs. The [proof](PROOF.md) credits the earlier geometric results. The searches for a previous application to this question were limited. No claim of historical priority is made.
- Lean proves the displayed identity for every $n\ge0$, including $t=1$, and the equality of the Legendre regions and volumes. It uses the classical binomial definition of the Jacobi polynomial. The shape statements, Chebyshev normalizations, convex alternative, integral on the original region and direct volume recurrence are written results.

Run `(cd lean && lake env python3 -B check.py JacobiVolume)` from the repository root for the formal proof. Run `python3 -IB verify.py` from this directory for rational checks of both volume formulas against a three-term recurrence. The checker also computes the two planar areas from polygon vertices and tests the Legendre recurrence and Chebyshev normalizations.
