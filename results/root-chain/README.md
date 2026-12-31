# A square-root chain with strict inequalities

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorem](../../lean/RootChain.lean)

**✅ Fully Lean verified · Unrefereed · 31 December 2026 UTC**

**All three inequalities are strict for every real $x\ge1$.** Put
$$
\begin{aligned}
L(x)&=\tfrac23\big((x+2)^{3/2}-x^{3/2}-(x+1)^{3/2}+(x-1)^{3/2}\big),\\
U(x)&=\tfrac43\big((x+1)^{3/2}-2x^{3/2}+(x-1)^{3/2}\big).
\end{aligned}
$$
Then
$$
L(x)<1/\sqrt x<U(x)<\sqrt{x+1}-\sqrt{x-1}.
$$

The [algebraic proof](PROOF.md) factors all three gaps. The
[independent integral argument](AVERAGES.md) shows that the four terms
are asymptotic to $1/\sqrt x$ and gives the optimal constant $c$ in
$L(x)\le(1-c/x)/\sqrt x$.

## Source

Christophe Chesneau, *A note on how square root inequalities can be
self-improving and self-expanding*, International Journal of Open Problems
in Computer Science and Mathematics **17** (3), 2024, pp. 19–30.
[Equation (5), p. 25](https://www.ijopcm.org/Vol/2024/2024.3.2.pdf#page=7)
states the conjecture. [Section 4, p. 28](https://www.ijopcm.org/Vol/2024/2024.3.2.pdf#page=10)
asks for an analytic proof. Proposition 3.2 compares $L$ with $U$.
The paper illustrates the intermediate comparisons graphically.
We found no earlier complete proof of the chain.

## Verification

[RootChain.chain](../../lean/RootChain.lean) proves the strict form of
the entire conjecture, with the exponents written as real powers. Its
two algebraic components are [the lower estimate](../../lean/RootLower.lean)
and [both upper estimates](../../lean/RootUpper.lean). From `lean` run
`lake env python3 check.py RootChain`. The integral argument,
asymptotics and optimal correction are written results.

Run `python3 -IB verify.py` here for [independent sample checks](verify.py).
The script encloses each square root between consecutive multiples of
$10^{-220}$ using integer arithmetic, including at $x=1$ and for inputs
as large as $10^{50}$. The proof uses no sampling.
