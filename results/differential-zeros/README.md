# Sharp zero counts for Laguerre and Hermite differential orthogonality

**🟡 Partial Lean · Unrefereed · 27 December 2026 UTC**

Both branches of the conjecture following Proposition 4 in [Borrego-Morell and Pijeira-Cabrera, *Journal of Approximation Theory* 196 (2015), 111–130](https://doi.org/10.1016/j.jat.2015.03.005) are false. See [arXiv:1504.03297v1, p. 6](https://arxiv.org/pdf/1504.03297v1#page=6) and [sources](references.md).

The [explicit counterexamples](certificates.md) are a Laguerre cubic ($m=2$) and a Hermite quintic ($m=4$), where $m$ is the denominator degree. Each distinguished polynomial has one real zero and no real critical point, so interlacing with the zeros of $P_n$ fails.

For each fixed $n>m$, the [proof](PROOF.md) gives simultaneous sharp minima of $n-2\lfloor m/2\rfloor$ and $n-1-2\lfloor m/2\rfloor$ distinct real zeros on the whole line for $\widehat Q_n$ and its derivative, respectively. The measure may vary with $n$. The proof makes no claim about eventual failure for a single fixed measure.

Separately, [the centered Hermite case](centered.md) of Proposition 4 itself fails at $m=2$ for $x_1=1/4$ in degrees three and five. These examples do not challenge its Laguerre assertion at $m=1$.

## Verification

For the Laguerre cubic and Hermite quintic, [SharpZeros.lean](../../lean/SharpZeros.lean) proves the differential identities. Given moment bounds and orthogonality equations, it proves that each derivative exceeds one everywhere and each polynomial has exactly one real zero for every real additive constant. The [formal scope](FORMAL.md) identifies the assumptions. The measure estimates, normalization, general construction and centered Hermite analysis are proved on paper. The [Python checks](certificates.md#reproduction) repeat exact arithmetic from the written proofs.
