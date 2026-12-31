# Formal scope

The Lean input is the real sequence of elementary coefficients in [the coefficient formula](PROOF.md). [The deletion recurrence](RECURRENCE.md) identifies it with the integer forest counts in the written proof. The Lean statements start at the coefficient formula and do not formalize this identification or define labeled forests.

## Which sequence is checked?

[RecordExtraction](../../lean/RecordExtraction.lean) defines `forestRow n k` for $1\le k\le n$. Its first factor is
$$
 \frac{n^n}{n^2}\prod_{i=0}^{k-1}(1-i/n).
$$
Its second factor, `extracted n k`, is $k^2$ at $k=n$, where the apparent negative power cancels. For $k<n$, start with the constant sequence of ones and apply $B\mapsto B-DB/n$ exactly $n-k-1$ times, where $B$ is the series of $b$ and $D=x/2+x^2/3+\cdots$. Take the coefficient of degree $k-1$ in $(k-D)B/(1-x)$. This gives exactly the reduced factor $P_k$ of the [strict log-concavity proof](CONCAVITY.md). The operation `conv f g` includes a factor of $x$ in front of the product, so `conv d b` represents $DB$ for `d i` equal to $1/(i+2)$.

[RecordSystem](../../lean/RecordSystem.lean) constructs triangular solutions of the auxiliary coefficient relations and proves the shift of the exponent. [RecordDiagonal](../../lean/RecordDiagonal.lean) relates three neighbors to one solution. The theorem `norm_extracted` identifies this auxiliary construction with the elementary one, including the boundary. Thus the statements about `forestRow` require no assumptions on auxiliary sequences.

## All interior indices

[RecordModes](../../lean/RecordModes.lean) proves `strict_log_concavity` for $2\le k<n$. It also defines `IsMode` by a weak comparison against **every** entry from $1$ through $n$, proves existence for $n\ge1$, and proves `mode_span` for any two modes. The latter permits a tied pair.

The argument up to (6) of the [written proof](CONCAVITY.md) is followed by a different scalar estimate. Write $p=1/n$, $h=H_{k+1}-1$ and
$$
 C=h/k^2+p(2+2/k+4h+(k+1)ph^2).
$$
For $k\ge9$ the induction in [RecordScalar](../../lean/RecordScalar.lean) gives
$5h\le k+1$ and $400h^2\le169k$. Both hold at nine, and the increment of $h^2$ is $(2h+1/(k+2))/(k+2)\le 2/5+1/100$. Thus $60h\le13k$ and $8(k-1)h\le k(k+5)$. For the second bound square both sides and use
$$
 25 k(k+5)^2-676(k-1)^2=25(k-9)^3+249(k-9)^2+384(k-9)+836>0.
$$
Consequently
$$
 \begin{aligned}
 (k-1)C-1
 &\le -3/4+p(2k+4(k-1)h)+p^2k^2h^2\\
 &\le pk^2(1/2+6kp/5).
 \end{aligned}
$$
The last inequality uses $-3/4+9kp/2\le27(kp)^2/4$ and $h^2+27/4\le6k/5$.
Since $(1-y)(1/2+6y/5)\le289/480<(47/60)^2$, we get
$$
 (1-kp)(k-1)C<1-kp+p(k-h)^2.
$$
[RecordPeak](../../lean/RecordPeak.lean) uses this upper bound and the first and second differences to conclude the strict product inequality.

For $2\le k\le8$, [RecordSmall](../../lean/RecordSmall.lean) verifies that
$$
 (1-(k-1)p)P_k^2-(1-kp)P_{k-1}P_{k+1}
$$
is a polynomial in $p$ with strictly positive coefficients. The inputs with indices through nine are expanded by the coefficient recursions in the five `RecordIndex` files. For example at $k=2$ the polynomial is $(47+137p+234p^2+144p^3)/24$. This route verifies all orders symbolically. The Python cubic test belongs to the other proof.

## Every maximizing index

[RecordMoment](../../lean/RecordMoment.lean), [RecordError](../../lean/RecordError.lean), and [RecordDifferences](../../lean/RecordDifferences.lean) bound the three errors in the [finite estimate](FINITE.md). In `q_sharp` the inequality $i/(i+1)\le k/(k+1)$ for $i\le k$ supplies the factor $kp$ in (3). [RecordLocation](../../lean/RecordLocation.lean) proves `mode_interval` including both endpoints.

[RecordRounding](../../lean/RecordRounding.lean) proves the [explicit window](ROUNDING.md) and [RecordLimit](../../lean/RecordLimit.lean) proves that its radius tends to zero. [RecordPeaks](../../lean/RecordPeaks.lean) proves `mode_rounding`, `eventual_rounding`, `away_floor` and `unique_away`. The perturbation can depend on the maximizing index. The uniqueness conclusion needs distance at least the stated radius from every integer. The formal proof uses the finite route. The separate analytic estimates in §§2–5 of [the location proof](PROOF.md) are independent written arguments.

## Scope of the written arguments

The proofs of [motion across orders](CROSSING.md), [the next asymptotic term](REFINEMENT.md) and [the counts of exceptions](EXCEPTIONS.md) are written arguments. The explicit formal rounding window uses $U$, with no $\zeta(2)$ correction.
