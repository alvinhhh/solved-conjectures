# What the Lean theorems cover

The [registry](../../lean/proofs.json) lists four modules. Their conclusions are implications with named algebraic or coefficient hypotheses. The accompanying articles supply the input identities, product expansions, and finite comparisons.

## First and second displays

[DissectionSections](../../lean/DissectionSections.lean) works in rings of formal power series. For a series $G=\sum g_i q^i$ write $S_{d,r}G=\sum g_{dn+r}q^n$ and $V_dG=G(q^d)$. The lemma `take_mul` proves
$$
S_{d,r}((V_d F) G)=F S_{d,r}G\qquad(0\le r<d)
$$
by matching terms in the convolution. The lemma `recover` removes a dilation and a power of $q$ from both sides of a section identity. The Frobenius step `prime_expand` uses finite prime fields.

In the notation of the [modular proof](PREDICTIONS.md), the inputs `hp` below are the authors' (1.1) and (1.2) with denominators cleared. All Euler products have constant term one, supplying the nonvanishing hypotheses.

* `DissectionSeries.first_display` takes $(a,b,c,d)=(f_1,f_2,f_4,f_8)$, $G=G_P$, and $bK=a^4c^3$ over $\mathbb F_5$. Its input `hu` is (2) with $E_4$ reduced to one, the shift $23$ on the left, and $7$ on the right. It proves $b^2 S_{5,1}G=2a^4 c^2$.
* `DissectionSeries.second_display` takes $(a,b,c,d)=(f_1,f_2,f_{11},f_{22})$ and $G=G_B$ over $\mathbb F_3$. Its `hu` is (3) with $E_4^2$ reduced to one, using shifts $89$ and $33$. It proves $cd S_{9,8}G=2q^2 V_3(cd)$. In particular the power $q^2$ is derived in the proof.

The modularity and Sturm arguments, including the verification of both `hu` hypotheses, are outside Lean. The elementary [five-dissection](ROGERS.md) and [nine-dissection](ELEVEN.md) give independent routes to the same conclusions.

## Third display and its companion

Equation numbers in this section refer to the [modulo-three proof](PROOF.md). The following results use namespace `PsiTower`.

* [PsiAlgebra](../../lean/PsiAlgebra.lean) works over a field of characteristic three. From (1) it constructs the root $U=E^4+X^4$. The lemma `tower_step` proves (4) for arbitrary roots, and `tower` specializes it to $U$. They use nonzero $E$ inputs and two outer-factor exclusions. The lemma `denominator_target` proves the implication from (5) under the stated normalization, nonzero factors and fourth-root branch condition.
* [PsiMonomial](../../lean/PsiMonomial.lean) proves (3) for signed exponents on indices 0 through $n$. The lemma `monomial_cube` constructs the root and `monomial_root` proves uniqueness. Inputs are nonvanishing $E$ values, (1) at each edge, and divisibility of the total weight by three.
* [PsiCertificates](../../lean/PsiCertificates.lean) supplies `zero_test`, `direct_test` and `denominator_test`, which take the exact polynomial comparisons as hypotheses. The lemmas `outer_factors` and `leading_factors` reduce the branch conditions to leading terms using an injective ring map and a residue map. The theorems `progression16`, `progression32` and `progression81` give the coefficient implications of (2) with the indicated input coefficients and, for the last implication, the target support condition.

The series specialization, actual leading terms and support, and verification of the finite polynomial certificates are in the written proof and programs. The [arithmetic corollary](ARITHMETIC.md) is a written proof.
