# How much longer does it take to collect points by drawing lines?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean theorems](../../lean/PlaneTime.lean) · [Example checker](verify.py)

**✅ Fully Lean verified · Unrefereed · 12 December 2026 UTC**

**Answer.** In every sufficiently large finite projective or affine plane, drawing random lines takes longer on average to cover the points than drawing uniformly from all subsets of the same size. For a plane of order $q$ with $n$ points, the excess in the expected number of draws is asymptotic to

$$
\frac{(\log n)^2}{6q^2}.
$$

The excess tends to zero. Each draw is independent, with replacement, and the count includes the draw that completes coverage.

The same comparison holds uniformly for all sufficiently large Steiner 2-designs. Let $\mathcal D$ be a family of $s$-element blocks on $n$ points, where $3\le s<n$ and each pair lies in exactly one block. Write $T_{\mathcal D}$ for the time to cover the points by uniform draws from $\mathcal D$ and $T_0$ for the corresponding time with all $s$-sets available. With $p=s/n$, $r=(n-1)/(s-1)$ and $\tau=(s-2)/(n-2)$, we obtain

$$
\mathbb E T_{\mathcal D}-\mathbb E T_0
\sim\frac{\tau(\log n)^2}{6pr^2}.
$$

The [proof](PROOF.md) gives the full harmonic main term and a uniform error bound. Both drawing rules give every point and every pair the same chance of appearing in one draw. Collinear triples account for the first surviving term in the mean difference. Controlling the cancellation in the coverage formula determines its sign and the factor $1/6$.

## Question and prior work

[Barak-Pelleg and Berend, *Fano Geometry and Slow Coupon Collecting*, §5, p. 12](https://arxiv.org/pdf/2606.28216v1#page=12) ask how far the observed slowness of projective planes extends and which structural features account for it. The result gives an asymptotic answer to that research question. Their [§2.1](https://arxiv.org/html/2606.28216v1#S2.SS1) and [data](https://github.com/berend256/slow-fair-CCP) already include the small examples. For the affine plane of order three the difference is **negative**, exactly $-1239/675620$ draws. At order two the affine family consists of all pairs and lies outside $s\ge3$.

The [all-orders projective comparison, Conjecture 5.1](https://github.com/paulklemstine/Lean/blob/97c0b27619bf5070a44d5eda332784c5f979af6a/Papers/research_projective_plane_coupon_collection_slowness.md#L165-L169), remains open here. We give no explicit threshold, stochastic dominance or characterization of the slowest fair families.

[Falgas-Ravry, Larsson and Markström, Theorem 3.3](https://arxiv.org/pdf/1601.04455) give concentration results at the much larger common scale of collection times. [*Extremal laws for coupon collection with group drawings*, §3](https://www.evidencepress.org/releases/coupon-collection-extremal-laws/) treats Steiner blocks as the sets **omitted** by a draw. Here a draw reveals the block itself. [Long, Theorems 5.1, 7.3–7.4 and §8](https://hexagonmath.org/pdf/2611.00814v2) studies particular perturbations and local curvature near uniform sampling, including a positive third-order component. Uniform sampling of plane lines can be far from the uniform law on all subsets of that size.

Searches through December 12, 2026 UTC covered source revisions, citation indexes, preprints, public repositories and mathematical forums. We found no earlier uniform signed estimate for these revealed blocks. Some citation records were inaccessible, and priority remains unconfirmed.

## Verification

[PlaneBase](../../lean/PlaneBase.lean) defines the mean by summing tail probabilities. At time $m$ the tail is the fraction of all ordered words of $m$ blocks that leave at least one point uncovered. This counts independent uniform samples with replacement. [PlaneWords](../../lean/PlaneWords.lean) proves the exact inclusion-exclusion identity. [PlaneTime](../../lean/PlaneTime.lean) proves the uniform harmonic estimate, its asymptotic equivalent, eventual strict inequality and the specialization to both sets of plane parameters. The hypotheses are the block sizes, point count and unique pair coverage. Construction of the planes over finite fields is external to the Lean proof.

All 26 modules passed a clean Lean 4.35.0 rebuild and kernel replay. The 123 audited declarations use only propositional extensionality, classical choice and quotient soundness. With [pinned dependencies](../../lean/README.md) installed, run from the repository root

    (cd lean && lake env python3 -B check.py PlaneTime)
    python3 -B results/steiner-collection/verify.py

The optional Python checker constructs both planes for each order $2,3,4$ and a cyclic Steiner triple system on 13 points. It verifies pair coverage and computes each comparison exactly by inclusion-exclusion and by a separate recurrence on the points already collected for the design, and a recurrence on the number collected for the full family. These finite examples are independent of the asymptotic proof.

AI systems derived the asymptotic estimate, formalized the proof and independently checked the calculations.
