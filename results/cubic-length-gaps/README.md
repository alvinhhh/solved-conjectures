# A continuum of accumulation points for cubic factorization lengths

[Proof](PROOF.md) · [Lean conclusion](../../lean/CubicGapAnswer.lean) · [Exact checks](verify.py)

**✅ Fully Lean verified** for the interval and all three counterexamples. Unrefereed.

## Question and answer

Sogol Cyrusian, Alex Domat, Eric Ren and Mayla Ward, [*t-Delta Sets of Numeric Semigroups*](https://vadim.sdsu.edu/reu/2023-3.pdf#page=64), SDSU REU report, 4 August 2023, §4.2, list 1–3 on page 64. The [definitions on page 5](https://vadim.sdsu.edu/reu/2023-3.pdf#page=5) use the ordinary $\ell_t$ norm for $1<t<\infty$. For each element, sort the distinct lengths of its factorizations and take gaps between consecutive lengths. Write $\Delta_t(S)$ for the union of these gaps over all elements of the numerical semigroup $S$.

**All three claims fail for $S=\langle 2,41\rangle$ and $t=3$.** The accumulation points of $\Delta_3(S)$ include the whole interval $(38,41)$.

| Claim about the accumulation points | Counterexample |
| --- | --- |
| Each is integral. | $79/2$ is an accumulation point. |
| Each lies outside $\Delta_t(S)$. | The accumulation point $39$ is the gap at $82$. |
| They are exactly the elements of $\Delta_\infty(S)$. | $79/2$ cannot be a difference of integer maxima. |

The last example refutes the forward inclusion. The reverse inclusion remains a separate issue. The witnesses use two generators and an integer exponent greater than two, as in [§4.1](https://vadim.sdsu.edu/reu/2023-3.pdf#page=61). Counting repeated lengths under [Remark 12](https://vadim.sdsu.edu/reu/2023-3.pdf#page=65) can add a zero gap and leaves the positive witnesses unchanged.

## Relation to earlier work

[Proposition 4](https://vadim.sdsu.edu/reu/2023-3.pdf#page=63) gives the larger generator as a limit by keeping one coordinate small. [Theorem 4.2.2](https://vadim.sdsu.edu/reu/2023-3.pdf#page=65) treats certain gaps near the largest maximum lengths. [Theorem 4.2.4](https://vadim.sdsu.edu/reu/2023-3.pdf#page=67) concerns zero. Here both coordinates may grow proportionally. The crucial step is proving adjacency against every factorization in the fiber throughout a range of ratios. Varying the ratio then yields an interval by continuity.

[The subsequent paper on different length functions](https://arxiv.org/abs/2503.12241) studies support size and maximum multiplicity. The present example concerns a finite positive exponent. Targeted literature and repository searches through 15 December 2026 UTC found no earlier matching interval or resolution. Coverage was incomplete, including rate-limited searches.

## Verification

[`CubicGaps.presentation`](../../lean/GapCubes.lean) checks cofiniteness, closure, zero and the two atoms. The same module defines the gaps by a common fiber and absence of an intermediate length. [`CubicGaps.gap_limit`](../../lean/GapLimit.lean) proves the real limit. [`CubicGaps.interval_accumulation` and `CubicGaps.answers`](../../lean/CubicGapAnswer.lean) use the punctured-neighborhood definition of an accumulation point.

The pinned Lean 4.35.0 replay audits 19 named declarations in three modules. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. From the repository root run

```sh
python3 -B results/cubic-length-gaps/verify.py
cd lean
lake exe cache get
lake env python3 -B check.py CubicGapAnswer
```

The checker uses integer cubes to sort complete fibers for $8\le k\le512$ and $0\le2l\le k$. It checks both rational inequalities at the endpoint and encloses explicit gaps strictly above each witness with widths down to $10^{-12}$. These large examples use the proved adjacency criterion. The universal statement follows from the proof.
