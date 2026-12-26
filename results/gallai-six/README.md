# The weakened Gallai–Ramsey number of a six-clique

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/SixGallaiSharp.lean) · [Finite checks](verify.py)

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

How many vertices force a six-clique using at most two colours in every colouring of a complete graph with no rainbow triangle? For a palette of $t\ge2$ colours, with unused colours allowed, the answer is

$$
\operatorname{gr}^{2}_{t}(K_6)=
\begin{cases}
5^{t/2}+1 & t\text{ even},\\
2\cdot5^{(t-1)/2}+t-1 & t\text{ odd}.
\end{cases}
$$

For example, the thresholds for three, four and five colours are 12, 26 and 54. The proof gives more information. Restricting monochromatic triangles to a prescribed set of $d$ palette colours leaves the even threshold unchanged. For odd $t$, the threshold becomes $2\cdot5^{(t-1)/2}+\min(d,t-2)+1$.

The restriction makes the induction work. Two blocks cannot have monochromatic triangles of a common colour when each pair of blocks is joined monochromatically. Otherwise the two triangles would give six vertices using at most two colours. This controls the total excess in the five-block case. Component and replacement arguments handle colours that recur inside the blocks.

## Source and prior work

[Aggarwal, Alexander, Bierly and Dawson, p. 2](https://arxiv.org/pdf/2611.40188v1#page=2) give the lower bound and attribute the proposed equality to [Wang and Zhang, Conjecture 1.5](https://doi.org/10.1007/s10255-026-0126-x), *Weakened Gallai–Ramsey Numbers for K6* (2026). The formula and conjecture number were checked through that public citation. The full journal text was inaccessible. Wang and Zhang already prove the three-colour case, and [Jakhar and Moun](https://doi.org/10.1016/j.dam.2025.08.002) give the underlying order-eleven example.

[Li, Broersma and Wang](https://arxiv.org/pdf/2011.01592#page=5) state the Gallai partition theorem and use the inverse threshold notation. Results allowing three colours on six vertices address a different parameter. Searches through 26 December 2026 UTC for the direct and inverse parameters, citing papers, preprints and public proof collections located no earlier general equality. Priority remains provisional.

## Verification

[SixGallai.sharp_upper](../../lean/SixGallaiSharp.lean) proves the induction for any allowed set, conditional on the Gallai partition theorem on induced subgraphs and two [local estimates](../../lean/SixGallaiCut.lean) called `Replacement` and `SideCost`. These encode the required parts of (7) and (8), including the cover conclusion at equality. The development also proves the weighted inequality with its equality case, the exceptional three-colour steps, and the existence of six vertices using at most two colours beyond the bound, under the stated inputs.

The written proof supplies both local estimates, invokes the partition theorem and proves the matching constructions and extremal characterization. The Python checks test the scalar bounds and inspect the constructed colourings through seven colours. No enumeration is required for the theorem.

Run from the repository root with Python 3.10 or later and the [pinned Lean environment](../../lean/README.md).

~~~sh
python3 -IB results/gallai-six/verify.py
(cd lean && lake env python3 -B check.py SixGallaiSharp)
~~~
