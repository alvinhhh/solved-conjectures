# Equality in the projective 600-cell energy bound

**🟡 Partial Lean · Unrefereed · 26 December 2026 UTC**

For each $8<p<10$, the uniform measure on the 60 lines through opposite vertices of the regular 600-cell is the **unique minimizer up to orthogonal transformations** of

$$
\iint |\langle x,y\rangle|^p\,d\mu(x)\,d\mu(y)
$$

over Borel probability measures on $\mathbb{RP}^3$, using unit representatives. On the sphere, one may split the mass of each line arbitrarily between its two representatives.

[Bilyk, Glazyrin, Matzke, Park and Vlasiuk, Theorem 4.2](https://arxiv.org/pdf/1908.00885v3#page=24) prove optimality and ask about [uniqueness in §9](https://arxiv.org/pdf/1908.00885v3#page=33). The [proof](PROOF.md) uses their interpolation bound to restrict all pairs of support points to five possible squared inner products. A second interpolation forces exactly 60 atoms of mass $1/60$. Lifting both representatives of every line gives a spherical 11-design, to which the [Boyvalenkov–Danev classification](https://doi.org/10.1007/PL00000504) applies. The argument treats the open interval only.

## Verification

[PFrame.lean](../../lean/PFrame.lean) proves the measure and moment arguments on an abstract space of lines, including the second interpolation. [PFrameHermite.lean](../../lean/PFrameHermite.lean) proves strict contact from signed Hermite interpolation data. Under the stated inputs, `PFrame.hermite_equality` recovers the support, weights and design equations for any competing probability of energy at most the reference energy. With a finite design classification, `PFrame.hermite_minimizers` characterizes all minimizers as images of the reference measure under the supplied family of injective maps with measurable forward maps preserving the kernel coordinate.

The concrete projective space, 600-cell counts, addition formula, existence and signs of the first interpolant, harmonic interpretation, design classification and identification of the symmetry group are external inputs. The alternative geometric and rational-kernel proofs and the sphere statement are written arguments.

Follow the [Lean instructions](../../lean/README.md) for both modules. The [exact checker](verify.py) verifies the polynomial identities, all 120 vertex profiles and the reference graph calculations. Run both commands from this directory with Python 3.9 or newer.

```sh
python3 -IB verify.py
python3 -IBO verify.py
```
