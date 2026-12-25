# The first grid that rules out a sum of two uniforms

[Catalogue](../../README.md) · [All grid sizes](LIBRARY.md) · [Six cells and explicit families](GRID.md) · [Atom caps](PROOF.md) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed · 25 December 2026 UTC**

Let $S$ have mean one and take values in $\{1/k,\ldots,(2k-1)/k\}$. Is it the sum of two uniform variables on $[0,1]$ under some dependence? If it is impossible, how fine a grid is needed to prove this using joint-tail inequalities with distinct thresholds? We consider refinements with spacing $1/(km)$ for a positive integer $m$, as in [Chaudhary and Khandelwal, Example 4.2 and §7, p. 23](https://arxiv.org/pdf/2610.24197v2#page=23).

## Quantitative results

* **Every fixed grid size.** A [finite list](LIBRARY.md) computed from $k$ alone determines exactly which factors $m$ work for **every** input law. Rejection persists under $m\mapsto m+2$. Beyond an explicit cutoff, the list consists of linear tests of the form $m(\langle x,v\rangle-c)>b$ on each parity, with $x_t=k\Pr(kS-1=t)$. The construction is effective for rational inputs. The formula for real inputs assumes exact comparisons. The general cutoff is large.
* **Worst case.** For each fixed $k\ge6$, among impossible laws with masses in $\frac1Q\mathbb Z$, the largest first rejecting factor grows linearly in $Q$ and is eventually affine on residue classes. For $k=6$ and $Q\ge11$ it is exactly $1+\lfloor Q/z\rfloor$, with $z=3,2,1$ for $Q\equiv0,1,2\pmod3$ respectively. [The six-cell rule](GRID.md) covers every factor and law, including the smaller denominators. In the authors' Example 4.2 the first factor is **5**. A family at each $k\ge6$ needs exactly $\lfloor4/\varepsilon\rfloor+1$.
* **Atom caps.** Impose the ordinary discrete convex order and bound each mass by $c/k$ with $c\ge1$. For $k\ge3$ the [largest excess](PROOF.md) in the specific reflected one-step test is
  $$
  \max\left\{k\bigl(\Pr(S\le 2/k)+\Pr(S\le 4/k)\bigr)-4\right\}
  =\min(c-1,1/2).
  $$
  Under the additional folded order the answer is unchanged for $k\ge4$ and zero for $k=3$. Thus the smallest grid allowing a failure for any given $c>1$ has three cells under the ordinary order and four under both. The maximum concerns this one inequality.

## Earlier results

[Zixuan He, *Sharp lattice limits for sums of dependent uniform variables*, December 10, 2026](https://api.datacite.org/dois/10.5281/zenodo.25030343) already answers the two qualitative questions. The archived description gives sharpness at cap one even with folding, unbounded refinement at six cells, a linear-order example and a general sufficient bound. The version file was unavailable. We used the recorded description and give the exact first factor for its six-cell family in [the six-cell proof](GRID.md).

The cap-one implication is [Chaudhary–Khandelwal, Corollary 3.2](https://arxiv.org/pdf/2610.24197v2#page=9). See also [Li–Liu–Yao, Corollary 4.4](https://arxiv.org/pdf/2608.01442v2#page=12). The reflected inequality is [equation (3.2)](https://arxiv.org/pdf/2610.24197v2#page=7), and the upper bound $c-1$ follows already by specializing [Remark 3.1](https://arxiv.org/pdf/2610.24197v2#page=10). The three-cell endpoint $(0,3/2,0,3/2,0)$ is [Remark 5.12 in the companion paper](https://arxiv.org/pdf/2610.30058#page=22). Our first block interpolates between that endpoint and $(0,1,1,1,0)$ with weight $2\min(c-1,1/2)$ on the former.

Even the example at $k=9$ in [supplementary Remark S4.1](https://arxiv.org/src/2610.24197v2/anc/supplement.pdf#page=7) gives failures at every $c>1$ by interpolation. The permutation $(0,1,3,4,5,6,7,8,2)$ in zero-based indexing has distinct sums and equality for the displayed potential. Mixing in a proportion $\lambda=\min(1,100(c-1))$ of the example keeps both orders and the cap and gives a positive gap $6\lambda/25$ in the supplement's units.

The continuous density question in §7 is separate. See [Pau Garcia-Milà, *A sharp density bound for sums of uniforms*](https://doi.org/10.5281/zenodo.25242927).

## Verification scope

[AtomMaximum.lean](../../lean/AtomMaximum.lean) proves the displayed maximum under ordinary order and the same attainment with both orders for $k\ge4$. [AtomUniform.lean](../../lean/AtomUniform.lean) connects the obstruction to actual continuous uniform marginals. [GridAnswer.lean](../../lean/GridAnswer.lean) proves the equivalence $m\varepsilon>4$ for the finite staircase family for every rational $0<\varepsilon\le1$ and every $k\ge6$.

The full finite-list theorem, denominator growth, complete six-cell analysis, real-parameter extension, small-grid sufficiency and support refinements are written proofs. The six-cell proof includes an exact vertex calculation. [Reproduce the Lean proofs](../../lean/README.md) separately. Running `python3 -IB verify.py` here checks the finite certificates, the atom examples and the layer formula on small grids using only the Python standard library.

Run from the repository root.

~~~sh
(cd lean && lake env python3 -B check.py AtomMaximum GridAnswer)
python3 -IB results/lattice-atom-cap/verify.py
~~~
