# Exponential arithmetic complexity of group extreme functions

[Catalogue](../../README.md) · [Finite proof](PROOF.md) · [Continuous proof](CONTINUOUS.md) · [Explicit constant](TEMPLATE.md) · [Facet heights](XRAY.md) · [Lean theorem](../../lean/KZAnswer.lean) · [Exact checks](verify.py)

**🟡 Partial Lean · Unrefereed**

The Lean theorem covers the finite cyclic lower bound at right side $1/q$. The continuous result is proved in writing.

## Question and answer

For a function on the $1/q$ grid, its arithmetic complexity is the least common denominator of its grid values. In [*New computer-based search strategies for extreme functions of the Gomory–Johnson infinite group problem*, §2.6](https://arxiv.org/pdf/1506.00017v3#page=18), Matthias Köppe and Yuan Zhou observed apparent exponential growth of this quantity. Their [Appendix B.1, pp. 45–46](https://arxiv.org/pdf/1506.00017v3#page=46) leaves the exponential lower bound for continuous extreme functions unresolved and proves a lower bound for a determinant proxy.

**The growth is exponential.** For every fixed $0<\eta<1/2$, every sufficiently large grid size $q$, and every integer $F$ with $\eta\le F/q\le1-\eta$,
$$
 2^{\,\lfloor q/C_\eta\rfloor-3}
 \le d_{\rm ext}(q,F)
 \le d_{\rm ver}(q,F)
 \le 10^{q/4}.
$$
Here $d_{\rm ext}$ takes the maximum over continuous piecewise linear extreme functions for the infinite group problem with right side $F/q$ and breakpoints on the grid. The finite version $d_{\rm ver}$ takes the maximum over vertices of the finite minimal-function polytope. The upper bounds are those of Köppe and Zhou. A [specific placement](TEMPLATE.md) gives $C=30{,}720{,}000$ for a choice of $F/q$ within $2/q$ of $1/2$ at every sufficiently large $q$.

For **finite** vertices, $d_{\rm ver}(q,1)\ge2^{\lfloor q/72\rfloor-2}$ for $q\ge288$. A second construction allows every nonzero right side, with 144 in place of 72 and $q\ge576$. A [separate consequence](XRAY.md) is exponential growth of the largest normalized height of an X-ray facet ray.

## How the proof works

A sequence in blocks of six has several minimizing pairs with the same sum of indices. Preserving those equalities forces a difference of increments to double at each successive block. Maximization on a face keeps the first difference positive, while all values stay in $[0,1]$. The first difference is therefore exponentially small at an actual vertex.

The continuous construction arranges the six residue classes in separate intervals. Copies of the input intervals supply additive triangles, and explicit minimizing pairs transfer their coverage to the output intervals. Two short auxiliary intervals correct parity in the gaps. Retaining every tight grid triple gives both the doubling property and the coverage needed for continuous extremality. The grid size grows only linearly with the number of blocks.

## Scope and checks

[`CyclicGrowth.finite_growth`](../../lean/KZAnswer.lean) proves that if $q\ge72(n+4)$, some extreme point of the finite polytope at residue 1 has a least common denominator of at least $2^{n+2}$. The formalization includes the partial assignment, the minimum certificate, the choice of an extreme point on a face, and rationality of all finite vertices. It uses the real polytope, with symmetry and the equivalent triple form of subadditivity in [KZFace.lean](../../lean/KZFace.lean). The connection to group extreme functions uses [Köppe and Zhou, §2](https://arxiv.org/pdf/1506.00017v3#page=11). The extra summed bound, the all-residue placement, the continuous proof and the height application are outside the Lean theorem.

To check the tables, finite witnesses and interval placements, run the following commands in this directory with Python 3.10 or later. Both scripts use only the standard library.

```sh
python3 -IB verify.py
python3 -IB layout.py
```

The first script checks the normalized minima, transfer indices, finite subadditivity and 60 additional interval layouts with different right sides and grid parities. The second verifies the integer template, then tests rounding and parity on 72 grids. The written argument supplies the uniform quantifiers. See [Lean verification](../../lean/README.md) for the separate proof checker.

## Context

[Köppe and Zhou, *All Cyclic Group Facets Inject*](https://arxiv.org/abs/1807.09758) establish a general extension result on a refined grid. A bound in terms of the final grid size requires controlling that refinement. Here the new intervals and their gaps fit within a grid whose size is linear in the number of doublings. The source numbering above refers to [arXiv v3](https://arxiv.org/abs/1506.00017v3), associated with the [journal paper](https://doi.org/10.1007/s12532-016-0115-9). No priority claim is made.

From the repository root, run the pinned Lean checker.

~~~sh
(cd lean && lake env python3 -B check.py KZAnswer)
~~~
