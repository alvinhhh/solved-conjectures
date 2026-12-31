# Centers of radial Moore graphs of radius two

[Catalogue](../../README.md) · [Proof](PROOF.md) · [All degrees](LEVELS.md) · [Nonsquare case](PROJECTION.md) · [Lean scope](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

[Ceresuela and López, Problem 4.2](https://arxiv.org/pdf/2411.19587#page=18) ask for improved bounds on the maximum number of centers, with particular interest in radius two. Here the graph is simple, connected and $d$-regular, with $d^2+1$ vertices, radius two and diameter three. A center is a vertex of eccentricity two. Write $b$ for the number of vertices that are not centers. An inequality $b\ge B(d)$ gives $C(d,2)\le d^2+1-B(d)$.

## Bounds

* For $d=4$ we have $b\ge8$. For every $d\ge5$ we have $b\ge2d+1$, or $C(d,2)\le d^2-2d$. See the [finite bound](PROOF.md).
* As $d\to\infty$ through all degrees, the [two-threshold argument](LEVELS.md) with the [remainder estimate](ERROR.md) gives
  $$
                      b\ge (15/64)\,d\log_2 d-O(d\log\log d).
  $$
* When $4d-3$ is nonsquare, the [spectral projection argument](PROJECTION.md) gives
  $$
                      b\ge (4\sqrt3/5-o(1))\,d^{7/4}.
  $$
* In degree seven the [upper bound](NINETEEN.md) and [construction](SEVEN.md) give $28\le C(7,2)\le30$. The remaining possibilities above 28 correspond to 20 or 21 noncenters. The [conditions for 20 noncenters](TWENTY.md) restrict that case without excluding it.

These results address the requested improvement at radius two. The exact maximum in general and the proposed equality $C(7,2)=28$ remain open here.

## Proofs

The [defect matrix](PROOF.md) records the excess or shortage of paths of length one or two between distinct vertices. Its zero rows are the centers. The sets of noncenters adjacent to a common center give a family of blocks.

**All degrees.** The [incidence calculation](FOUR.md), [edge switching](SWITCH.md) and [rank argument](RANK.md) reduce the problem to a nonzero matrix on vertices of smaller internal degree. The [neighborhood and entropy bounds](ENTROPY.md) count its distinct rows. A [minimum weight basis](BASES.md) makes the count sharper. [Spherical caps](CAPS.md) control the diagonal of the associated orthogonal projection, and [separate degree thresholds](LEVELS.md) give the stated logarithmic bound. A separate linear estimate proceeds from [cancelling triples](PLANES.md) through [fourth moments](FIVE.md) to [projection constants](WIDTH.md).

**Nonsquare discriminant.** [Spectral multiplicities](SPECTRUM.md) force a large defect space. The [incidence Gram matrix](GRAM.md) bounds its dimension. [Two compressions](PROJECTION.md) control the contribution of the vertices with largest internal degrees.

**Degree seven.** The [first reduction](SEVEN.md) leaves at least 18 noncenters. The next two arguments exclude [18](EIGHTEEN.md) and [19](NINETEEN.md). The [next case](TWENTY.md) has only simple defects, internal degrees between three and six, and at least three missing endpoints at each noncenter.

## Precedents

[Ceresuela and López](https://doi.org/10.1016/j.disc.2025.114533) give $b\ge6$ and describe the degree-seven switch yielding 28 centers. Their paper records $C(4,2)=8$, which is stronger than the estimate at degree four above. [Ceresuela, Dalfó, Fiol, López and Miret](https://www.ejgta.org/index.php/ejgta/article/download/2407/pdf_371) already use walk polynomials and the nonsquare discriminant in Proposition 3.1. The improvement here comes from bounding the number of noncenters using the incidences and the dimension of the defect space.

## Verification

[Lean](../../lean/MooreCenters.lean) derives the finite bounds $b\ge8$ at $d=4$ and $b\ge2d+1$ at $d\ge5$ from [specified finite counts](FORMAL.md). The derivation of those counts from the graph, the asymptotic estimates and the degree-seven refinements have written proofs. After [setup](../../lean/README.md), run `(cd lean && lake env python3 -B check.py MooreCenters)` from the repository root.

### Checking the example

Run [the Python checker](verify.py) with `python3 -IB verify.py` from this directory. It constructs the 50-vertex graph, checks all vertex degrees and expands each ball through radius three. Exactly 28 vertices have eccentricity two. This verifies the lower bound on $C(7,2)$. The upper bounds have written proofs.

Run `python3 -IB distance.py` for an [independent check](distance.py) using a distance matrix. It also checks the identities of all 22 noncenters.
