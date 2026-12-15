# Which point counts occur at the minimum lattice volume?

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Lean](../../lean/PrismCount.lean) · [Exact examples](verify.py)

**🟡 Partial Lean · Unrefereed · 15 December 2026 UTC**

## Answer

For $d\ge3$, $c\ge2$ and integers $b,c,d$, a $d$-dimensional lattice polytope with $b$ boundary lattice points, $c$ interior lattice points and
$$
d!\operatorname{vol}(P)=dc+(d-1)b-d^2+2
$$
exists exactly when
$$
d+1\le b\le dc+2d+2.
$$

This proves the missing necessity in [Ginji Hamano, Ichiro Sainose and Takayuki Hibi, *Lattice polytopes with the minimal volume*, Conjecture 4.3, p. 362](https://ajc.maths.uq.edu.au/pdf/90/ajc_v90_p357.pdf#page=6), numbered [3.3 in the preprint](https://arxiv.org/pdf/2409.12212#page=5). Their Theorem 4.2 gives sufficiency. We use the geometric formulation above because the extra restriction $b\ge c+d+1$ in the introductory definition of a triplet is incompatible with the stated range and examples at $b=d+1$. If imposed as a domain restriction, take the intersection with that domain. The assumption $c\ge2$ matters, as their Example 4.5 shows.

## Method and prior work

Quadratic equations lift the point configuration to a lattice polytope of degree one, in one higher dimension. The key step takes the identity component of the common zeros of the quadrics inside the coordinate torus. The lifted geometry puts all lattice points on at most $d+1$ parallel lines back in the original space. A facet-volume calculation then places the projection of the interior line at the barycenter of the others.

The proof uses [Hibi's lower inequalities and Tsuchiya's triangulation result](https://arxiv.org/pdf/2010.13617), [Park's theorem on quadrics](https://doi.org/10.1515/forum-2019-0275) and the [Batyrev–Nill classification](https://arxiv.org/pdf/math/0602336). Earlier work on [Castelnuovo polytopes](https://doi.org/10.1007/s10801-020-00961-4) and [minimal-volume triangulations](https://ajc.maths.uq.edu.au/pdf/85/ajc_v85_p159.pdf#page=4) supplies related criteria. [Hà, Hibi and Zanello](https://arxiv.org/pdf/2404.08183#page=2) study related numerical vectors in graded algebras.

On 15 December 2026 searches covered the published and preprint statements, authors, titles, identifiers, Castelnuovo triplets, degree-one lifts, toric scrolls and Lawrence prisms. They included OpenAlex, zbMATH, DataCite, Zenodo, arXiv and public problem collections including the [reference catalogue](https://github.com/1337isnot1337/solved-conjectures/tree/26e8ea0280ab43a5507e500fb890d152258134fd). No earlier proof of the necessary boundary bound was located. Citation databases have gaps and one service rate-limited a query. Priority is unconfirmed.

## Verification

[`PrismCount.prism_count`](../../lean/PrismCount.lean) checks the finite inequalities in §§4–5. From the two endpoint heights, facet and projection identities, positive lower bounds on the subdivision volumes and interval inequalities it derives unit subdivision volumes and the stated upper bound. Four declarations are registered. The algebraic geometry, toric lift, geometric interpretation of the sums and intervals, and cited existence theorem are outside Lean.

The optional Python checker tests every count in the range for $3\le d\le7$ and $2\le c\le6$. Its projected vertices are the standard basis vectors and their negative sum. At the center and these vertices it specifies vertical lattice intervals and takes their convex hull. It counts points in dilates $0$ through $d$ directly from their fibers, then recovers normalized volume by finite differences and the interior count by Ehrhart reciprocity. A further example at the upper bound has outer lengths 0, 3 and 6.

Follow the [pinned setup](../../lean/README.md) and run from the repository root.

```sh
(cd lean && lake env python3 -B check.py PrismCount)
python3 -IB results/castelnuovo-bound/verify.py
```
