# Repairing one coincident directed arc

This formalizes the local repair argument in [§§2–3](PROOF.md).
The root module is [ArcRepair](../../lean/ArcRepair.lean). The main theorem is
`ArcRepair.Scheme.packing_of_average`.

## Result

Let A and B be loopless directed relations. Opposite arcs are allowed and
count separately. Let I be a finite index set and let each Fᵢ be a bijection
from the finite vertex set of A to the vertex set of B. Indices may repeat
a bijection. Suppose the Fᵢ agree on the following placements.

- The reserve x goes to u. Each marker z goes to its pin.
- The markers are independent in A, exclude x and have no arc to or from x.
- Every neighbor of u in B, in either direction, is pinned to some marker.

For a proposed endpoint v, test the directed arcs from v to each marker and
back against the corresponding arcs between u and the pin. Also test the
arcs at x against the old images of its neighbors with x placed at Fᵢ(v).
An endpoint is blocked when one of these tests exhibits a clash. Each
coincident ordered arc costs one, plus one if both endpoints are blocked.

If the cost summed over I is strictly below 2|I|, A and B pack.
`Scheme.repair_of_average` identifies an index whose bijection already packs
or has one coincident arc and packs after exchanging x with one endpoint.
An empty index set cannot satisfy the strict inequality. The packing need
not respect the initial placements. No successful move occurs in the
definition of cost or the hypotheses of the average theorem.

## Local proof

- [ArcRepairSwap](../../lean/ArcRepairSwap.lean) implements the exchange by composing
  a transposition with the original equivalence. `Prescribed.exchange_iff`
  proves that the result packs exactly when every old coincidence meets v
  and both local tests pass. It checks all source arcs. For the pair x,v
  itself, adjacency in A forces the old image of v to be nonadjacent to u
  in B. This deals with the change of both images at once.
- [ArcRepairReserve](../../lean/ArcRepairReserve.lean) treats a leaf as exactly one
  incident arc. If the reserve arc is y → x, its test at v forbids
  Fᵢ(y) → Fᵢ(v). The reverse orientation reverses the test. A safe parent y
  can move whenever all coincidences meet y. At a marked leaf the proof
  gives separate tests for swapping the marker and swapping its parent,
  even when the latter equals y. For a single coincidence at any marker,
  moving its eligible free endpoint keeps every pin fixed.
  `leaf_parent_safe_iff` gives the direction test for one marked neighbor.
  With several marked neighbors the safety test ranges over all of them.
- [ArcRepair](../../lean/ArcRepair.lean) counts coincidences and extra charges as
  finite sets of ordered pairs. It proves the exact cost-below-two criterion.
  For a safe reserve parent, every extra charge uses three distinct images.
  At a marker, the pin must receive an arc from the image of y in the
  orientation y → x. The other endpoint must receive one too if safe.
  With an isolated reserve and independent exposed free vertices,
  `Scheme.packing_of_isolated_average` needs only the ordinary coincidence count.

## External steps

The general swap and average results allow arbitrary reserve degree.
They charge both-blocked arcs even when neither endpoint is safe.
Independence of exposed free vertices ensures a safe endpoint on each
coincidence. Only the isolate simplification needs it here. The source-side
selection of components, markers, a safe parent, degree bounds, the choice
of a uniform family, the expectation and numerical estimates (3)–(8), and
the exceptional cases remain external. This proves a conditional repair
criterion and does not establish the all-orders packing conjecture.
