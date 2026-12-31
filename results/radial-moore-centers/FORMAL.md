# Radius-two radial Moore bound

[MooreCenters.lean](../../lean/MooreCenters.lean) targets Lean 4.35.0 with `import Init`. Its starting point is a system of finite counts on the noncenters, `MooreCenters.Counts V d b`. The following statements quantify over any such system.

* `MooreCenters.Counts.four` gives `8 ≤ b` for `d = 4`.
* `MooreCenters.Counts.noncenters` gives `2 * d + 1 ≤ b` for `5 ≤ d`.
* `MooreCenters.Counts.centers_bound` gives `c ≤ d * d - 2 * d` under the additional order identity `c + b = d * d + 1`.

These are per-instance bounds. The graph construction and the passage to a maximum over graphs remain on paper. There is no spectral or degree-seven refinement in this file.

## Inputs still to be proved from a graph

Use the noncenters as the type `V`, enumerate them in `vertices`, choose one as `start`, and use the induced graph H for `near`. The proofs only use the stated count identities and witnesses. They do not require separate completeness or uniqueness fields for every list.

1. The walk defect matrix gives `paths = 1 + D`, with ones on the diagonal. Supply symmetry, a positive defect in each noncentral row, minimum H-degree two, symmetric adjacency, and the degree and two-step counts. Identify the missing entries counted by `deficits` with the surplus `s`.
2. For each vertex x, list the blocks through x with x removed from each. Supply the number of these blocks, the route partition (1), and the balance equation from commutation. The permutation `packing` expresses that the concatenation of the other members can be completed to the full list of vertices. The graph proof uses absence of short cycles through a center.
3. Count triangles at x by `tri x`. Supply the global incidence sum, witnesses for a triangle when this count is positive, and the adjacent excess sum `edgeIncidence`. Each triangle at x contributes once along each of two incident edges. List in `far x` each nonadjacent endpoint of a nonreturning two-step H-path once, including endpoints reached only once. The identities `costs` and `excess` charge its full path count to q and its count less one to s. A second path through a center would put that center on a quadrangle.
4. Supply the degree-two identity `wedge`. When x has neighbors a and z, let r count their common neighbors other than x and let e indicate adjacency of a and z. Then `paths a z = 1 + r + e`, `tri x = e`, and `s x = r + 2e`. The r endpoints contribute one excess each, and the two adjacent endpoints contribute e each.

## Deductions in the file

The list lemmas bound a sum while retaining one or two specified contributions. Block balance forces a second member of each block. Counting the singleton lists gives both inequalities in (2) and row simplicity if `b ≤ 2d`. The proof of `charge` sums deficits over the disjoint lists and gives the full positive-multiplicity case of (3). The negative-entry variant is unused. The simple-row estimate (4) follows by summing over the far endpoints and bounding the adjacent excess using row simplicity. In that case the paper's t is twice `tri`.

The degree-two argument treats vertices outside triangles first. Their partners would need a triangle with both other degrees two. For a degree-two vertex on a triangle, only degree five survives the initial inequalities, and a spare edge then contradicts the first case. If all degrees were at least four, the lower bound `3k ≤ q` at each end of a positive pair would contradict the simple-row bound. This avoids choosing extremal vertices. A cubic vertex forces degrees seven or eight for the ambient graph after the triangle argument eliminates nine and above. All noncenters are then cubic and lie on one triangle each. The final inequalities force fourteen noncenters, contradicting the triangle incidence sum. The degree-four case uses the same divisibility argument with seven noncenters.
