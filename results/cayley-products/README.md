# Cartesian products in induced abelian Cayley hosts

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Verifier](verify.py)

**🟢 Partial Lean with computer-assisted proof · Unrefereed · 27 December 2026 UTC**

Write $\eta(G)$ for the minimum order of an abelian Cayley graph containing $G$ as an induced subgraph. The usual product construction multiplies the two individual host orders. How much can it lose, and when is it exact?

For almost every labeled graph $G$ on $n$ vertices, including almost every connected one,

$$
\frac{\eta(G\square G)}{\eta(G)^2}\le \frac{4+o(1)}{n}.
$$

The two coordinates can share a single sum of squares. When just one coordinate changes, its difference and the change in this sum recover its ordered endpoints. The same construction works for any fixed number of factors. For almost every graph, the resulting order of growth is optimal among labelings that add separate contributions from the factors.

For connected graphs of maximum degree at most two, the product bound is exact **if and only if at least one factor is regular**. The main lower bound extends to $P_a\square X$ for a connected abelian Cayley graph $X$ of degree $r$ and $a\ge\max(4,r+1)$. In that case $\eta(P_a\square X)=(a+1)|V(X)|$.

These answer [Fokam Souop and Bitjoka, Problem 3](https://arxiv.org/pdf/2609.01486v3#page=20), originally [Problem 2](https://arxiv.org/pdf/2609.01486v1#page=19). The equality criterion is restricted to the stated class. The grid construction, square-grid values and [Badalov's rectangle theorem](https://doi.org/10.6084/m9.figshare.35185552) are prior results.

## Three-row grids

The [supplement](WIDTH-THREE.md) completes the rectangular cases with one side equal to three. For $s\ge3$ both minima for $P_3\square P_s$ equal $4s+3$. Every optimal host and embedding has the stated cyclic form up to isomorphism, translation and reflection, allowing axis exchange for the square. Badalov assumes both sides are at least four. The order of the three-by-three square was known. The supplement includes a [finite verification](width_three_check.py) of 14 small cases. Run `python3 -IB width_three_check.py` for those cases. A [second enumeration](independent.py) constructs the grid column by column. It tests 1,291 connection sets and recovers the same 16 normalized embeddings. See the [coverage argument](COVERAGE.md) and run `python3 -IB independent.py` to reproduce it.

## Verification

- [CartesianCayley.lean](../../lean/CartesianCayley.lean) proves the two-factor injection and the existence of a symmetric connection set avoiding zero with the exact adjacency equivalence, given injections into a field of characteristic different from two.
- [CayleyLayers.lean](../../lean/CayleyLayers.lean) proves the long-path lower bound given an induced embedding with two saturated interior layers and the constancy of functions that agree across all layer edges. Connectedness supplies the latter hypothesis.
- The prime and random-graph estimates, the separable lower bound, the passage from host degrees to saturation, the grid argument and the short paths are in the written proof.

Run `python3 -IB verify.py`. It compares 270,394 ordered field pairs, 1,572,950 grid pairs and 89,362 cylinder pairs. It also excludes $P_3\square C_4$ at orders 14 and 15 by direct isomorphism tests after degree screening. Both orders are squarefree, so those abelian hosts are necessarily cyclic.
