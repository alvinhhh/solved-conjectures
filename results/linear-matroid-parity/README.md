# Collapsibility for independent vector pairs and matrix spaces

[Catalogue](../../README.md) · [Proof](PROOF.md) · [Six matrices](SYMMETRIC.md) · [Graph case](MATCHING.md) · [Verification](FORMAL.md)

**🟡 Partial Lean · Unrefereed · 31 December 2026 UTC**

Let $k\ge2$. A finite list of pairs of vectors over a field defines a complex on the labels of the pairs. A set is a face if it contains no $k$ pairs with all $2k$ vectors linearly independent.

**The collapsibility number is at most $3k-3$, and this is sharp.** Standard basis vectors on the edges of the complete graph $K_{2k}$ attain equality. Here a collapse removes a face and all its cofaces when it lies in a unique maximal face. The cost is the cardinality of the removed face, and the final family is void.

## Matrix questions

The smallest counterexample below uses the six edges of a tetrahedron. Label edge $ij$ by the matrix with ones in positions $ij$ and $ji$ and zeros elsewhere. Over a field of characteristic two, a family stays within rank two exactly when it never takes opposite edges. Each face with at most two edges can be completed in more than one way, so a collapse of cost two cannot even start.

For a family of rank-two generators, take the complex of subfamilies whose linear span consists of matrices of rank at most $r$. The field matters in the two questions in [Lew's thesis, §3.5.3, p. 64](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=76). The [setup on p. 61](https://www.math.cmu.edu/~alanlew/files/theses/phd%20thesis.pdf#page=73) permits arbitrary fields.

* **Conjecture 3.5.13.** For even $r\ge2$, the sharp bound $3r/2$ holds for alternating generators over every field. This settles the question when skew-symmetry includes a zero diagonal. If it means just $A^\mathsf T=-A$, the same result holds over every field other than $\mathbb F_2$, and also over $\mathbb F_2$ when $r=2$. Over $\mathbb F_2$ the bound also holds for every even threshold if the diagonal vectors span at most three dimensions. The remaining case here is the transpose-only convention over $\mathbb F_2$ with diagonal span of dimension at least four and even $r\ge4$.
* **Conjecture 3.5.14.** The proposed bound $r$ for symmetric generators fails in characteristic two, even over infinite fields. [Six symmetric matrices](SYMMETRIC.md) give the boundary of an octahedron at $r=2$. Its collapsibility number is three. The same construction on more coordinates disproves the bound at every even $r\ge2$ and every odd $r\ge5$. This leaves the question restricted to other characteristics untouched.

## Proofs

1. [A collapse lemma and graph matchings](MATCHING.md) bounds collapsibility using the smallest dimension of a face of the forbidden-set polytope that meets the strictly positive orthant. It gives a direct proof for graphs and the stronger bound $2k-2$ for bipartite graphs.
2. [Independent vector pairs](PROOF.md) uses the dual certificate of [Iwata and Kobayashi](https://doi.org/10.1137/17M1141709) and a [dimension estimate on a tree of odd cuts](TREE.md). The last section connects the parity problem to alternating matrices by a Pfaffian identity.
3. [Pairs with optional single vectors](MIXED.md) treats the nonzero diagonal case in characteristic two when the field has more than two elements. The distinction is necessary for this argument. Two diagonal generators can have maximum rank two over $\mathbb F_2$ and three after extending scalars.
4. [The binary rank-two threshold](BINARY.md) uses a separate classification of faces and a direct collapse order.
5. [A binary lift](DIAGONAL.md) handles diagonal dimension at most three and gives a sufficient criterion in dimension four. An example shows why the selection test alone cannot treat all binary matrices.
6. [The symmetric counterexample](SYMMETRIC.md) gives a direct proof for the six matrices and explains how to extend it to higher thresholds.

## Earlier results

The graph bounds for the Leray number are due to [Holmsen and Lee](https://arxiv.org/pdf/2003.11270v2#page=2). The sharp lower bounds follow from the [homotopy types computed by Linusson, Shareshian and Welker](https://arxiv.org/pdf/math/0410345). The bipartite collapse bound already follows from [Aharoni, Holzman and Jiang](https://arxiv.org/pdf/1805.09732v2#page=8). [Briggs and Kim](https://doi.org/10.37236/8844) extended that optimization method to matroid intersection.

Here the optimization is over the convex hull of integral choices of independent pairs. We use the classical connection between linear parity and alternating matrices due to Lovász, and the [weighted parity algorithm of Iwata and Kobayashi](https://arxiv.org/pdf/1905.13371). The proof bounds the dimension of the space of costs that keep a whole set of optimal choices tied.

## Perfect matchings

At the [perfect-matching threshold](PERFECT.md) the answer depends on the edges that occur in a perfect matching. For a bipartite graph on $2n$ vertices with a perfect matching, discard the unused edges and count the remaining components $c$. The Leray number, collapsibility number and least dimension of a convex nerve representation are all $2n-c-1$. A [further application](SEPARATED.md) treats graphs whose line graph has maximum degree at most three.

## Verification

[Formal scope and reproduction](FORMAL.md) describes the two Lean modules and three finite checks. [Lean](../../lean/SymmetricFour.lean) checks the obstruction over $\mathbb F_2$ in terms of kernel sizes. A [second module](../../lean/OptimalIntervals.lean) proves how to order the collapses once the optimizer certificates are given. The general arguments are written proofs.
