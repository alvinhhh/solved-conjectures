# Zero rows and columns

Use the [Rees notation](PROOF.md), allowing an arbitrary group and
arbitrary nonempty index sets. Let $I_+,\Lambda_+$ be the columns
and rows meeting the support. Call their complements $I_-,\Lambda_-$
inactive. Restricting the matrix to $\Lambda_+\times I_+$ gives
the active matrix. When the matrix is zero, every product is zero.
Natural and zero-avoiding conjugacy are then equality. The solutions
are precisely zero with any subset of the triples.

## Natural and zero-avoiding normality

Suppose the matrix is nonzero. The
[calculation of the ambient classes](COMPONENTS.md) uses no
regularity. It still describes both relations. In particular every
triple outside the active rectangle is alone in its class.

For a torsion group and finite indices the following gives a full
list with unique parameters.

* With no supported triple use [List I](COMPONENTS.md) on **all**
  the vertices, including the inactive ones. Its proof is unchanged.
* Otherwise use the subgroup $H$, normalized coordinates and
  component sets $L_{cd}$ from [List II](COMPONENTS.md) on the
  active matrix. Use normalizing factors $1$ at inactive indices.
  Let $\pi:G\to G/H$. In addition choose sets
  $R_{ic},S_{c\lambda}\subseteq G/H$ for inactive $i,\lambda$
  and active components $c$, with
  $$
      R_{ic}L_{cd}\subseteq R_{id},\qquad
      L_{cd}S_{d\lambda}\subseteq S_{c\lambda}.
  $$
  Use $\pi^{-1}R_{ic}$ at every cell from $i$ to a row in $c$
  and $\pi^{-1}S_{c\lambda}$ at every cell from a column in $c$
  to $\lambda$. From inactive $i$ to inactive $\lambda$ choose
  any set of raw labels $W_{i\lambda}\subseteq G$ satisfying
  $$
       W_{i\lambda}\supseteq
         \bigcup_c\pi^{-1}(R_{ic}S_{c\lambda}).
  $$
  Such a set need not be a union of cosets. Include zero if
  the active matrix has a hole or any triple outside the active
  rectangle is used. Otherwise zero is optional.

To prove this, note that in any nonzero product the final row of
the first factor and the initial column of the second must both
be active. A triple with just one inactive endpoint can therefore
participate only at the corresponding end of a word. As in List II,
multiplication along tree edges moves its active endpoint freely
within its component, and multiplication by the local group supplies
the entire coset of its label. Products with the active rectangle
give exactly the first two displayed inclusions. A product between
the two margins through a common component fills precisely the
preimage of the coset product, since the intervening matrix label
lies in $H$ and one can choose any tree edge there. With both
endpoints inactive every further product is zero. This verifies
necessity and sufficiency, including all choices at the corners.

## Prescribed cells without finiteness assumptions

For arbitrary groups, even with infinitely many rows or columns,
use the [simple-cycle test](PATHS.md). One may also allow the
prescribed common local set $H$ to be empty. Omit every edge of
empty weight set, including reverse support edges in that case.
The test on finite
simple cycles is unchanged. The least solution containing zero
uses the same formula with $M=\{1\}\cup H$, with **one exception**.
For a single-edge path from an inactive column to an inactive row
use just its prescribed weight set, with no extra factor $M$.

Indeed, finite walks still describe products. All reductions in
the cycle test and loop erasure concern a finite walk at a time.
An extra right factor in $H$ can be inserted at any active vertex
of a path. At a row use a matrix edge and its reverse. At a column
use the reverse edge first. In either order the possible weights
are exactly $H$ by conjugation invariance. Moving the factor to
the end simply conjugates it. Every path with at least three edges
contains such a vertex. A walk whose erasure is just the exceptional
edge must already be that edge, since there is no incoming edge at
its initial vertex and no outgoing edge at its terminal vertex.
This proves the formula. For $H=\varnothing$ all nonempty closed
walks are forbidden. In particular there is then nothing to insert.

Zero may be removed precisely if at least one triple is retained
and every occupied terminal row meets every occupied initial column
in a nonzero entry. Varying the prescribed hole sets gives every
solution, since one may prescribe its actual hole sets. For infinite
graphs we claim no unique choice of generating edges.

## Linear normality for finite Rees semigroups

Now let the whole semigroup be finite. If the matrix is zero then
distinct triples have distinct principal two-sided ideals, so the
first paragraph applies also to linear conjugacy. For a nonzero
matrix, start with any solution on the active rectangle
[for linear conjugacy](COMPONENTS.md), including zero. Write $C$
for its set of nonzero elements. It can be empty.

1. Choose $A\subseteq I_-$ and $B\subseteq\Lambda_-$. Include
   exactly the cells from $A$ to all active rows and from all active
   columns to $B$, with every label.
2. Include every label in $A\times B$. At all remaining inactive
   corners independently choose any subset of $G$.
3. Keep zero. It may instead be omitted if the active matrix is full,
   the core $C$ is nonempty and no extra triple was included.

In fact, by multiplying on the left and right, active triples are
all $\mathcal J$-related. For a triple with exactly one endpoint
inactive, that endpoint cannot change in a nonzero product, while
the other endpoint and the label can change arbitrarily. Each
inactive corner triple is alone in its $\mathcal J$-class. All these
extra triples have square zero, so the linear criterion
[(1.12)](https://arxiv.org/pdf/2301.04252v3#page=5) gives exactly the
classes just used, with zero separate. Supported classes are unchanged
because no product with an inactive endpoint can be supported.
Products with the active part preserve the chosen margins whenever
nonzero. Products between the margins force precisely $A\times B$.
This proves the list.

In particular set $a=|I_-|$, $b=|\Lambda_-|$, $g=|G|$. Let $l$ be
the number of linear solutions **containing zero** on the active
matrix. The number on the entire semigroup is
$$
 l\sum_{i=0}^a\sum_{j=0}^b
       {a\choose i}{b\choose j}2^{g(ab-ij)}
  +\mathbf 1_{\text{active matrix full}}(l-1).
$$
Indeed the free choices of individual triples lie in exactly $ab-ij$
corner cells. Only solutions with no extra triples permit deletion
of zero, and deleting zero from the one-element solution is excluded.
