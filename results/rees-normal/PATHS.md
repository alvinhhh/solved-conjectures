# Prescribing cells over an arbitrary group

Use the [multiplication in a Rees zero-matrix semigroup](PROOF.md)
with a regular matrix on finite nonempty index sets. Here the group
$G$ is arbitrary. In particular, positive powers in an infinite
cyclic group may be available without any of their inverses.

Fix a nonempty subset $H\subseteq G$ closed under multiplication and
invariant under conjugation. It need not contain $1$. Prescribe $H$
as the exact set of local labels $p_{\lambda i}a$ on each supported
cell. For every hole give a subset $A_{i\lambda}\subseteq G$ of
triple labels that must be included. Empty sets are allowed.

**Extension theorem.** There is an exact test for existence of a
naturally normal subsemigroup with these data. Whenever one exists
there is a least one containing zero. It is obtained by unions and
products of subsets of $G$ over finite families of paths. The result
also holds for zero-avoiding conjugacy.

The [class calculation](COMPONENTS.md) holds in any group. It forces
one such $H$ as soon as a supported cell occurs. Thus, by varying
$H$ and the required labels at holes, the construction produces
**every** answer meeting the support. The nilpotent list there needs
no torsion hypothesis either. We make no assertion of decidability
for sets in an arbitrary group.

## The test and the least extension

Use a bipartite graph with distinct copies of the columns and rows.
Give each directed edge the indicated set of weights.

* For $p=p_{\lambda i}\ne0$, put $\lambda\to i$ of weight $\{p\}$
  and $i\to\lambda$ of weight $p^{-1}H$.
* At a hole put only $i\to\lambda$ of weight $A_{i\lambda}$,
  omitting the edge if that set is empty.

For a walk $W$, let $w(W)$ be the ordered product of its weight sets.
The test is
$$
                 w(C)\subseteq H
$$
for every directed **simple cycle** $C$. A backtrack on one matrix
edge automatically passes. Starting vertices are immaterial since
the set $H$ is invariant under conjugation.

For the least extension containing zero, put $M=\{1\}\cup H$.
Include the triples in cell $(i,\lambda)$ with labels in
$$
           \bigcup_{P:\ i\leadsto\lambda} w(P)M,
$$
where $P$ ranges over directed **simple paths**.
If there is a hole, zero is forced by multiplying supported triples
on either side of that entry, using regularity. With full support,
zero may instead be deleted. In that case the nonzero part is
already fixed by $H$.

**Proof.** Every nonempty directed circuit can be started at a
row. Traverse its first matrix edge, then read the remaining edges
as a product of required triples joined by nonzero entries. It is a
supported product whose local label includes that first matrix
entry on the left. This proves necessity.

Conversely the cycle test implies that every nonempty closed walk has
all its weights in $H$. Split a nonsimple walk at a repeated vertex.
If the removed proper closed subwalk has weight $b$ and the remaining
pieces have weights $a,c$, induction gives $b,ac\in H$. Then
$abc=(aba^{-1})(ac)\in H$.

Generate by all required triples, including all the prescribed
supported triples, and by zero. Nonzero products are exactly walks
from a column to a row. When the endpoints are a supported cell, close
the walk with that matrix entry. The preceding paragraph guarantees
that no extra supported local labels arise. All unsupported triples
are singleton classes. This proves natural normality and minimality.

It remains to justify the simple-path formula. Removing a closed
subwalk as above replaces $abc$ by $ac$, with
$abc=(ac)(c^{-1}bc)$. Thus loop erasure leaves only a right factor
in $M$, because $MM=M$. Conversely, at a terminal row $\lambda$
choose any $j$ with $p_{\lambda j}\ne0$. The two-step continuation
$\lambda\to j\to\lambda$ realizes every right factor in $H$.
This proves the formula. $\square$

The factor $M$ matters. Over the additive integers take the
two-by-two diagonal support with identity labels, $H=\mathbb Z_{>0}$
and a single required label $0$ from column one to row two. That
cell then contains all nonnegative integers, although its only
simple path gives just $0$.

Two reductions often shorten the test.

1. Ignore a simple cycle with a matrix entry joining nonconsecutive
   vertices. Let that entry have weight $p$ from $\lambda$ to $i$.
   An arc from $i$ to $\lambda$ on the cycle with weight $a$ gives
   $pa\in H$ by the shorter cycle. Hence $a$ is available on the
   direct reverse edge. Use it with the complementary arc in the
   other shorter cycle. Induction gives the original test.
2. In the path formula, a subpath from an earlier column to a later
   nonadjacent row can be shortened to one edge if those vertices
   have a matrix entry. Closing the subpath with that entry shows
   that the entire weight is available directly.

With no required hole labels the test has a simple form. Give
$\lambda\to i$ the group weight $p_{\lambda i}$ and its reverse
the inverse weight. On a directed cycle of length $2r$ let $g(C)$
be the product of these plain weights. The exact test becomes
$$
                  g(C)H^r\subseteq H.
$$
Indeed each reverse edge contributes one factor from $H$ and
$Hg=gH$ for every $g\in G$. This form is useful when
[excluding nonzero idempotents](ORDERS.md).

The use of paths to read products in Rees matrices is classical.
Compare [Houghton and Sullivan, p. 163](https://doi.org/10.1017/S0017089500005577)
for generation by nilpotents and
[Graham's normalization](https://doi.org/10.1007/BF01703263) for
idempotent generation. Here the input fixes the supported local
labels exactly and permits arbitrary requirements at holes.
