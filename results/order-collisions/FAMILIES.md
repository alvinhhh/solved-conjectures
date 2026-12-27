# Structural consequences of the collision test

Use the [definitions and similarity criterion](PROOF.md) for [Question 8.4](https://arxiv.org/pdf/2612.39302v1#page=12). Say that a graph *separates* if it gives exactly $N(G)$ distinct unweighted polynomials, with all three indeterminates $x,y,t$ retained. Write
$$
 M(H;z)=\sum_{j\ge0}m_j(H)z^j
$$
for its ordinary matching polynomial, including the empty matching. For an undirected cycle $C$ write $M_C=M(G-V(C);z)$.

## Complete classification through cycle rank two

**Theorem.** If $|E|-|V|+\#\mathrm{components}\le2$, the graph separates exactly when
$$
 C\longmapsto (|C|,M_C)
$$
is injective on simple cycles of length at least four. This allows arbitrary attached trees and disconnected graphs.

For a cycle of length $m$ and absolute circulation $d$ put
$$
 F_m(d)=t^{(m+d)/2}+t^{(m-d)/2}.
$$
The polynomials for different feasible $d$ are linearly independent, since their supports are disjoint. A triangle always has $d=1$. A permutation with a single long cycle $C$, in either direction, and $j$ transpositions off the cycle contributes in total
$$
 m_j(G-V(C))\,x^{1+j+f}y^f t^j F_m(d_C),\qquad f=n-m-2j .
 \tag{1}
$$
For permutations of this form the powers of $x$ and $y$ determine $m,j$. The contribution with no long cycles never depends on the order.

Cycle rank at most one is immediate. At rank two, either the two units of rank are in distinct cyclic blocks, each a cycle, or one block is a union of three internally disjoint paths between two vertices. Indeed a connected block of rank two has minimum degree two and total degree excess above two equal to two. A single degree-four branch would be a cut vertex. With two degree-three vertices the degree-two chains must all run between them, since a returning chain would again force a cut vertex. The same degree count gives a single cycle at rank one. Cycle ranks add over blocks, as can be seen by splitting at cut vertices.

**Two cyclic blocks.** Let their cycles be $C,D$. If they are vertex-disjoint the additional contribution having both cycles contains the factor $F_{|C|}(d_C)F_{|D|}(d_D)$ and a factor independent of the order. Otherwise it is absent. To extract the absolute circulations, look at permutations moving exactly $m$ vertices in a single cycle. These are isolated by the exponents of $x,y$ since $f=n-m$ and the cycle count is $f+1$. We learn the multiset of absolute circulations at each length.

Thus different lengths leave no ambiguity. At the same length the only ambiguity is a swap. This leaves the double-cycle term unchanged. By (1) a nontrivial swap preserves the polynomial exactly when $M_C=M_D$. For $m\ge4$ two different absolute circulations are possible, for instance $m-2$ and $m-4$. These can be chosen independently in the two blocks, since an orientation assembled from acyclic block orientations is acyclic. A cycle orientation with the prescribed numbers of ascents and descents is acyclic whenever both signs occur.

**One cyclic block.** Denote the path lengths by $l_1,l_2,l_3$. All long cycles use both branch vertices, so (1) is the entire order-dependent contribution. Their lengths are the three pair sums. As before, first recover the multiset of absolute circulations at each length. A length group has size at most three. If the $M_C$ in it are distinct, equality of the polynomials fixes every assignment of these values to cycles. Indeed, each circulation value occurring only once identifies its cycle by its coefficient vector in (1), and there is at most one remaining value of multiplicity greater than one.

Conversely, if $C,D$ have the same length $m\ge4$ and equal matching polynomials, they consist of a common path and one each of two paths of equal length. The next observation gives orders interchanging their unequal absolute circulations, fixing the third, and thus producing a collision by (1). Tree edges impose no further constraints. This proves the theorem.

## Parallel paths

Consider any number $p\ge3$ of internally disjoint paths with common endpoints, with no further vertices or edges. The graph is simple, so at most one path has length one.

**Theorem.** This graph separates exactly when all its path lengths are distinct or it is the diamond, with lengths $1,2,2$.

**Swapping equal lengths.** Orient all paths by reference from the same endpoint to the other and write $s_i$ for the sum of edge signs along path $i$. Each sum ranges from $-l_i$ to $l_i$ in steps of two. An assignment of such sums is attainable unless two paths are forced to be directed all the way in opposite directions. Indeed these are the only possible directed cycles. Every cycle on two paths has absolute circulation $|s_i-s_j|$.

Suppose two paths have common length $L$ and a third length $b$ with $L+b\ge4$. We can choose unequal sums on the first two so that the third sum is not their midpoint.

* For $L=2$, take $0,2$. Then $b\ge2$. Take $0$ on the third path if $b$ is even, $-1$ if odd.
* For even $L\ge4$, take $0,2$ and again take $0$ or $-1$ according to the parity of $b$.
* For odd $L\ge3$, take $-1,1$. Use $2$ on the third path for even $b$, and $1$ for odd $b$.

Any remaining paths can take $0$ for even length and $1$ for odd length. No pair is directed oppositely, before or after the swap. The only possible negative fully directed path in this construction has length one and occurs when $L\ge4$ is even, in which case every other path has an interior sum. Thus swapping the two equal lengths changes an absolute circulation. In the bare parallel-path graph that swap is a graph automorphism, so the corresponding orders have equal polynomials. The only repeated-length case in which no such triple can be chosen is the diamond, which separates by the rank-two theorem.

**Distinct lengths.** There is at most one long cycle in each permutation, as every cycle contains both endpoints. Suppose two orders have equal polynomials. For each fixed length $m$, isolate by (1) the sum over path pairs with $l_i+l_j=m$. In that isolated sum set $x=t^{-1}$ and $y=tw$ in the Laurent polynomial ring. Fixed vertices now have weight $w$ and transpositions weight one. Deleting the two chosen paths including the endpoints leaves a disjoint union of paths on $l_h-1$ vertices for $h\ne i,j$. The corresponding matching sums are
$$
 P_0=1,\qquad P_1=w,\qquad P_k=wP_{k-1}+P_{k-2}.
$$
Subtracting the two isolated sums and cancelling $t^{-1}$ gives
$$
 \sum_{i<j:\,l_i+l_j=m}
 \big(F_m(d_{ij})-F_m(d'_{ij})\big)\prod_{h\ne i,j}P_{l_h-1}(w)=0. \tag{2}
$$

Assume some coefficient difference in (2) is nonzero. Among the contributing pairs with nonzero difference, take the one with largest path length $b$. It is unique since the lengths are distinct and the pair sum is fixed. Necessarily $b\ge2$. At $w=2\mathrm i\cos(\pi/b)$ the recurrence gives
$$
 P_{l-1}(w)=\mathrm i^{\,l-1}\frac{\sin(l\pi/b)}{\sin(\pi/b)}.
$$
This vanishes when $b$ divides $l$. There can be paths longer than $b$ outside the contributing pairs. **First cancel exactly the product indexed by paths outside the union of the nonzero pairs**, once for each such path. Now the chosen term is nonzero at this value of $w$, since every remaining factor in it has length less than $b$. All other nonzero terms contain $P_{b-1}$ and vanish. This contradicts (2). Thus every absolute circulation agrees, as required.

In particular, the lengths $1,2,\dots,p$ give separating graphs of arbitrarily large cycle rank with many repeated cycle lengths. Pairs with the same sum can contribute identical leading length data while their complementary matchings still distinguish them.
