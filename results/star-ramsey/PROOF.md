# Three two-leaf stars and a triangle have restricted size Ramsey number 28

For three star colors with target $P_3=K_{1,2}$ in each and a fourth color with target $K_3$,
$$
 R(P_3,P_3,P_3,K_3)=9,\qquad
 \widehat r^*(P_3,P_3,P_3,K_3)=28.
$$
The restricted size is the least edge count of a forcing graph on exactly the Ramsey order. Both values extend to any separate auxiliary palette of forbidden edge-colored cliques whose Ramsey threshold is three. This means that there is a legal coloring of one edge, but every auxiliary coloring of a triangle is forbidden.

This contradicts [Miralaei and Shahsiah, *On the multicolor size Ramsey number of stars and cliques*, Discrete Mathematics 343 (2020), 111899](https://doi.org/10.1016/j.disc.2020.111899), [Conjecture 5.4, author-posted text, p. 12](https://www.researchgate.net/publication/340234993_On_the_multicolor_size_Ramsey_number_of_stars_and_cliques). In their notation $q_1=q_2=q_3=2$, $p_1=3$, $s=3$, $r'=5$, $r=3$, $\alpha=9$. Their odd branch with $r'-1\ge r$ predicts $\binom92-\binom42=30$. Their upper bound remains valid. The pure-star threshold $r'=5$ follows since three matchings can cover $K_4$ and cannot cover $K_5$.

## A forcing host with 28 edges

Delete two disjoint four-cycles from $K_9$, leaving one vertex $x$ untouched. Suppose a coloring avoids all targets. Each star color is a matching. Thus at least five of the eight edges at $x$ are auxiliary. Choose five such neighbors. No surviving edge among these five may be auxiliary, as that would complete an auxiliary triangle with $x$.

The five vertices split between the cycles either one and four, or two and three.

* In the first case the lone vertex has four surviving edges to the other four. Three matchings cannot cover these.
* In the second case at most $1+2=3$ edges were deleted among the five. There are at least seven surviving edges, whereas three matchings on five vertices contain at most six edges.

This contradiction shows forcing with $36-8=28$ edges. For the opposite bound on the order, split eight vertices into two fours, decompose each four-clique into three perfect matchings, and use an admissible auxiliary color across the split. Such a color exists by the threshold assumption on two vertices. This verifies the Ramsey order.

## Every nine-vertex host with at most 27 edges admits avoidance

Its deletion graph $F$ has at least nine edges. If a component has at least five vertices it contains a tree on five vertices. Otherwise all components have at most four vertices. If one contains a triangle, there must be an edge in a different component, since the first component has at most six edges. This gives $K_3\sqcup K_2$. In the remaining case each component is triangle-free on at most four vertices. Its size in edges is at most its order, with equality only for a four-cycle. Nine vertices cannot be partitioned into four-cycles, contradicting the edge count.

We have therefore found five vertices containing one of the following deletion subgraphs. Here $ij$ denotes edge $\{i,j\}$. The first three rows are the three possible trees, distinguished by their maximum degrees four, two and three. The last three columns partition the complement into matchings.

| Deleted edges | Color 1 | Color 2 | Color 3 |
|---|---|---|---|
| 12 13 14 15 | 23 45 | 24 35 | 25 34 |
| 12 23 34 45 | 13 25 | 14 35 | 15 24 |
| 12 13 14 45 | 15 23 | 24 35 | 25 34 |
| 12 13 23 45 | 14 35 | 15 24 | 25 34 |

Color the other four vertices by a one-factorization and the crossing edges by the admissible auxiliary color. Omit any further deleted edges. Each star color is a matching and auxiliary cliques have at most two vertices. This proves the lower bound on size.

## Uniqueness at equality

The same argument classifies the extremal host. With eight deletions the presence of a component of order at least five or of a triangle still permits avoidance, by exactly the same four rows. Otherwise every component is a four-cycle or a tree of order at most four, counting an isolate as a tree. The number of trees equals $9-8=1$. Its order is one modulo four, so it consists of one vertex. Both remaining components are four-cycles. Thus the 28-edge forcing host is unique up to isomorphism.

## Scope and verification

[Low's revised paper](https://arxiv.org/pdf/2612.04750v2#page=18) leaves the odd case out of Corollary A.1. [Low’s original Theorem 2.3](https://arxiv.org/pdf/2612.04750v1#page=3), now [Theorem 7.1](https://arxiv.org/pdf/2612.04750v2#page=14) already implies the forcing direction. Indeed the two four-cycles have support $8=2S+2$, and no five vertices have four or more internal deleted edges without an isolated vertex. The sufficient direction for avoidance also covers the four five-vertex deletions used above. The component argument identifies the exact extremum and classifies equality.

A related boundary case uses $K_4$ as the last target. The Ramsey order is 13. For the lower bound on order take three four-cliques with factorized matchings and color all crossing edges with the fourth color. For the upper bound use $K_{13}-E(2C_4)$. Among the five untouched vertices there must be a fourth-color edge $xy$, since three matchings cannot cover the ten edges. At least five of the other eleven vertices are fourth-color neighbors of both endpoints. They cannot have any edge in that color. If any is untouched it has four neighbors among the five, and otherwise the earlier split argument applies. Thus the restricted size is at most $70<72$, which also refutes the prediction at $r'-1=r$. This is the equality case of the hypothesis on the two orders in the binomial branch.

This settles one case of [OP-3006](https://rainwangphy.github.io/aftd-platform/problems/#OP-3006) and disproves the earlier explicit formula. The more general question about dependence only on total star capacity, the number of odd capacities and the auxiliary threshold remains separate. The standalone argument needs no external graph-theoretic results. The accompanying [verifier](verify.py) checks the four decompositions, the 56 choices at the untouched vertex, and the small component and spanning-tree classifications.
