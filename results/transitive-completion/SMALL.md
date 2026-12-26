# Exact ordinary completion up to six vertices

With the notation of the [proof](PROOF.md), the ordinary worst-case values for $1\le k\le6$ are
$$
 (H(1),\ldots,H(6))=(1,3,5,7,11,15).
$$
This supplement uses small exhaustive checks. The maximum in the ordinary problem can always be taken over tournaments, since each oriented graph extends to a tournament on the same vertices. We make no corresponding small-order claim for induced copies of general oriented graphs.

## Degree obstructions

In a vertex-transitive oriented graph of order $m$, the common outdegree and indegree are equal, say $d$, so $m\ge2d+1$. A tournament on $k$ vertices with a source therefore requires $m\ge 2k-1$.

For five vertices use a source, then a directed triangle, then a sink, with every arc between the three parts pointing forward. A host of order nine would be a tournament with $d=4$. Its copy's source $x$ and sink $y$ would satisfy
$$
 x\to y,\qquad N^+(x)\setminus\{y\}=N^-(y)\setminus\{x\}.
$$
Call this a tight pair. For each first vertex there is at most one tight partner, since the partner must be a sink in its outneighborhood. Similarly the last vertex determines at most one first vertex. By transitivity the tight pairs therefore form the graph of a permutation $p$ on the whole host.

For any third vertex $w$, exactly one of $x,p(x)$ beats $w$, by tightness and completeness. On a cycle of $p$, this alternation shows that $x$ beats $p^j(x)$ precisely for odd $j$ between 1 and the cycle length minus 1. Indeed, for fixed target $p^j(x)$, start at its immediate predecessor and move backwards. The cycle length must be odd since the last predecessor of $x$ beats $x$. No vertex can be outside this cycle, since comparisons with such a vertex would alternate around an odd cycle. Now the outneighbors at odd offsets induce a transitive tournament, with larger offset beating smaller. This contradicts the directed triangle.

For six vertices use a source, a directed triangle and **two** further singleton parts in that order, again with all arcs forward between parts. The host cannot have $d=5$, at any order. Otherwise the source's outneighborhood and the sink's inneighborhood would each be exhausted by the other five vertices of the copy, so all outneighborhoods and all inneighborhoods would be tournaments by transitivity. For any arc $a\to b$, put $s=|N^+(a)\cap N^-(b)|$. The outdegree of $b$ in $N^+(a)$ and the indegree of $a$ in $N^-(b)$ are both $d-1-s$. Ranging over every arc and using transitivity shows that the multiset of internal outdegrees in any outneighborhood equals that of internal indegrees in any inneighborhood. Here the former would be $(0,1,3,3,3)$ and the latter $(0,2,2,2,4)$, which is impossible. Thus $m\ge13$.

## Reduction of the remaining small orders

At order 13 any transitive automorphism group contains a 13-cycle by orbit-stabilizer and Cauchy's theorem. At orders $2p=10,14$ the respective required degrees 4 and 6 force the only missing adjacencies to form a perfect matching.

In the latter cases an automorphism of order $p$ exists and permutes the $p$ matched pairs cyclically, since the kernel on pairs is a subgroup of the product of the pair-flip groups and has exponent dividing two. An involution exists as well, by transitivity and even order. It can only interchange nonadjacent vertices, so it lies in that kernel and flips some matched pair. By conjugation, each pair is flipped by some kernel element. For any two distinct pairs, some kernel element flips both, using the product of two elements if necessary. Hence the permutation flipping *every* pair preserves all arcs, by examining their two endpoint pairs. It commutes with the automorphism of order $p$ and their product is a $2p$-cycle. Thus in all three remaining orders a cyclic regular group acts.

## Reproducible finite checks

A cyclic host of maximum degree has one of $i,-i$ as a forward difference for each $1\le i\le d=\lfloor(m-1)/2\rfloor$. In even order the involution difference is missing. Use bit $i-1$ of a mask to select $+i$ when set and $-i$ otherwise. The [checker](verify.py) tests every such host in orders 10, 13 and 14, respectively 16, 64 and 64 masks. Translate the source to zero. For each possible sink $y$, inspect all subsets of $N^+(0)\cap N^-(y)$ of the required middle size, retaining only tournaments there. At order 10 none has score list $(1,1,1)$, and at orders 13 and 14 none has score list $(0,2,2,2)$. The numbers of tournament subsets inspected are respectively 4, 120 and 48, counting all masks and choices of $y$.

For the upper bounds the same checker enumerates injections with the first label mapped to zero, reading the induced tournament as a bit string on lexicographically ordered pairs. These masks suffice.

| $k$ | Host order | Masks used | Distinct strings |
|---:|---:|:---|---:|
| 1 | 1 | 0 | 1 |
| 2 | 3 | 0 | 2 |
| 3 | 5 | 0 | 8 |
| 4 | 7 | 0, 3 | 64 |
| 5 | 11 | 0, 1 | 1,024 |
| 6 | 15 | 0, 1, 2 | 32,768 |

Each count is $2^{\binom k2}$, proving coverage. These finite checks are independent of the asymptotic answer.
