# Exact residues for degree-monotone paths of order seven

Write \(g=23e-32n\) for the excess and \(r=(-32n)\bmod 23\), taken in \(\{0,\dots,22\}\). All graphs are finite and simple. Paths are simple and increasing means nondecreasing in the ambient vertex degrees. A graph is saturated if it has no increasing path of order seven and inserting any missing edge creates such a path after degrees are recomputed. Readiness at a vertex means that increasing just its degree label by one gives either an increasing path of order six ending there or one of order seven anywhere. Let \(h(n,7)\) denote the minimum edge count of a saturated graph on \(n\) vertices. This refines the \(k=7\) case of Žarko Ranđelović's [*On the saturation number for degree-monotone paths*, Problem 15, p. 12](https://arxiv.org/pdf/2612.26514#page=12).

**Theorem, conditional on the preceding structural lemmas.** For every \(n\ge23\),
\[
 h(n,7)=\left\lceil\frac{32n}{23}\right\rceil+
             \mathbf 1_{\{1,2,3,4,5,8,10,11\}}(r)+\mathbf 1_{\{29,39\}}(n).
\]
The indicator terms are disjoint. The two exceptional orders give \(h(29,7)=42\) and \(h(39,7)=56\). Thus **40 is the smallest starting order** for the periodic formula without exceptions. It is also the smallest starting order for \(h(n+23,7)=h(n,7)+32\), since \(h(62,7)=87\). The step 23 is minimal because any fixed eventual step \(p>0\) with constant increment \(c\) would have \(c/p=32/23\) by taking large multiples of the step.

In particular \(\lim_{n\to\infty} h(n,7)/n=32/23\). From order 40 onward the extra edge occurs for \(n\bmod23\in\{2,4,5,9,10,15,17,20\}\). The [earlier small-excess argument](../seven/GAP.md) gives the formula for sufficiently large orders. The sharp starting order uses a refined count, an extension of the discharging estimates and a finite list of blocks. The upper bound is independent of the structural lemmas.

## Lower bound

The [finite reduction](REDUCTION.md) establishes that all cubic and low vertices are ready and there are no leaves when \(n\ge23,\ g\le11\), and also at \((n,g)=(29,15),(39,17)\). The structural input from [the density proof](../seven/PROOF.md) is the exclusion of cubic peaks in components whose peaks are ready, together with the deduction about rows from the paired low vertices. The finite count and transfer estimates are included here. The [small-excess proposition](EXCESS.md) then gives nonnegative excess, excludes \(g\in\{1,2,3,4,5,8,10,11\}\), and excludes both specified pairs.

The excess is congruent to \(r\) modulo 23. For the eight excluded values of \(r\) it must be at least \(r+23\), and the same holds at \(n=29,39\), where \(r=15,17\) respectively. In particular \(e\ge(32\cdot29+38)/23=42\) at order 29 and \(e\ge(32\cdot39+40)/23=56\) at order 39.

## Upper bound by explicit finite certificates

In every block a capital letter denotes a hub. For each three-letter word in the rows column make a path \(x_i,a_i,b_i,c_i,y_i\) and attach the three internal vertices to the indicated hubs in order. Number rows from zero. Add \(x_i y_{\pi(i)}\) with \(\pi(i)=i+1\) cyclically unless a string lists the images in order. The hub edges column gives all edges between hubs. For each cycle word use a separate cycle, one vertex per character. For each letter add an edge from that cycle vertex to the indicated hub. A dot means no extra edge. Blanks denote no additional structure or the default permutation. Hub names are local to each block.

| \(g\) | \(n\) | \(e\) | Rows | \(\pi\) | Hub edges | Cycles |
|---:|---:|---:|---|---|---|---|
| 0 | 23 | 32 | `ABC ABC BAC BAC` | `1032` |  |  |
| 6 | 30 | 42 | `ACB ADB CAD CBD` | `1032` |  | `.AB.CD` |
| 7 | 35 | 49 | `AUB AWB BUC BWC CUA CWA` | `103254` | `UW` |  |
| 9 | 45 | 63 | `ACB ADB CED CFD EAF EBF` | `103254` |  | `.AB.CD.EF` |
| 12 | 37 | 52 | `ABC BCD CDE DEA EAB` |  |  | `BCDE.A.` |
| 13 | 19 | 27 | `ABC BCA CAB` |  |  |  |
| 14 | 24 | 34 | `AUB AUB AWB` |  | `UW` |  |
| 15 | 52 | 73 | `ABC BCD CDE DEF EFG FGA GAB` |  |  | `.ABC.DE.FG` |
| 16 | 34 | 48 | `AUB AUC BWC BWA` |  | `UW` | `.AB.CC.UW` |
| 17 | 62 | 87 | `AWB AWB AWB CUD CUD DXE DXE EYC EYC` | `120436587` | `UW XY` | `AX.YB.U.` |
| 18 | 44 | 62 | `ABC BCD CDE DEF EAB` |  |  | `FFBA.C. .DA.EF` |
| 19 | 26 | 37 | `AUB AWB AWB` |  | `UW` | `AWUB.U.` |
| 20 | 31 | 44 | `AUB AUB AUC BWC BWC` |  | `UW` |  |
| 21 | 36 | 51 | `ABC BCA CAB` |  | `HI IJ JH` | `.BI.HA.JC.I.J.H` |
| 22 | 41 | 58 | `AUC AUD BUC BWD CWA` |  | `UW` | `.ABB.CD.DW` |
| 24 | 28 | 40 | `ACB CAD` |  |  | `.AABB.B CCDD.D.` |
| 25 | 33 | 47 | `ABC BCD CDE DEA` | `1032` |  | `EEDB.A.` |
| 27 | 43 | 61 | `ABC BCD CDA DAB` |  | `HI IJ JH` | `.BI.HA.I.DJ.JC.H` |
| 28 | 25 | 36 | `ACB CAD` |  |  |  |
| 31 | 40 | 57 | `AUB AUB AWB AWB` |  | `HI IJ JH UW` | `.WI.JJ.HU.I.H` |
| 33 | 27 | 39 | `ACB CAD` |  |  | `.AABB.CCDD.BD` |
| 34 | 32 | 46 | `ABC BCA CAB` |  | `HI IJ JH` | `H.BI.` |
| 38 | 29 | 42 | `ABC BCD CDA DAB` |  |  |  |
| 40 | 39 | 56 | `AUB AWB` |  | `HI IJ JH UW` | `AUWB.B. .UI.HA.JW.I.J.H` |

There are three further rules.

* At \(g=13,25\) add a vertex with neighbors \(A,B,C\). At \(g=20\) instead add a vertex with neighbors \(A,C,W\).
* For each of the following three blocks add a path between the specified hubs. The word specifies its new internal vertices using the same convention as the cycle column.

  | \(g\) | First hub | Internal vertices | Last hub |
  |---:|---|---|---|
  | 14 | U | `.WAB.` | W |
  | 28 | B | `.AABB.CCDD.` | D |
  | 34 | I | `.HA.JC` | J |

* At \(g=38\) add a hub \(E\) and paths \(A,d,e,B\) and \(C,f,g',D\). Join each of the four new internal vertices to \(E\).

All 24 graphs are connected and saturated. Every vertex is ready except \(E\) in the excess-38 graph, which is needed only on its own at order 29. Here is a finite verification, specified independently of any search for examples. For a fixed adjacency relation and labeling \(d\), define a Boolean test on a terminal vertex \(v\), a positive order \(k\) and a used set \(S\) containing \(v\):
\[
 F(v,1,S)=1,\qquad
 F(v,k,S)=\bigvee_{u\in N(v)\setminus S,\ d(u)\le d(v)}
                     F(u,k-1,S\cup\{u\})\qquad(k>1).
\]
Induction on \(k\) proves that this builds exactly the increasing paths backwards from \(v\), excluding the other vertices of \(S\). Set \(Q=\bigvee_v F(v,7,\{v\})\). For each listed graph the following are the complete tests.

1. With original degrees, \(Q=0\).
2. For each vertex \(v\), increasing just its label gives \(Q\lor F(v,6,\{v\})=1\) except in the one case specified above, where the value is zero.
3. For each nonedge, adding it and increasing both labels gives \(Q=1\).

The standard-library implementation in [check.py](check.py) verifies the degree counts and tests 835 single raises and 14,050 insertions. It also checks the arithmetic in the finite reduction, the degree-four transfer bounds and the seven remaining integer cases. Run it with `python3 -B check.py`. A second implementation, [verify_table.py](verify_table.py), reads these tables directly and checks paths forwards after rebuilding the allowed directions. Run it with `python3 -B verify_table.py`. These are exhaustive tests of the specified graphs only. No search over a class of unspecified graphs enters the proof.

Ready saturated graphs can be combined by disjoint union. A missing edge between components is certified by the smaller-degree endpoint, breaking ties arbitrarily. A resulting six-vertex ending path can be extended by the other endpoint, and an order-seven path already suffices. For each residue use the indicated block excesses, with repetitions denoting disjoint copies.

| \(r\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Blocks | none | 24 | 25 | 13,13 | 27 | 28 | 6 | 7 | 31 | 9 | 33 | 34 |
| Order | 0 | 28 | 33 | 38 | 43 | 25 | 30 | 35 | 40 | 45 | 27 | 32 |

| \(r\) | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Blocks | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
| Order | 37 | 19 | 24 | 52 | 34 | 62 | 44 | 26 | 31 | 36 | 41 |

The sums of excesses are the required \(r\) or \(r+23\) outside the two exceptional orders. The corresponding order is congruent to \(n\) modulo 23 and is at most 45 except in the columns \(r=15,17\). Since \(n\ge23\) the order in any other column cannot exceed \(n\) by a positive multiple of 23. At orders 29 and 39 use the excess-38 and excess-40 graphs respectively. The tabulated blocks for \(r=15,17\) then apply from orders 52 and 62 onward. Fill the remaining order with copies of the excess-zero block. This proves the upper bound.

## An elementary check for excess 17

Use nine rows \(x_i,a_i,b_i,c_i,y_i\), each a path, indexed by \(0\le i\le8\). Add the edges \(x_i y_{\pi(i)}\), where \(\pi=(0\ 1\ 2)(3\ 4)(5\ 6)(7\ 8)\). Use nine hubs \(A,B,C,D,E,U,W,X,Y\), with just two edges \(UW,XY\) between them. Add a cycle in the order
\[
                      z,p,d,e,q,f,g,r',z .
\]
Here \(r'\) is a vertex name. Each row cubic vertex and each of \(z,d,e,f,g\) gets one extra edge, to the hub in this table.

| Rows | \(a_i\) | \(b_i\) | \(c_i\) |
|---|---|---|---|
| 0, 1, 2 | A | W | B |
| 3, 4 | C | U | D |
| 5, 6 | D | X | E |
| 7, 8 | E | Y | C |

\[
             H(z)=U,\quad H(d)=A,\quad H(e)=X,\quad H(f)=Y,\quad H(g)=B.
\]

The 21 low vertices \(x_i,y_i,p,q,r'\) have degree two, the 32 cubic vertices have degree three and the nine hubs have degree four. This gives \((n,e,g)=(62,87,17)\). An increasing path from a row uses at most two low vertices and three cubic vertices before its first hub. If it uses two hubs, it can reach the first only through a middle vertex, using at most two cubic vertices. From the extra cycle it can use at most one low, two cubic vertices and two hubs. Thus no increasing path has order seven.

Every hub in \(A,\dots,E\) ends a six-vertex path starting at a matched pair of low vertices and traversing all three cubic vertices of a row. There are at least three choices of row. Each remaining hub ends a six-vertex path through its partner, using a matched pair, a cubic end, the middle of a row attached to the partner, and both hubs. There are at least two such rows and either direction of entry works. These paths certify readiness at hubs. They also certify readiness at each cubic vertex \(v\), since one can take such a path to \(H(v)\) from a different row and append the raised \(v\). For a row low vertex, say \(x_i\), start at the mate of \(y_i\) and take \(y_i,c_i,b_i,a_i,x_i\) in succession. This gives six after the raise.

For the three additional low vertices the following witnesses have order seven after raising the vertex in the first column.

| Vertex | Path | Alternative |
|---|---|---|
| \(p\) | \(q,e,d,p,z,U,W\) | \(r',z,p,d,e,X,Y\) |
| \(r'\) | \(q,f,g,r',z,U,W\) | \(p,z,r',g,f,Y,X\) |
| \(q\) | \(p,d,e,q,f,g,B\) | |

Each witness survives raising a second low vertex. For a simultaneous hub raise only \(U\) in the first two paths can cause trouble, and then the alternative works. With a second endpoint cubic use its cubic witness through a row, which avoids the extra low vertices.

It remains to check insertions among the other vertices.

* Between two row low vertices, take the mate of the first, the first, the second, all three cubic vertices from the second's row, and the final hub.
* For a row low vertex and a hub or a cubic vertex outside its row, append the latter vertex to the six-vertex path ending at the raised low vertex. For a nonadjacent cubic vertex in its row use the cubic witness through a different row. If the target is a cubic end, at least three source rows are available, so one can avoid both the original row and the row of the low vertex's mate. For a target middle vertex choose the entry direction in the source row to avoid that mate.
* For two cubic vertices use a cubic witness through a row avoiding both. For a hub among \(A,\dots,E\) there are at least three choices. For a hub in a pair, its partner's source rows exclude the row of the target middle vertex automatically, leaving at most one further forbidden row.
* For a cubic vertex \(v\) and a nonadjacent hub use the cubic witness unless the hub is the partner of \(H(v)\). In that event take a matched pair, a cubic end, and a middle attached to \(H(v)\) in a row avoiding \(v\), followed by \(H(v),v\) and the other raised hub.
* For two nonadjacent hubs, take a six-vertex path to one followed by the other. Such a path never uses a nonadjacent hub.

Thus the block is ready and saturated. Adding copies of the ready 23-vertex block settles \(r=17\) at the lower bound from order 62 onward.
