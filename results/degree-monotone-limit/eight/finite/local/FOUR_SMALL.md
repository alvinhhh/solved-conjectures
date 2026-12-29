# Degree four at orders 8 through 33, with surplus four through six

Consider finite simple graphs of maximum degree exactly four with at least three vertices of degree four. A saturated graph here has no simple path of eight vertices with nondecreasing degrees, but has one after inserting any missing edge and recomputing degrees. Reversal covers the other direction. Put \(L=7e-10n\).

**Theorem.** In this class, the following table is exhaustive for \(8\le n\le33\) and \(L\in\{4,5,6\}\). The third column gives the minimum size at each order in that column. The last column gives lower bounds only, in corresponding order.

| L | Orders excluded at this L | Attained (order, size) | Bounds at excluded orders |
|---|---|---|---|
| 4 | 8, 15, 22 | (29,42) | 13, 23, 33 |
| 5 | 10, 17 | (24,35), (31,45) | 16, 26 |
| 6 | 12, 19 | (26,38), (33,48) | 19, 29 |

This addresses [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). We use [F](../FOUR.md) and [T](ONE_TRIANGLE.md). They credit [Akbar Davoodi, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3) for low-degree structure. We use F's reduction and charges together with T's single-triangle exclusion. The additional arguments below reduce the possible high components, restrict the suppliers of long paths at small orders and give five explicit assignments. No claim about other maximum degrees, fewer than three highs or attainability in the last column is made.

## Constructions

Use highs numbered from zero to \(H-1\). Join the listed pairs of highs. Every word describes a separate cycle, except for the indicated open path. Make a fresh vertex per character in order and join consecutive vertices, also joining the last to the first on a cycle. A digit adds an edge to that high and a dash adds none. There are no other edges.

| n | H | High edge | Cycles | Open path | Missing edges checked |
|---|---|---|---|---|---|
| 24 | 4 | 23 | `-0321--1230-` and `-1-13020` | | 241 |
| 26 | 4 | none | `-0231--0221-` and `-20113-033` | | 287 |
| 29 | 5 | 34 | `-0412--2301--0211-` | `332044` | 364 |
| 31 | 5 | 34 | `-0411--1432--2340-` and `-200-123` | | 420 |
| 33 | 5 | none | `-0321--1402--2140-` and `-34014-323` | | 480 |

The finite verification is [four_small.py](four_small.py), run with `python3 -IBO four_small.py`. It checks orders, sizes, degrees and all insertions. For each graph separately, start with every singleton state \((\{v\},v)\). From \((S,v)\) extend to \((S\cup\{w\},w)\) for each unused neighbor of at least the current degree, computed in this graph. Deleting the last vertex proves inductively that each layer records exactly the vertex sets and endpoints of the paths of that order. All five original maxima are seven and all 1,792 insertions reach eight.

## Inputs and row insertions

Write high, cubic and low for degrees four, three and two. Use \(g(v)\) for maximum nondecreasing path order ending at \(v\), and \(s(u)\) for longest path order starting at a high \(u\) in the high subgraph. A lower input to \(u\) is a nondecreasing path below degree four ending at its neighbor. Its order is at most \(7-s(u)\).

Two nonadjacent highs force an original seven-path ending at one and avoiding the other. Raising either enables no new old-edge direction, and the inserted edge must be last. Any original seven-path to a high contains all its high neighbors by extension. A low misses some high, so raising its label to three alone gives a seven-path to it or an eight-path somewhere, by inserting its edge to that high and undoing the high's raise if the edge is unused.

We use the following local lemma of F, sections “Details of the low-degree reduction” and “Reductions and weights”, before any budget restriction. Minimum degree is at least two, lows induce pairs and singletons, every cubic has a high neighbor, and cubic components are paths or cycles. Each paired low attaches to the end of a four-cubic path with paired lows of different pairs at its ends. Such a path is a row. Every row cubic has a unique high neighbor. In particular the number \(R\) of rows is never one. The two outer cubics supply six vertices each, the two interiors five each. Any five-input from an interior traverses both interiors.

Two insertion tests will be used repeatedly.

* Suppose a cubic \(v\) has unique high neighbor \(u\), and \(g(v)\le5\). For another high \(b\), insert \(vb\). The raised \(b\) is terminal. Entering \(v\) from below gives at most five vertices through it, followed only by \(b\) or a path from \(u\). The latter path has length at most \(s(u)\) and \(g(v)+s(u)\le7\). Thus a new path must enter \(v\) from \(u\), requiring an original six-vertex prefix ending at \(u\) avoiding \(v,b\). In particular if \(ub\) is an edge then \(g(b)=7\). The same proof works for \(g(v)=6\) when \(u\) is isolated among highs.
* In the matching case, take a row \(x,a,b,c,d,y\) with low ends \(x,y\), and insert \(xv\) for \(v=b,c,d\) with high neighbor \(u\). A seven-path to \(u\) in the original graph must exist avoiding \(v\) and not using the step from \(x\) to its mate. Indeed the raised \(x\) can enter \(v\) from at most its mate or the cubics before \(v\) read backwards. With \(v\) interior this gives at most two cubics, then \(x,v\) and two highs. With \(v=d\) it gives at most three cubics, then \(x,d\) and one high since a row end supplies six. The new step \(a,x\) otherwise stops. Entering \(v\) from below without using the new edge is bounded by the original input and high suffix. Thus the new path ends in \(u,v\), with its prefix valid originally and the stated step forbidden by the raise of \(x\). The reverse row order gives the symmetric test.

## The high graph must be a matching, allowing isolated vertices

We give the details of the bounded reduction. Use F's accounting with total weight \(2L=\sum_v(7d(v)-20)\). A high of internal degree \(r\) starts with \(2r\) after paying two per lower neighbor. Rows balance. For isolated lows, meaning isolated among lows, take three per side. A direct high side still needs one, a singleton cubic with two lows (type Z) needs \(3/2\) per side, and a pair with one low per end (type Y) balances. All other cubic components have nonnegative remainder even after covering any opposite debts at their lows, as shown in F. The only further charges are as follows.

* A direct high opposite Z or Y pays \(5/2\) or one, requiring respectively \(s\ge5\) or \(s\ge4\).
* Z opposite Z charges \(3/2\) at each corresponding high, requiring \(s\ge4\).
* Z opposite Y charges \(3/4\) at two distinct qualifying highs. The Z, the adjacent Y cubic and its partner require respectively \(s\ge3,4,3\) to qualify.

These bounds count predecessors and successors at the raised low. A sole possible first high in either of the last two cases is ruled out by inserting its edge to the low, since it then becomes terminal. Thus each lower position costs at most three, at most \(3/2\) if \(s=3\), and zero for \(s\le2\). Only Z can incur three at a position, via two Z neighbors across its lows.

We also use F's local observations at the start of “The high graph when \(2L\le6\)”, which precede its assumption on the budget. Leaves in the high graph pay no charge. A high of internal degree two is on a triangle or centers a component \(P_3\). If two internal-degree-two vertices form a triangle with a vertex of larger internal degree, neither pays any charge. In brief, a leaf forces its nonleaf neighbor to lack a seven-path ending there, by the required penultimate leaf. The same holds at the third vertex of that triangle, since both other vertices must occur. The first insertion test then excludes Z and Y at the leaf or pair, and inserting the edge of a charged direct low to the obstructing high gives too few successors. For a degree-two vertex with nonadjacent high neighbors, avoidance requires it penultimately after five lower vertices, so both neighbors are leaves.

Consider a connected high component containing vertices of internal degree at least three, called the core vertices. Let \(p,q\) count core vertices of degrees three and four. The rest are \(f\) leaves, \(b\) pendant pairs forming triangles at one core vertex, and \(d\) single tips on edges between core vertices. Thus the core is connected and its number of edges \(m\) satisfies
\[
 2m=3p+4q-f-2b-2d,\qquad m\ge p+q-1.
\]
The retained weight is at least
\[
 C=3p+8q+2f+8b-2d\ \ge\ 2p+6q+3f+10b-2.
\]
This is nonnegative, as are the costs of isolated highs, edge components, three-vertex paths and triangles (at least zero, four, eight, three respectively). Hence \(C\le12\) separately. In particular \(p+3q\le7, f\le4,b\le1,d\le6\), the last by \(2d\le p+2q+2\).

The short finite check [cores.py](cores.py), run with `python3 -IBO cores.py`, uses only these inequalities and the following necessary condition. For each nonadjacent pair of highs there must be a path ending at one, avoiding the other, whose order equals \(s(w)\) at its first vertex \(w\). If its order is below seven, \(w\) must have a lower position. Indeed the high suffix of an avoiding seven-path cannot be shorter than a longest path starting there, by replacing that suffix. This condition is local to the high component.

For reproducibility, label the \(p\) cubic-degree core vertices first, then the \(q\) others. Try every \(m\)-subset of core pairs of vertices, discarding excess degrees and disconnected cores. Place \(d\) tips on a multiset of core edges, then \(b\) pendant pairs at core vertices, always within residual degrees. Fill all remaining degrees with leaves. This covers every placement up to names of the added vertices. Of 148 generated placements, 132 already have an eight-high path and 14 more fail avoidance. The two survivors are \(K_{1,3}\) and \(K_4\).

The clique costs at least twelve. Equality would require a charge of three on each of its four positions, so every lower neighbor is Z. These supply at most two vertices. No seven-path can then end at a clique vertex, contradicting the first insertion test. The star costs twelve, since its center starts only a two-high path.

Now all components have longest path of order at most three. Only Z opposite Y can incur a charge, requiring the Z and the partner in Y on triangles, since leaves cannot pay. A triangle with any charge has a cubic with unique high neighbor there. Inserting its edge to either of the other triangle vertices forces a four-input at the remaining vertex, by the first test with at most two available highs in the prefix. Thus at least two positions per charged triangle cannot pay. For \(a\) triangle components and \(c\) charged lows, the distinct partner positions and Z positions give \(3c/2\le4a\). Triangles therefore cost at least \(8a\). If one occurs then \(c\le2\), so it costs at least nine and permits only isolated highs alongside it. This is excluded by T's theorem \(L\ge7\) for precisely that high graph.

## Counting and eliminating the stars

Let \(H,N,t\) be the counts of highs, cubics and high-high edges. Write \(J\) for the excess of the number of cubic-high edges over \(N\), and \(D\) for the number of low-high edges. At an isolated low \(x\), write \(a_x,b_x\) for the orders of its incident cubic paths, with zero for a direct high. Let \(U_j\) count vertices on nonrow cubic paths with exactly \(j\) low incidences, singletons allowed, and \(V\) count vertices on cubic cycles. Summing the contributions of the paths, cycles and direct sides gives
\[
 2L=4t+2(J+D)+\tfrac32\left[\sum_x(a_x+b_x-4)+U_1+2U_0+2V\right]. \tag{1}
\]
Indeed a path of order \(m\) with \(j\) low incidences has \(2-j\) extra high incidences and balance \(3m+2(2-j)-3j\) after paying the lows. A direct position has balance \(-1=2+3(0-2)/2\). Summing gives (1).

At this point \(a_x+b_x\ge4\). To see this, raising \(x\) allows at most one additional low, since paired lows feed rows, which cannot lead to \(x\) below the high level. Before the highs there are at most \(2+a_x+b_x\) vertices. Seven ending at \(x\) thus needs sum at least five. A sum below four therefore requires sum three and a suffix of three highs. After the triangle exclusion, the only components allowing three highs are a three-vertex path and a three-leaf star. Each retains at least eight, so at most one such component exists. Every three-high path has its center as the middle vertex. With two cubic sides the tested low misses this center. With a direct side the high suffix must start at that direct high, since a new eight-path after raising the low must enter it from a cubic. Thus the direct high is a leaf, and again the center is missed. Insert the edge to the center. It cannot be used, since at most five vertices can end at the raised low. Without it, an eight-path must still exploit the raised low, as raising a high adds no old-edge direction. It still needs a suffix of three highs, impossible with their common middle vertex raised to five.

Each leaf of a star or three-vertex path has three lower positions, none occupied by a cubic with unique high neighbor. Indeed \(s=3\) there and the center has no seven-path ending there, contradicting the first test for such a cubic. A cubic with \(h\ge2\) high neighbors covers at most \(2(h-1)\) positions. Thus \(2J+D\ge6\) if either component occurs. Since \(t\ge2\), (1) gives \(2L\ge14\), impossible. The highs induce a matching and isolated vertices, as claimed.

## Parameters and the equality cases

Write \(i=L-3\). Integrality gives
\[
 n=7k+2i-1,\qquad e=10k+3i-1,\qquad 1\le k\le4.
\]
Since \(N+2H=2(e-n)\) and \(4H=N+J+D+2t\), we have
\[
 K:=J+D+2t=6(H-k)-2i,\qquad 0\le K\le L.
\]
The number of lows is \(k+H-1\). If the highs are independent, the preceding argument for the side sums gives \(a_x+b_x\ge5\), since there is at most one terminal high.

For \(L=4\) we have \(K=4,H=k+1\). For \(L=5\) we have \(K=2,H=k+1\). For \(L=6\) we have either \(K=6,H=k+2\) or \(K=0,H=k+1\). In particular \(L\ge0\) also follows from the preceding reductions for the smaller surpluses, or directly from F. Since sizes differ by integral units, this proves the lower-bound interpretation of the table once the stated exclusions are shown.

Suppose \(K=L\). Equality in (1) forces every nonrow component to be a path with two low incidences and every isolated low to have side sum four. Thus \(J=0\) and \(D=L-2t\). This gives three further constraints.

1. A direct side requires a matched high, since the raised low needs both highs after it. The opposite path has order four, so both its ends face direct sides. For an isolated low without a direct side, its two paths are distinct, since four distinct cubics must occur. Both orientations must work with distinct first highs, by inserting to any sole first high. Hence the far ends on both sides must meet matched highs.
2. If \(m\) counts isolated lows without a direct side, these conditions require at least \(D+3m/2\) distinct positions at matched highs occupied by direct lows or ends of paths of order at most three. Each one-three incidence needs a three-path end and a singleton shared at most twice. Each two-two incidence needs two distinct far ends, each dedicated to that incidence.
3. When \(D\le2\), every matched high has a cubic neighbor. Inserting its edge to the mate requires a five-input at this high avoiding the cubic, by the first test. Repeating at the supplier requires a second five-input at a different position. Thus \(D+3m/2\le2t\), since just one of three positions per matched high remains.

If \(L=6\), then \(m=2k+1-2R-D\) is odd. Each path involved in these \(m\) lows meets two of them, and each such low meets two distinct paths. Thus \(m\ge3\). With \(t=0\) direct sides are impossible, with \(t=1\) the required count exceeds six, and with \(t=2\) it exceeds four available after reserving five-inputs. With \(t=3\) one needs \(H\ge6\), hence \(k=4\) and there are no isolated highs. Then \(R=0\), since row ends supply six, so \(m=9\), also impossible.

If \(L=4\), we only need exclude \(k\le3\). Again \(t=0\) is impossible. With \(t=2\) we need eight five-input positions, but only row interiors can supply them, at most \(2R\le2k\). Thus \(t=1,D=2,m=0\), giving \(R=k-1\) and one nonrow four-path with direct lows at both ends. The high count excludes \(k=1\) and the row count excludes \(k=2\).

For \(k=3\) there are two rows and two isolated highs. Every isolated high touching a row end needs at least two six-inputs from distinct rows, by the row test at the opposite low. Even if all four ends meet just one high, an interior attached to an isolated high needs a six-input outside its own row. In fact the following stronger argument handles this possible concentration.

In each row the two low ends are paired bijectively to the ends of the other row. For any interior \(v\), apply the row test to each of the two low ends. If its high \(u\) is isolated, the required six-input cannot come from its own row, since both directions traverse \(v\). A fixed six-input from the other row starts with one of the two tested lows followed by its mate, so it fails one test. Hence **both ends of the other row must meet \(u\)**. Each end of the interior’s own row must also meet that high, because any other end high needs an end in the other row. This would use all four positions even before attaching the interior.

Consequently all four interiors meet matched highs. Together with the two direct lows this fills all six positions, with each matched high taking two five-inputs from different rows. The rows must be different since both five-inputs in a row traverse both interiors and the first test requires avoidance. For an interior \(v\) with high \(u\), the row test from each low now requires a seven-path ending at \(u\), necessarily via its mate and a five-input to that mate. The input from the same row uses \(v\) and the single input from the other row fails one of the two tests, as before. This excludes order 22.

## The remaining small orders

It remains to exclude \(L=5,6\) at \(k\le2\) with \(H=k+1\). Thus \(k=2,H=3\), with four lows. There are \(N=10\) cubics for \(L=5\) and \(N=12\) for \(L=6\). Either \(R=2\) or \(R=0\).

**Two rows.** For \(L=5\) the remaining two cubics have no lows and must form a pair, since two singletons require four excess incidences. Thus \(J=2,t=0\). For \(L=6\) the remaining four must form a four-cycle since \(J=0\). In both cases only row ends supply six. Each high touching an end needs two ends by the row test. Hence some high touches no end and has no six-input. The interior row test prevents it touching any interior either. It cannot take four positions from two cubics. In the four-cycle case it would form a whole component with the cycle, impossible by inserting a missing diagonal inside this five-vertex component.

**No rows.** A cubic path touching a low has order at most five by traversing from that low and adding a high. For \(L=5\) with \(t=1\), we have \(J=D=0\), so all four isolated lows join paths with two low incidences. There are four such paths, and no cycle by (1). The matched highs together require four distinct five-input positions by the first test. A four-path can supply two, and a five-path can supply only its second and fourth positions since its ends supply six and cannot meet matched highs. Thus at least two paths have order at least four. The only lengths are \(4,4,1,1\). Both matched highs together use all four possible five-inputs at the ends of the four-paths. But the remaining isolated high also needs a five-input, since applying the first test to one of its cubics requires six vertices ending there, impossible.

For independent highs, the four isolated lows already contribute at least four in the bracket of (1). At \(L=5\) this exhausts the bracket, giving \(J=0,D=2\). There are three paths with two low incidences. At \(L=6\) we have \(J=D=0\) and four paths with two low incidences, with no cycle since the bracket is eight and a cycle would add at least six beyond the four lows.

Every high now requires inputs of length at least five from at least two distinct paths. Each has a cubic neighbor since there are only two direct incidences at most. Indeed apply the first test to any of its cubic neighbors, then to the supplier of the resulting input. In a four-path only its ends supply five, each using the entire path. In a five-path the possible suppliers are positions \(1,2,4,5\). Every input of length at least five uses positions \(2,3,4\), though it need not use both ends. In particular, if a high relies on only one five-path and has an interior neighbor on it, testing that interior is impossible. If it touches only the ends on that path, entering either end with length at least five requires traversing the whole path, so testing an end also fails.

With three paths totaling ten or four totaling twelve there can be at most two paths of order at least four. Both must therefore supply all three highs and neither can be a four-path. Two five-paths leave no room for the third path at order 17. At order 19 the lengths would be \(5,5,1,1\). Insert the edge joining the middle cubics of the two five-paths. Below degree four the cubic paths now have order at most two and only one low may precede them. Among vertices of degree four the two raised cubics each meet only their own original high and each other, so the longest suffix uses at most four vertices. This gives at most seven in total, the final contradiction.

The only finite enumeration used for exclusion beyond the cited structural lemmas is the small high-component check. No graph in the stated range of orders and surpluses remains undecided within the degree and high-count hypotheses.
