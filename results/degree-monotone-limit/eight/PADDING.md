# Padding within one edge

By the [density theorem](PROOF.md), for all sufficiently large orders
\[
  h(n,8)\ge \left\lceil\frac{1025n}{718}\right\rceil .
\]
The upper bound
\[
  h(n,8)\le \left\lceil\frac{1025n}{718}\right\rceil+1
\]
works for all \(n\ge1641\). For at least 476 of the 718 residue classes the lower bound is exact for sufficiently large orders.

## Blocks

For a graph of order \(n\) and size \(e\) put \(d=718e-1025n\). Besides the graph of order 718 and excess zero, use these ready saturated blocks.

| Block | Order | Edges | Excess |
|---|---:|---:|---:|
| \(R_j\) for \(3\le j\le5\) | \(7j\) | \(10j\) | \(5j\) |
| \(S\) | 191 | 273 | 239 |
| \(T\) | 544 | 777 | 286 |
| \(U\) | 717 | 1024 | 307 |
| \(V\) | 186 | 266 | 338 |

Use the notation of the main construction. In \(R_j\), use just \(j\) rows and \(j\) vertices \(A_i\), with row indices modulo \(j\). Keep the paths and their low matching. Connect the four cubic vertices of row \(i\), in order, to
\[
                       A_i,A_{i+1},A_{i+\min(2,j-2)},A_{i-1}.
\]

For the other four blocks use the following changes to the main construction.

| Parameter | \(S\) | \(T\) | \(U\) | \(V\) |
|---|---:|---:|---:|---:|
| Number of groups | 5 | 15 | 20 | 5 |
| Number of \(B\)'s (modulus for \(2i+j\)) | 2 | 6 | 8 | 2 |
| Number of initial groups with a fourth \(Y\)-input | 1 | 3 | 2 | 1 |
| Number of \(Y\)'s | 16 | 48 | 62 | 16 |
| Number of \(z\)'s and also of \(x\)'s | 44 | 132 | 178 | 44 |
| Number of \(q\)'s | 8 | 24 | 30 | 6 |
| Number of rows | 4 | 8 | 10 | 4 |
| Number of \(A_i\)'s | 3 | 8 | 10 | 4 |
| Number of \(D_i\)'s | 4 | 8 | 10 | 2 |

In each group with a fourth input, replace \(z_{i,3,2}\) by a \(Y\) attached to \(h_{i,3}\). Number all \(Y\)'s from zero in increasing order of \((i,a)\) at their respective \(h_{i,a}\), pairing the first half to the second half in order. Form the subdivided cycle on the remaining \(z\)'s using the same lexicographic order \((b,a,i)\). For \(Q\) vertices of type \(q\), join \(Y_t\) to \(q_{\lfloor t/2\rfloor}\) through a new \(y_t\) for \(0\le t<2Q\). Pair any remaining \(Y\)'s consecutively starting at \(2Q\), joining each such pair by a path with one new low vertex between them. Row indices are modulo the new number of rows.

For \(T,U\) use the original row and hub rules. For \(S\), give \(A_0,A_1,A_2\) their usual row neighbors, sending the two edges that would go to \(A_3\) from \(r_{3,1},r_{0,4}\) to \(A_0,A_1\), respectively. Join \(D_i\) to \(r_{i,2},r_{i-2,3}\) and keep the matching of consecutive \(D\)'s. The hosts of \(q_0,\ldots,q_7\) are, in order,
\[
                         A_0,A_1,A_2,A_2,D_0,D_1,D_2,D_3.
\]
For \(V\), join \(A_i\) to \(r_{i,1},r_{i+1,4},r_{i+2,3},q_i\). Join \(r_{i,2}\) to \(D_{\lfloor i/2\rfloor}\), add the edge \(D_0D_1\), and join \(q_4,q_5\) to \(D_0,D_1\) respectively.

The [construction and verification](padding.py) uses the [same path checker](check.py) as the main block, including recomputing all degrees and validating every witness after insertion. Run the checker with Python 3 and assertions enabled. For each of the seven graphs the maximum original order is seven. The remaining tests give the following counts.

| Order | Seven-vertex ending certificates | Other readiness certificates | Successful insertions |
|---:|---:|---:|---:|
| 21 | 21 | 0 | 180 |
| 28 | 28 | 0 | 338 |
| 35 | 35 | 0 | 545 |
| 186 | 128 | 58 | 16939 |
| 191 | 131 | 60 | 17872 |
| 544 | 364 | 180 | 146919 |
| 717 | 478 | 239 | 255662 |

## Residues

The three row blocks allow a disjoint union of order \(7j\), size \(10j\) and excess \(5j\) for every \(j\ge3\), since the integers 3 through 5 generate all integers at least three by addition. Also allow \(j=0\).

Set \(r=718\lceil1025n/718\rceil-1025n\), so \(0\le r\le717\). Try \(d=r\) and then \(d=r+718\). According to \(d\bmod5\), choose the indicated initial block with excess \(d_0\).

| \(d\bmod5\) | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Initial block | None | \(T\) | \(U\) | \(V\) | \(S\) |
| \(d_0\) | 0 | 286 | 307 | 338 | 239 |

Use the first choice with \(j=(d-d_0)/5\) equal to zero or at least three. The second choice always qualifies since \(718-338>15\). Add the corresponding row blocks. The padding order agrees with \(n\) modulo 718 by coprimality. Direct substitution over the 718 values (also in the checker) gives maximum padding order 1641, with 476 values allowing the first choice. Fill the remaining order with copies of the main block. The excess is \(r\) or \(r+718\), proving the assertion. No obstruction to the first choice for other constructions is claimed.
