# The exact minimum from order twenty

For [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12), write \(h(n,8)\) for the least number of edges in a simple graph on \(n\) vertices with the following property. No simple path on eight vertices has nondecreasing degrees. After adding any one missing edge and recomputing both endpoint degrees, such a path exists. It may avoid the inserted edge.

Put \(C=\lceil1025n/718\rceil\). For \(20\le n\le156\) the answer is \(C+1\) at the following orders and \(C\) at all others.

* \(20,27,\ldots,118\)
* \(23,30,\ldots,156\)
* \(25,32,\ldots,130\)
* \(22,145,152\)

The progressions in the first three lines have step seven. This gives 54 orders at \(C+1\) and 83 at \(C\). See the [eventual formula](../SHARP.md) for \(n\ge157\).

## Orders 20 through 33

The [table from 34 through 156](../SMALL.md) handles the rest of the claimed finite range. Here are the smaller values. The last two columns evaluate \(3n-2e\) and \(L=7e-10n\) at \(e=h(n,8)-1\).

| \(n\) | \(C\) | \(h(n,8)\) | \(3n-2e\) | \(L\) |
|---:|---:|---:|---:|---:|
| 20 | 29 | 30 | 2 | 3 |
| 21 | 30 | 30 | 5 | -7 |
| 22 | 32 | 33 | 2 | 4 |
| 23 | 33 | 34 | 3 | 1 |
| 24 | 35 | 35 | 4 | -2 |
| 25 | 36 | 37 | 3 | 2 |
| 26 | 38 | 38 | 4 | -1 |
| 27 | 39 | 40 | 3 | 3 |
| 28 | 40 | 40 | 6 | -7 |
| 29 | 42 | 42 | 5 | -3 |
| 30 | 43 | 44 | 4 | 1 |
| 31 | 45 | 45 | 5 | -2 |
| 32 | 46 | 47 | 4 | 2 |
| 33 | 48 | 48 | 5 | -1 |

For the upper bounds use the [cyclic rows](../PROOF.md) at orders 21 and 28, the [35-edge construction](FOUR_SMALL.md) at 24 and the [explicit graphs](CONSTRUCT.md) at all other orders in this table.

Suppose a saturated graph has fewer edges than the proposed value. Then \(3n-2e\ge2\) and \(L\le4\), with \(L=4\) possible only at \(n=22\). A high peak is a vertex of degree at least four with no neighbor of strictly greater degree.

* The [subcubic case](SUBCUBIC.md) is impossible.
* With one or two high peaks the [general bound](../TWOPEAKS.md) gives \(3n-2e\le3\). The [deficit-three argument](DEFICIT3.md) excludes three, and the [deficit-two argument](DEFICIT2.md) excludes two throughout this range.
* With at least three high peaks and maximum degree at least five, the [small-order incidence bounds](MANY.md) give \(L\ge7\).
* With at least three high peaks and maximum degree four, the [degree-four gap](../FOUR.md) gives \(L=0\) or \(L\ge4\). Zero requires \(7\mid n\), but at 21 and 28 we have \(L\le-7\). The only remaining case is \(n=22\), \(L=4\), excluded by the [small degree-four classification](FOUR_SMALL.md).

Thus the table is exact. The [arithmetic check](table.py) verifies the joins, including all smaller edge counts, and reads the printed values and the construction sizes directly. The individual arguments above give the graph-theoretic proofs.
