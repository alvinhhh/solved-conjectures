# Smaller orders for degree-monotone paths on eight vertices

For [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12) put
\[
 C=\lceil1025n/718\rceil,\qquad L=7C-10n,\qquad a=718C-1025n.
\]
A graph is saturated when it has no simple path of order eight with nondecreasing degrees and every missing edge creates one with the degrees recomputed. The minimum number of edges is \(h(n,8)\). For every \(n\ge34\), the [two adjacent bounds](CUTOFF.md) put this number in \(\{C,C+1\}\).

The [sharp eventual formula](SHARP.md) determines the answer for every \(n\ge157\). Here are exact values for **all 123 orders** from 34 to 156. The ranges in a row have step seven.

| \(L\) | Orders | \(h(n,8)\) |
|---:|---|---:|
| \(-1\) | 145, 152 | \(C+1\) |
| 0 | 35 to 154 | \(C\) |
| 1 | 37 to 156 | \(C+1\) |
| 2 | 39 to 130 | \(C+1\) |
| 2 | 137, 144, 151 | \(C\) |
| 3 | 34 to 118 | \(C+1\) |
| 3 | 125 to 153 | \(C\) |
| 4 | 36 to 155 | \(C\) |
| 5 | 38 to 150 | \(C\) |
| 6 | 40 to 138 | \(C\) |

## Upper witnesses

A ready graph remains suitable as a block in a disjoint union with other ready saturated graphs. Inserting a cross-edge, use a certificate at the endpoint of smaller original degree, choosing either in a tie. Raising just that label gives an eight-path or a seven-path ending there. In the latter case append the new edge. See the [finite construction](PROOF.md) for readiness and individual block certificates.

The ready blocks of orders 21, 28 and 35 have \(7e-10n=0\). These give all multiples of seven from 21, since any integer at least three is a sum of threes, fours and fives. For \(L=4,5,6\) respectively, take one block from the corresponding triple
\[
 (36,43,50),\qquad(38,45,52),\qquad(54,61,68).
\]
The blocks for 50, 52, 61 and 68 are in the [cutoff construction](CUTOFF.md), the rest in the finite construction. Each triple can be continued by adding copies of the order-21 block. At orders 40 and 47 use [the ten-cycle construction](TEN.md). For \(L=2\) the final three witnesses use [shorter rows](TWO.md). For \(L=3\) the final five use [a triangle and two stars](TRIANGLE.md).

## Exclusions

The cases 145 and 152 follow from the strict excess test in [the proof of the sharp starting order](SHARP.md). Suppose now that \(e=C\) and \(L\in\{1,2,3\}\) in one of the ranges to be excluded. By the [cutoff](CUTOFF.md), maximum degree at most three forces \(n\le30\). Call a vertex high if it has degree at least four and a peak if it has no strictly higher neighbor. The [bound with at most two high peaks](TWOPEAKS.md) would give \(2e\ge3n-3\), whereas
\[
 2C-3n=(2L-n)/7\le-4.
\]
There must therefore be at least three high peaks. The [degree-four gap](FOUR.md) excludes maximum degree four. At maximum degree at least five, the [line-two argument](TWO.md) excludes \(L=2,\ n\le130\), and the [line-three argument](THREE.md) excludes \(L=3,\ n\le118\).

It remains to exclude \(L=1\). For \(e=C\) write \(D=718e-1025n=(5n+718)/7\), so \(D\le214\) and \(D\equiv4\pmod5\). Apply the [full count](ALL.md) as in [the sharp starting order proof](SHARP.md), section “Applying the converse below 364”. There the order cutoff of 145 was needed to enter the local accounting with at least three high peaks and maximum degree at least five. Here these hypotheses have just been established directly. The same local bound \(12D\le2964\) holds. In the notation of the full count, \(D=B+5v,\ 0\le v\le R\), where the \(R\) disjoint rows each use six vertices below degree four. The only \(B\le214\) in its table or exceptional case with \(B\equiv4\pmod5\) are 84 and 214. For 84, \(v\le26\) and
\[
 n=7v-26\le6v\le6R,
\]
leaving no room for a high vertex. For 214, \(v=0\) and \(n=156\), already excluded by [the obstruction at 156](SHARP.md). This proves the table.

The [arithmetic check](small_table.py) independently matches the ranges to \(C,L\), the block sizes and the exclusion budgets. It does not test the structural proofs. The construction scripts and finite case checks are linked from the individual arguments.
