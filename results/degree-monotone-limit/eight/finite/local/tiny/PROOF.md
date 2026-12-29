# The minimum at orders below twenty

Let $h(n,8)$ be the minimum size of a finite simple graph on $n$ vertices with no simple path on eight vertices of nondecreasing degree, in which adding any missing edge gives such a path. Degrees are recomputed in the augmented graph. Reversing paths includes the nonincreasing direction. This completes the order-eight case related to [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12).

**Theorem.** For $n<8$ only the complete graph qualifies, so $h(n,8)=\binom n2$. For $8\le n\le19$ the values are as follows. The last two columns specify the exclusions requiring the search below, with inclusive edge ranges. A high vertex has degree at least four. A high peak has no neighbor of strictly greater degree.

| $n$ | $h(n,8)$ | Edges searched | High peaks searched |
|---:|---:|:---|:---|
| 8 | 19 | 0–18 | all |
| 9 | 19 | 0–18 | all |
| 10 | 16 | 15 | all |
| 11 | 21 | 16–20 | all |
| 12 | 22 | 18–21 | all |
| 13 | 21 | 19–20 | all |
| 14 | 22 | 20–21 | all |
| 15 | 24 | 22–23 | all |
| 16 | 25 | 24 | all |
| 17 | 26 | 25 | at most two |
| 18 | 27 | none | — |
| 19 | 29 | 28 | at most two |

Together with [orders 20 through 156](../TABLE.md) and [the formula from 157](../../SHARP.md), this determines the minimum for every order.

## Upper bounds

Each line of [examples.txt](examples.txt) gives $n$, the number of edges and then the edges as pairs of letters, starting at a. For every missing pair, [paths.txt](paths.txt) gives $n$, that pair and a word of eight distinct vertices in path order. [certify.py](certify.py) checks the edge lists and the words against the graph after each insertion, including the two new degrees. Of the 813 words, 367 avoid the new edge.

To rule out an original path the check starts with every singleton and records the visited set and last vertex. From each state it appends each unused neighbor of at least the current degree. Future choices depend only on the state, so keeping one representative of each state loses no attainable path order. After seven extensions every list is empty.

## Reduction of the lower bounds

Write $e$ for size and $D=7e-10n$. The [subcubic theorem](../SUBCUBIC.md) guarantees a high vertex. The following three alternatives account for every smaller edge count outside the table's search columns.

* With at most two high peaks, $3n-2e\le1$ by the [two-peak bound](../../TWOPEAKS.md) and the exclusions of deficits [three](../DEFICIT3.md) and [two](../DEFICIT2.md).
* With at least three high peaks and maximum degree four, [the gap above zero](../../FOUR.md) gives $D=0$ or $D\ge4$. The [small-surplus exclusions](../FOUR_SMALL.md) also forbid $(n,D)=(17,5),(19,6)$.
* With at least three high peaks and maximum degree at least five, [the many-peak bound](../MANY.md) gives $D\ge7$.

For example at $n=18$, even $e=26$ has deficit two and $D=2$. The function named coverage in [certify.py](certify.py) takes every $0\le e<h(n,8)$ in the displayed table and each alternative, checking that the search includes it or the corresponding bound excludes it.

## Structural facts used in the search

All path lengths below count vertices. Call vertices of degrees two and three lows and cubics, respectively. Use the local reductions of [the two-peak proof](../../TWOPEAKS.md), which credit [Akbar Davoodi, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3) for the low-degree facts. We spell out which conclusions apply with arbitrarily many high peaks.

A vertex missing a strictly higher peak must be ready. This means that raising its degree label alone by one, without changing any edge, gives a seven-path ending there or an eight-path somewhere. Indeed after inserting the missing edge the raised peak can occur only last. If the path uses the edge delete the peak, otherwise undo its raise. Raising a peak alone enables no new step. Thus a peak below the maximum ends an original seven-path, necessarily containing all its equal neighbors. Also of two nonadjacent peaks of equal degree at least one ends an original seven-path avoiding the other, by inserting their edge.

The local reductions up to the heading *Counts* use these tests on individual vertices and pairs, with no upper bound on the number of high peaks. They give no isolate, at most one leaf, and lows inducing only singletons and pairs. A leaf must touch every high peak. The reduction there discards whole cubic components. Here there are none. Each component inherits saturation for internal nonedges, since the other components stay unchanged. A whole cubic component would therefore be a four-clique by the subcubic theorem. Its vertices would be peaks below the maximum with no seven-path. The cubic reduction now gives every cubic a high neighbor. Hence the induced cubic components are singletons, paths or cycles of order at most six, since a seven-path of cubics extends to a high.

A paired low at a cubic forces a path of four cubics with a paired input at each end, called a row. Indeed its raise requires six predecessors through that cubic avoiding the raised low. At least four cubics are necessary, while the pair followed by the cubic path and a high allows at most four. The other end must therefore allow two lows. The two ends must use different pairs, since the six predecessors include both lows at the opposite end and avoid the raised low. The enumeration allows all pairings, testing the extra cases on the completed graph.

A paired low directly at a high is unready and so touches the sole high peak. Two such lows must be mates, and none can coexist with a leaf, as shown in the first paragraph of *Counts* in the two-peak proof. This argument also uses no peak bound. Their number $b$ is even since each row accounts for two paired lows. Hence $b=0$ or $2$. A unique high peak is the unique maximum.

One further restriction is useful. If a cubic has only one high neighbor $u$ and $d(u)>4$, then $u$ is the sole high peak. Otherwise the cubic misses a high peak. Raising the cubic alone creates no new direction on old edges, and an original seven-path ending there would extend to $u$. This contradicts readiness.

## Path tests with omitted vertices

The following rule justifies both exact and preliminary tests in [core.cpp](core.cpp). Retain the vertices above a degree cutoff, with their ambient degree labels. A nondecreasing path visiting the retained graph has an initial segment of omitted vertices followed by a path of retained vertices. Mark each possible first retained vertex by the largest number of omitted vertices that can precede it, or zero if none. A longest such prefix is disjoint from every retained continuation. Thus a search inside the retained graph starting with length one plus the mark is exact for paths meeting it. The rule still holds after an internal insertion, as the omitted vertices keep their smaller labels. Paths wholly below the cutoff are unchanged by the insertion and cannot newly reach eight.

When only upper bounds on marks are known, absence of an eight-path in this test suffices to reject an insertion. A positive result with upper bounds is used only to keep a candidate. The searches orient each edge in every nondecreasing direction and recursively visit unused neighbors, so both orders along an equal edge are allowed.

## Enumeration

**High vertices.** Choose the counts $H,N,L,\ell$ of highs, cubics, lows and leaves with sum $n$, $H\ge1$ and $0\le\ell\le1$. Distribute
\[
                 2e-4H-3N-2L-\ell
\]
as the excess above four of the high degrees, in nonincreasing order with each degree at most $n-1$. A suffix cannot take more than its length times the remaining per-vertex excess cap. When all high degrees are four they all count as peaks.

Decide the high adjacencies one row at a time above the diagonal, starting at vertex zero. At row $i$ each as yet unprocessed vertex has at most $n-i-1$ additional neighbors. From column $j$ on, vertex $i$ has at most $n-j$ more choices including nonhighs. In a consecutive class of unprocessed columns of equal prescribed degree and identical adjacency to earlier rows, try each possible number of neighbors, taking the first columns of that class. A permutation of the entire completion within the class realizes this order without changing an earlier decision. Induction preserves a labeling of every possible high graph. All later attachments are free to follow the same permutation.

Compute the peaks and apply the requested group restriction. The unused degree at a high is its capacity, at most $n-H$. The sum of capacities lies between $N+\ell$ and $3N+2L+\ell$. For each high $u$, compute the greatest order $s(u)$ of a high-only path starting there, stopping at eight. Reject if $s(u)\ge8$, or $s(u)\ge7$ with positive capacity, since a lower neighbor can precede it. Test each missing high edge using initial upper marks zero at full vertices and otherwise
\[
               \min\{7-s(u),6,N+\min(2,L+\ell)\}.
\]
Indeed the old lower prefix must allow the old high continuation, and at most two vertices of degree below three can precede cubics.

**Cubic pieces.** Reserve $\ell+b$ slots at vertex zero if positive, requiring a unique peak. For $r$ rows the number of singleton lows is $I=L-b-2r$. Try all feasible $b,r$. Let $A$ be the sum of capacities after the reservation. For a cubic piece let its cost be its number of high incidences less its number of singleton-low incidences. The required total is $A-2I$, since each singleton low has exactly two incidences in the high and cubic graph combined.

| Piece | High neighbors per cubic | Cost |
|---|---|---:|
| Row | one | 4 |
| Singleton with $h=1,2,3$ highs | $h$, leaving $3-h$ single lows | $2h-3$ |
| Cycle of order $3\le m\le6$ | one | $m$ |
| Other path of order $2\le m\le6$ | one internally, $2-l,2-r'$ at the ends | $m+2-2l-2r'$ |

Here $l,r'\in\{0,1\}$ indicate single lows at the two ends, ordered $l\le r'$ by reversal. Generate the rows first, then the other pieces in nondecreasing type order with the required total cost. Each remaining cubic contributes between $-1$ and $3$ to the cost. No vertex may require more than $I$ single lows.

At position $j=0,\ldots,m-1$ on a path put
\[
                    g(v)=\max(j+1+l,m-j+r'),
\]
using $l=r'=2$ for a row. This is the longest prefix ending at $v$ through degrees at most three, by entering from either end. On a cycle it is $m$ and at a singleton it is one plus the indicator of a low neighbor. Each proposed high neighbor $u$ must have capacity, obey $g(v)+s(u)\le7$, and pass the sole-high-neighbor restriction above. Each high needs at least its remaining capacity in eligible cubics and singleton lows combined.

**Testing possible attachments.** For a missing edge between highs, sharpen the upper mark at each high to the largest available input among the reservation at zero, a single low if possible and $g(v)$ over eligible cubics. Test every such insertion. For each cubic $v$ try each subset of eligible highs of the prescribed size as its neighborhood there. For each high $w$ outside the subset test inserting $vw$. The retained graph now consists of the highs with $w$ raised and one temporary vertex representing $v$ at degree four, with the proposed neighbors and $w$. Its incoming mark is at most $g(v)-1$. For the highs omit $v$ from the eligible inputs, and where $v$ uses the last capacity allow only the reservation. Deleting $v$ from the lower graph cannot lengthen any lower path. These are therefore upper marks for every actual completion.

Assign a surviving subset to each cubic, enforcing capacities. For paths with equal end types retain the lexicographically first sequence of neighborhood masks up to reversal. For cycles include rotations and both directions. Sort these representatives within each identical piece type. Each operation permutes only vertices still interchangeable before pairing low incidences, and the pairings may follow the permutation. Unequal end types have already been oriented.

**Completing the graph.** Retain all highs and cubics. Each unfilled high slot now requires a single low. The exact incoming mark is two at each row end and at vertex zero if $b=2$, otherwise one if a single low or leaf is incident, and zero elsewhere. Pairing choices do not change these marks. Test absence of an original eight-path and presence after each internal insertion. An original path wholly below the cutoff is impossible.

Attach the leaf and the pair at zero if present. Pair the row ends arbitrarily, adding a path through two fresh lows for each pair. To place a singleton low, choose the first vertex with remaining demand and any different vertex with demand. Join both to a fresh low and repeat. Every completion pairs a stub at the first vertex with some such partner. This includes repeated use of the same two core vertices for different lows. Finally check the degrees and edge count, absence of an original eight-path and all insertions afresh on the entire graph, without marks. The last step includes all changes of labels at low vertices and leaves.

## Reproduction

Run the two commands in this directory with Python 3 and a C++17 compiler (Clang or GCC with at least 32-bit unsigned integers).

    python3 -B certify.py
    python3 -B search.py

[search.py](search.py) compiles the search in a temporary directory and checks every line against [enumeration.txt](enumeration.txt). The columns are $n,e$, group (0 for all, 1 for at most two high peaks), high graphs passing the initial tests, full piece lists reaching the capacity test, complete assignments entering the core test, cores reaching the pairing stage, complete graphs tested and a witness indicator. The five counts include possible repetitions. They are diagnostics, with no role as bounds or as counts of isomorphism classes.

The 57 rows give totals of 91,614 high graphs, 295,211 piece lists, 5,031,164 assignments, 1,451 cores and 12,910 complete graphs. Every witness indicator is zero. Together with the reductions and the supplied constructions this proves both bounds in every row of the table.
