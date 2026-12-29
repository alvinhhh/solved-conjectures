# Exact saturation numbers for paths on seven vertices below order 23

For [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12), let \(h(n,7)\) be the least number of edges in a finite simple graph on \(n\) vertices containing no simple path of seven vertices of nondecreasing degrees, in which every single missing edge creates such a path. The ambient degrees of both endpoints change on insertion. The new path may avoid the inserted edge. Reversal covers the nonincreasing convention.

**Theorem.** For \(n<7\) only the complete graph qualifies, since a missing edge could never work. For \(7\le n\le22\) the exact answers are as follows.

| \(n\) | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(h(n,7)\) | 12 | 15 | 15 | 17 | 18 | 18 | 20 | 21 | 22 | 24 | 25 | 27 | 27 | 30 | 30 | 32 |

Together with the [residue formula from order 23](../../residues/PROOF.md) this determines the minimum at every order. The lower bounds here use exhaustive finite calculations. They impose no connectedness condition.

## Constructions

Each line of [examples.txt](examples.txt) gives the order, size and edges of a graph, using the first \(n\) lowercase letters in order. Each line of [paths.txt](paths.txt) gives the order, a missing edge and an increasing path of order seven in the graph with that edge inserted. [certify.py](certify.py) checks all 1,383 insertions. In 550 cases the supplied path omits the new edge.

For each original graph, start at every vertex and extend to each unused neighbor of at least the current degree, recording the visited set and last vertex. Continuations depend only on these two quantities. Thus retaining one representative of each state covers every possible extension. No state remains after six extensions, proving the required absence.

## Orders 7, 8 and 9

The [C verifier](check.c) exhausts each size from zero through the claimed minimum, inclusive. It uses no connectedness or minimum-degree assumption. Sizes are tested separately since inserting an edge can change the allowed directions of old edges.

**Degree sequences.** For size \(e\), enumerate every nonincreasing list of \(n\) target degrees from zero through \(n-1\) summing to \(2e\). At each step the next entry is bounded by the previous entry and by the sum still needed. Reject a prefix if the remaining positions cannot supply that sum even at the current cap. This also enforces zero remainder at the end. Every graph admits a labeling in this order.

**Rows.** At the start of row \(i\), precisely the pairs whose smaller endpoint is less than \(i\) have been decided. For each remaining vertex the deficit from its target must be between zero and \(n-i-1\), the number of other remaining vertices. Partition the vertices after \(i\) by target degree and neighborhood among the earlier rows. For a class of size \(s\), try every number \(t\) of neighbors of \(i\) from zero through \(s\), selecting the first \(t\) members. Abandon choices whose unfilled deficit at \(i\) falls outside the range from zero through the number of vertices left to consider. The row thus finishes with its exact target degree, including the final row with no later vertices.

These classes are intervals. Initially the degrees are sorted. Removing the first remaining vertex and splitting each later interval into a prefix and suffix preserves this property, since all prior distinctions persist. Within a class, every permutation preserves all earlier decisions and degree targets. Given any completion, such permutations move its neighbors of \(i\) to the chosen prefixes, producing an isomorphic completion in a retained branch. Induction over rows proves coverage up to isomorphism. A graph can have multiple isomorphic leaves.

**Path test.** Recompute each degree from its adjacency mask. Direct each edge from smaller to larger degree and in both directions for a tie. Starting at every vertex, recursively extend along outgoing edges to unused vertices. Each prefix is simple and nondecreasing, and every possible next vertex is tested until a path reaches seven vertices or all branches fail. Reject graphs with such a path. Otherwise insert each missing pair separately, repeat the full path test, and restore both adjacency masks. A single failed insertion rejects the graph. Thus the surviving leaves are exactly the saturated leaves, and the coverage argument applies because both tests are invariant under relabeling.

**Counting check.** Each sequence starts with the multinomial number of assignments of its degree multiplicities to the labels. Each class selection multiplies its weight by \(\binom{s}{t}\). Indeed the families of labeled completions for different subsets are disjoint, and permutations within the class give bijections between families of the same subset size, preserving saturation. The same argument applies to label assignments. Thus at every size the sum of leaf weights must be \(\binom{\binom n2}{e}\), which the program checks. Intermediate weights fit in 64 bits since the class factors are at most \(2^s\) and each pair contributes at most once, giving a bound of \(9!\,2^{36}<2^{55}\). Sums of completed weights are bounded by \(2^{36}\).

| Order | Edges | Leaves | Weighted graphs | Leaves without a seven-vertex path in degree order | Saturated leaves | Weighted saturated graphs |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 0–11 | 1,331 | 1,401,292 | 1,246 | 0 | 0 |
| 7 | 12 | 344 | 293,930 | 311 | 3 | 630 |
| 8 | 0–14 | 19,022 | 154,276,028 | 14,805 | 0 | 0 |
| 8 | 15 | 5,183 | 37,442,160 | 3,119 | 6 | 20,160 |
| 9 | 0–14 | 111,363 | 8,348,899,448 | 81,546 | 0 | 0 |
| 9 | 15 | 74,887 | 5,567,902,560 | 41,841 | 4 | 211,680 |

The zero counts for every smaller size give the lower bounds. The supplied certificates attain all three bounds. See the [line-by-line enumeration](first.txt).

## Orders 10 through 22

**Preliminary bound.** For \(10\le n\le22\), every such saturated graph has \(e\ge b_n\) as follows. The three right columns are counts of partial graphs entering the final insertion test below the proposed bound, grouped by the number \(H\) of vertices of degree at least four. None passes. There is no minimum-degree, connectivity or readiness hypothesis.

| \(n\) | \(b_n\) | \(5b_n-7n\) | \(23b_n-32n\) | \(H=1\) | \(H=2\) | \(H\ge3\) |
|---:|---:|---:|---:|---:|---:|---:|
|10|17|15|71|16|282|1181|
|11|18|13|62|14|282|1404|
|12|18|6|30|0|10|14|
|13|20|9|44|0|103|550|
|14|21|7|35|0|13|114|
|15|22|5|26|0|0|5|
|16|24|8|40|0|0|418|
|17|25|6|31|0|0|5|
|18|27|9|45|0|0|1599|
|19|27|2|13|0|0|0|
|20|29|5|27|0|0|0|
|21|30|3|18|0|0|0|
|22|32|6|32|0|0|197|

The [enumeration](lower.py) records the three counts after the order and lower bound in [lower.txt](lower.txt). These bounds meet the constructions except at order 20. Below we exclude the remaining size 29 at that order.

### Structural reduction

The degree classes and peak tests follow the [order-seven density proof](../PROOF.md) and its [finite reduction](../../residues/REDUCTION.md). For the low-degree restrictions compare [Akbar Davoodi, *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3). We give the arguments here to avoid any order threshold.

A peak has no strictly higher neighbor. A vertex is ready if raising just its label by one gives an increasing path of order six ending there or one of order seven anywhere. Every unready vertex sees every strictly higher peak. Indeed in an insertion to such a peak the peak becomes terminal. If the path uses the edge, delete its last vertex, and otherwise undo the peak's raise. A peak is ready precisely when it ends an original six-vertex path, which must contain all its equal neighbors since otherwise it extends. For nonadjacent equal peaks one must end such a path avoiding the other. The only usable new step is the inserted edge, necessarily last.

Call a peak deficient if it lacks a six-vertex ending path. Call vertices of degree at least four high.

There is no isolate, by insertion to a maximum. Every component of order at most six is complete, as no insertion inside it could work. If the maximum degree is at most two, a cycle on at least seven vertices or a path on at least eight gives a forbidden path. On a path component of exactly seven vertices insert the chord from position two to position four. Both original leaves are still leaves, so a spanning path would have two ends of degree one with larger degrees between, impossible. This leaves only disjoint cliques of order at most three, and joining two affects at most six vertices. Thus every degree-two peak must be ready. The degree-two vertices, called low, induce only singletons and pairs. A low cycle would be a whole component of order at most six, hence a triangle, which fails readiness. In a path a six-vertex path ending at an internal low vertex cannot contain both its low neighbors. A leaf cannot see a low vertex with a second lower or equal neighbor, since that low peak would have no six-vertex prefix. If its low neighbor sees a higher vertex, raising the leaf only allows a short path into it from that neighbor. A leaf with any other neighbor is likewise unready. Thus leaves see a maximum of degree at least three, and two leaves are impossible by joining them.

Let \(C\) be induced by the cubic vertices. For a paired low \(x\) with cubic neighbor \(v\) and a cubic peak \(p\ne v\), inserting \(xp\) forces an original five-vertex path to \(v\) avoiding \(x,p\). The raised peak is terminal. A new path off the edge needs the step \(v,x\) and stops there, while one on the edge ends \(v,x,p\), since at most one predecessor could enter \(x\) via its mate.

Two observations apply to any component of \(C\) consisting of peaks.

* If \(v\) has degree two in \(C\), its neighbors \(a,b\) are adjacent. Otherwise the equal-peak test requires a six-vertex path ending at one avoiding the other, with \(v\) necessarily penultimate and at most two lower predecessors. In fact the triangle is the whole cubic component. Suppose \(b\) has a further cubic neighbor \(d\). If \(a\) misses \(d\), test \(a,d\). A path to \(a\) avoiding \(d\) must include \(v,b\), attached to the rest only via \(a\). A path to \(d\) avoiding \(a\) must include \(b\), accessible before \(d\) on the cubic level only via \(v\). Both have order at most five. If \(a\) sees \(d\), test \(v,d\). Avoiding \(d\) traps the cubic part in the triangle, and avoiding \(v\) forces both \(a,b\) before \(d\), again too short.
* A path of six cubic vertices would have both end degrees three inside the path's vertex set. Any outside neighbor extends at that end, reading the path in the appropriate direction. For \(v_1,\dots,v_6\) the index sets of edges \(v_1v_{i+1}\) and \(v_i v_6\) in \(1\le i\le5\) both have size three and intersect, closing a cycle. No outside vertex can touch that cycle, and a cubic component of order six is incomplete.

**Maximum degree three.** One cubic vertex gives at most four vertices in total, since each lower vertex needs a cubic incidence. With at least two cubic vertices there is no leaf. Nor can a paired low vertex attach to a cubic vertex. Its neighbor has at most two neighbors in \(C\), and deleting one of them (or another cubic vertex if isolated) leaves too little for the five-vertex avoidance path, by the triangle observation.

If no cubic vertex is ready they form a clique by the peak test, giving at most six vertices including the low ones. Otherwise a six-vertex path to a cubic vertex uses one low vertex and a cubic path \(u,a,b,c,v\). The initial end \(u\) sees a low vertex, so it has degree one in \(C\) by the triangle observation. The final end \(v\) also has degree one there. Otherwise it has three cubic neighbors, all on the path, necessarily \(a,b,c\). Now \(c\) needs a third cubic neighbor, and \(u,a\) are already full in \(C\). Thus \(u,a,b,v,c\) extends to six cubic vertices, impossible.

Both \(a,c\) are deficient, since a six-vertex ending path there would have to include their respective pendant cubic neighbor penultimately. Hence \(ac\) is an edge. The third neighbor of \(b\) in \(C\) exists by the triangle observation and must be pendant as well, since two steps beyond \(b\) would extend \(u,a,c,b\) to six. This component has six cubic vertices and six remaining incidences. No second cubic component is possible, since each either has no ready vertex or has the same form, and deficient vertices form a clique. Thus \(n\le6+6/2=9\).

**Maximum degree at least four.** Every cubic peak is ready since it misses a maximum. Such a peak cannot have a cubic neighbor of degree one in \(C\), by the penultimate-vertex argument. If it sees a cubic nonpeak, the latter therefore has two cubic neighbors and one high neighbor. Follow the chain of such vertices. Reading a six-vertex path to the peak backwards forces the entire chain, since it must contain the first neighbor and cannot start on the chain (reverse the all-cubic path and append a high vertex). It cannot repeat the peak. If the other end is another peak, each ending path is forced through both peaks, so the peaks are adjacent. Replace the terminal segment \(w,f_1,\ldots,f_t,v\) by \(w,v,f_t,\ldots,f_1\) and append the high neighbor of \(f_1\), impossible.

The chain must end at a nonpeak \(z\) with just one cubic neighbor. All cubic neighbors of the initial peak must be on the forced path, so the entire cubic component is a path between the peak and \(z\). Starting at a low neighbor of the peak and appending a high neighbor of \(z\) bounds its order by four. The six-vertex path to the peak forces order four and a paired low \(x\) at \(z\). The five-vertex avoidance path to \(z\) missing the peak and \(x\) is impossible. A component consisting entirely of peaks is also impossible. It cannot have cubic degree zero or one there, a triangle cannot give six, and an internally cubic component would require six cubic vertices on a path.

Thus each cubic vertex sees a high vertex. The cubic components are paths and cycles of order at most five, since a high vertex can be appended. A paired low with a cubic neighbor is ready by nonadjacency to a maximum. Raising it forces five vertices through that cubic neighbor avoiding the raised vertex. Thus the component is a path of order at least three starting at this neighbor. Traversal from the mate through the pair and the path to a high vertex bounds the order by three. The other end needs a paired low from a different pair. Call this cubic path a row.

A paired low seeing a high vertex is unready, hence sees the unique high peak, a maximum. Two such vertices must be adjacent, since joining nonadjacent ones allows at most a mate before and the maximum after the edge, and enables no new old step. The same holds for joining one to a leaf. Their number \(b\) is even since rows consume two low vertices each. Hence the possible (leaf count, \(b\)) are \((0,0),(1,0),(0,2)\). Rows occur either zero times or at least twice.

Every row cubic vertex \(v\) sees a degree-four vertex ending a six-vertex path. Before insertion each row end has an increasing prefix of order five and the middle one of order four. Thus the high suffix following an end has order at most one, and that following the middle has order at most two. Insert from \(v\) to a nonadjacent paired low \(x\) on the row. At most two vertices precede \(x\) on a path using the new edge. Entry through its mate gives at most one, and entry through the adjacent cubic end is cut off by the raised \(v\). Thus such a path has order at most \(2+2+2=6\). Off the edge a new step into \(x\) stops there. The only other new step is from the degree-four high neighbor into \(v\), necessarily last. Its six-vertex prefix avoids \(x\) and is original. This proves the assertion. A row end has a degree-four peak as its high neighbor, by the bound on its high suffix. If the peak were unique, the maximum degree would be four and all highs would be peaks. At least six row incidences need at least two such vertices. Thus rows exclude both a leaf and a low pair at the maximum.

### Finite check

**Counts.** Let \(N,H,\ell,s,I,B\) count cubic vertices, high vertices (degrees \(d_i\ge4\)), leaves, rows, singleton low vertices and high-high edges. Then
\[
 n=N+H+\ell+2s+b+I,\qquad
 2(e-n)=N+\sum_i(d_i-2)-\ell.
\]
In particular \(1\le H\le e-n\). The verifier ranges over \(n<e<b_n\), these counts and nondecreasing high degree lists, with \(0\le B\le\binom H2\).

Off the rows use cycles of orders 3 to 5 and paths of orders 1 to 5. Each cubic vertex has one compulsory high neighbor. A path supplies two end slots, both on the same vertex for a singleton. Use \(f=0,1,2\) of them for extra high neighbors, the others for singleton lows. A path of order five needs \(f=2\), by traversing it from a low vertex and appending a high neighbor. Cycles use \(f=0\) and supply no slots. With \(c\) nonrow paths and \(F=\sum d_i-2B-N-\ell-b\), high incidences with singleton lows number \(L=F-\sum f\). Thus
\[
                      I=F/2+c-\sum f.
\]
Here \(F\) is even by the degree sum. The routine `parts` lists exactly the shape multisets meeting the order, slot budget and this last identity, subject to enough distinct high neighbors. Its remaining cost \(c-\sum f\) has absolute value at most the remaining cubic order and is at least minus the unused budget.

**High subgraph.** Try every \(B\)-edge set on the high vertices, sorting by internal degree within equal degree classes. Write \(P\) for its peak count. Then \(P\ge H-B\), since edges to a strictly higher neighbor chosen by nonpeaks are distinct. A leaf or either of the \(b\) vertices requires \(P=1\) and uses one incidence at the unique maximum. List all increasing paths on high vertices and let \(S_i\) be the largest order starting at \(i\), with \(S=\max S_i\). Discard \(S>6\), or \(S_i=6\) with a lower neighbor at \(i\).

**Singleton lows.** Let \(w\) of these join two high vertices, so \(\max(0,L-I)\le w\le\lfloor L/2\rfloor\). Each is unready and uses a slot at every peak, hence \(P\le2\) if \(w>0\). Two such lows joined by an insertion require five high vertices after the edge, since neither raise enables any new old step. The same holds with a leaf in place of one, and four high vertices suffice as a necessary condition with a paired low at the maximum (one mate may precede the edge).

For each trial \(w\), `low_possible` recursively pairs off remaining cubic end slots, consuming \(L-2w\) as single slots linking to high vertices. It accepts if any trial meets the following optimistic length tests. Only one unraised singleton low can precede a cubic path.

* A path end of type \((k,f)\) supplies at most \(a=k+[f=0]\) vertices before the raised low. For a link to a high vertex, readiness requires \(a+1+S\ge7\), also necessary for a six-vertex ending witness since \(S\ge1\). Otherwise the link must see the sole peak. In the presence of a leaf or a paired low at the maximum insert from that vertex to the link. The path must use the edge since the link is unready and the other raise enables no new step. At most \(2+[b>0]+k+S\) vertices are available.
* A link between two different cubic paths \((k,f),(m,g)\) is ready. A six-vertex ending witness needs one side with at least five predecessors. Otherwise seven requires \(k+m+1+[f=0\text{ or }g=0]+S\ge7\). A link within one path needs \(k\ge2\) and \(k+1+S\ge7\), since no other low can enter and \(k\le4\).

**Cubic attachments.** The function `widths` records each cubic vertex's required number of high neighbors and its longest original prefix order \(a_v\) through that vertex. This is the longer traversal from a path end, including the low prefix there if present, or the cycle order on a cycle. On rows the orders are \(5,4,5\). A neighbor \(i\) must satisfy \(a_v+S_i\le6\).

For an upper bound on the number of lower vertices before entering at \(i\), use zero if it has no lower neighbor, and otherwise
\[
             \min\{6-S_i,\max(1+[b>0],\max_v a_v)\},
\]
omitting the inner cubic maximum when empty. Indeed any lower prefix can precede any high path from that entry. Adding this bound to each high path order tests necessary ending lengths at peaks and row neighbors, including avoidance in the equal-peak test.

A cubic vertex missing a high peak must be ready. Its original ending order is at most five, so it needs a degree-four neighbor for a new incoming step. If it sees just one high vertex \(i\), that step stops at the cubic vertex and requires a five-vertex prefix to \(i\). Also, for any cubic vertex with sole high neighbor \(i\) and any degree-four peak \(j\) adjacent to \(i\), a five-vertex prefix to \(i\) avoiding \(j\) is necessary. Insert from the cubic vertex to \(j\). A witness using the edge needs six vertices through the raised cubic vertex and one off the edge must use the new step from \(i\) and stop. These are the only extra length tests in `assignments`.

Assign all high neighbor subsets respecting capacities. We may reverse symmetric components, sort identical components, and prefer the smaller index at the first incidence distinguishing two equal-degree high vertices with identical neighbors outside the pair. All these conventions hold simultaneously for the lexicographically least flattened list of neighbor sets among relabelings. Remaining high slots must fit the \(I\) singleton lows and supply the forced minimum of \(w\) at each peak.

**Insertion test without completing the graph.** Retain the high and cubic vertices, the leaf if present, and the \(b\) paired lows at the maximum. Every omitted vertex has degree two, and omitted vertices can only occur as an initial segment in an insertion between retained vertices. Give each retained vertex a prefix of two omitted vertices for a row end, one for an available singleton low slot, and zero otherwise. For each nonedge add it, raise both endpoint labels and try every start with its prefix, extending by all unused neighbors of weakly larger label. Reaching order at least seven is necessary.

Then restore one omitted low vertex at a time and test every insertion from it to a retained nonneighbor. For a singleton try each distinct pair of slot holders, reducing their slot counts by one. For a paired vertex try its row end and every possible mate on another row. Remove its old row-end prefix, give the mate's end prefix one, and give the restored vertex prefix one via that mate. In these insertions the restored low has label three, so the same initial-segment argument holds. Every slot holder and every row end must have at least one choice passing all its tests. Choices need not agree globally. Thus failure excludes every completion. No partial assignment passes all these tests at the sizes below the displayed preliminary bounds.

## The last case at order 20

Apply the same preliminary enumeration to \(n=20,e=29\). In particular \(H\le9\). The program [twenty.py](twenty.py) reuses the definitions from [lower.py](lower.py). Before trying insertions it imposes two additional necessary conditions.

### A stronger test before matching slots

A high peak is a high vertex with no neighbor of strictly greater degree. If two nonadjacent peaks have equal degree, one must end an original increasing path of order six avoiding the other. Raising both makes every old incident edge point strictly into the raised endpoint, so an increasing witness must use the inserted edge last.

Suppose a cubic vertex \(x\) has exactly one high neighbor \(i\). For **every** high peak \(j\ne i\), we require that \(i\) have degree four and end an original increasing path of order at least five avoiding both \(x,j\). Indeed insert \(xj\). The raised \(j\) is terminal, and the only possible new increasing step on old edges is \(i\to x\), requiring degree four at \(i\). A witness using the inserted edge ends in \(x,j\). The prefix of six vertices through \(x\) cannot be original, since it would be possible to append \(i\) to any original such prefix (all its degrees are at most three). It therefore enters \(x\) from \(i\). A witness avoiding the inserted edge must also use \(i\to x\), and then stops since the other old neighbors have degree at most three. In either case the path through \(i\) up to that step has the required avoidance. This argument also applies if \(i\) and \(j\) are nonadjacent or have different degrees.

The [verifier](twenty.py) splits each original path ending at a high vertex at its first high vertex \(u\). The high suffix is one of the listed increasing high paths. For each endpoint \(i\) and excluded peak \(j\) retain the entry \(u\) and order \(s\) of each such suffix avoiding \(j\). There are the following possibilities before \(u\).

* With no cubic vertex, allow zero, one for a free singleton incidence or leaf, and two for a retained low pair. Only the longest such option matters.
* Otherwise choose a cubic neighbor of \(u\) and any contiguous segment of its cubic component ending there. On a cycle take both directions and all segment orders, including proper segments to allow avoidance. On a path include the longest available initial low prefix at the starting end, two on rows and one at singleton slots. For a one-vertex component only one slot can contribute. Keeping the longest low prefix for a fixed segment changes no cubic avoidance test.

For the first peak test take the largest prefix at each entry. For the second, start with a bit for each cubic vertex whose sole high neighbor is \(i\). For each eligible prefix and suffix of total order at least five, intersect the remaining bits with the set of cubics used by that prefix. A prefix without cubics clears all bits. A bit left at the end means no path avoided that cubic and \(j\) simultaneously. Reject on any such bit. If there are no other peaks, that particular requirement is empty.

### Counts and exclusion of the last three cases

After both tests apply `passes` from the lower-bound program. It tests insertions between retained vertices and then from one restored low vertex to retained vertices, requiring a possible partner for every slot holder. Other omitted lows still have degree two and can contribute only an initial segment, accounted for by their available prefix lengths. Different tests may use incompatible partners, which is safe for rejection. The counts below include possible repetitions. The verifier checks both the totals and the exact list of residual assignments.

| High vertices | Profiles | Assignments | After both tests | After `passes` |
|---:|---:|---:|---:|---:|
|1|8|0|0|0|
|2|143|0|0|0|
|3|771|1698|176|3|
|4|1091|41487|73|0|
|5|425|1551|13|0|
|6|90|72|27|0|
|7|17|0|0|0|
|8–9|0|0|0|0|
|Total|2545|44808|289|3|

Three assignments survive. Three independent degree-four vertices A, B, C have twelve cubic neighbors in total. In the following lists each word gives the unique high neighbor along one cubic path.

* A, A, ABC, BBC, ACCB
* A, B, AAC, BBC, ACCB
* A, B, ABC, BAC, ACCB

There are five independent degree-two vertices. Each joins two distinct cubic slot holders. Each isolated cubic supplies two slots and each nontrivial path supplies one at each end. **The six slots on the two isolated cubics and the four-vertex path cannot be paired among themselves.** Indeed, let a low vertex \(t\) use two such slots.

* If it joins the isolated cubics, insert an edge from \(t\) to A. The vertices of degree three now form components of order at most four. An increasing path can use at most one low vertex, at most four vertices of degree three and at most one high vertex, since the high vertices remain independent.
* Otherwise let \(z\) be an end of the four-vertex path adjacent to \(t\), and \(y\) its neighbor along that path. Insert \(ty\). The vertices of degree at least four induce just the single edge from \(y\) to its high neighbor, together with isolated vertices. If \(t\) also sees an isolated cubic, then removing \(y\) from the cubic level and adding \(t\) leaves components of order at most three on that level. If \(t\) joins the two path ends, the four vertices of degree three on the broken cycle have **no** neighbor of degree two, and every other component of degree-three vertices has order at most three. In either case an increasing path has at most four vertices before reaching degree four, and at most two from then on.

Neither insertion succeeds, a contradiction. There are only four other slots, on the two three-vertex paths, so the six slots cannot all be paired. This argument uses no particular choice of high letters. It excludes all survivors, proving the lower bound of 30.

## Additional check at order 19

The last line of [lower.txt](lower.txt) concerns readiness and is independent of the minimum calculation. At \((n,e)=(19,27)\), three or more high peaks force every low and cubic vertex to be ready unless a cubic sees every high peak. Thus the extra check can retain just \(P\le2\) or a cubic vertex with at least \(P\) high neighbors. Four partial assignments pass. Each has three independent degree-four vertices, three rows and one isolated cubic vertex adjacent to all three high vertices. This isolated cubic is ready too. At least two high peaks end paths of order six by the peak test. No such path can use the isolated cubic, whose only neighbors are high and mutually nonadjacent. After raising its label it can be appended to such a path.

## Reproduction

Run these commands in this directory with Python 3 and a C11 compiler available as `cc` (Clang or GCC). The first enumeration compiles in a temporary directory.

    python3 -B certify.py
    python3 -B first.py
    python3 -B lower.py
    python3 -B twenty.py
