# Small upper witnesses for degree-monotone paths of order eight

For Žarko Ranđelović's [Problem 15](https://arxiv.org/pdf/2612.26514#page=12), use finite simple graphs and simple paths. A graph is saturated here if it has no path on eight vertices with nondecreasing degrees, but inserting any missing edge produces one, recomputing degrees. Reversing paths covers nonincreasing degrees. Write \(h(n,8)\) for the minimum size. A vertex is **ready** if raising just its label by one with edges fixed gives an eight-path anywhere or a seven-path ending at that vertex.

## Upper bounds

These constructions attain the benchmark at orders 26, 29, 31 and 33, and use one additional edge at the other eight orders treated here. Each row below gives \(h(n,8)\le m\). The column \(m-C\) compares the size to \(C=\lceil1025n/718\rceil\). This is a benchmark here. The lower bound in the [cutoff proof](../CUTOFF.md) begins at 34. At 24 a [second construction](FOUR_SMALL.md) saves one edge. The [combined table](TABLE.md) proves optimality of the remaining sizes. Orders 21 and 28 already have ready examples at 30 and 40 edges respectively in the [finite estimates](../PROOF.md) and are omitted.

Use the cyclic rows of those estimates, the extra paths and cycles of the cutoff proof, and the [ten-cycle](../TEN.md) with changed assignments. Each letter names a distinct hub, shared across its occurrences in one construction. An empty cell adds nothing.

* Each row word gives a new six-vertex path. Join its four internal vertices in order to the four indicated hubs. Join the first vertex of each path to the last vertex of the next one cyclically.
* Each extra word gives a separate cycle, or a path when prefixed by a slash. After removing the slash, use one new vertex per character and join it to that hub unless the character is a dash. **Both ends of an extra path count as vertices**, with the same attachment rule as internal positions.
* In the last column a pair denotes a hub edge. The entry +d at order 23 joins **both ends** of the extra path to hub d in addition to their printed attachments to c. There are no other edges.

| n | m | m-C | Rows | Extras | Added edges |
|---:|---:|---:|---|---|---|
|20|30|1||/aaDDEb-Eb-aDaEbb|DE|
|22|33|1||-Daba-Eabb-aDDEb-E|DE|
|23|34|1|acdb acdb|/caabb-c|+d|
|24|36|1||-adccb-bdaad-cdbba-c||
|25|37|1||-acddb-a-cbaad-b-cbdc||
|26|38|0|acdb acdb|-cabad-cbd||
|27|40|1||/aaDbEc-c-aDEb-c-cEaDbb|DE|
|29|42|0|aDEc bbDa cEcb|/DabcaE|DE|
|30|44|1|aDEb aDEb|-Dacc-cEabb-c|DE|
|31|45|0|aDEc bbDa cEcb|-Dab-caE|DE|
|32|47|1|acdb acdb|-cabae-edbcd-ee||
|33|48|0|aBCc bBCa cBCb|-BabcC-abc||

In particular, at 23 the seven extra vertices have degrees \(3,3,3,3,3,2,3\). At 27 the two end vertices of the extra path each have degree two, and the four dashes account for the other four vertices of degree two. At 20 the two ends and two dashes likewise give four vertices of degree two. The two five-cubic segments flank a two-cubic segment.

## Finite proof

Run `python3 -IBO construct.py` and `python3 -IBO construct_verify.py` in this directory. The former constructs the graphs and enumerates paths from every possible start, extending to each unused neighbor with label at least the current label until a certificate is found or the search is exhausted. The latter reads the printed tables directly, builds an edge set independently and searches backwards. For a fixed label vector let the first layer consist of \((v,\{v\})\) for every \(v\). From \((v,S)\) add \((u,S\cup\{u\})\) to the next layer for each neighbor \(u\notin S\) with label at most that of \(v\). These are exactly the first vertices and vertex sets of nondecreasing paths of the corresponding order, by induction deleting the first vertex. For a seven-path ending at a specified vertex, initialize with only that vertex. The recurrence is the reverse of the path test in the ten-cycle construction.

Both checks find original maximum order seven. Each insertion test adds one missing edge to the original graph, computes all labels from the new adjacency and requires a nonempty eighth layer or an explicit successful traversal to depth eight. Each readiness test uses the original graph and raises just one label. The following counts give degrees, successful insertions and ready vertices separately. All 3,782 nonedges and all 322 vertices pass.

| n | degree 2 | degree 3 | degree 4 | Insertions | Ready |
|---:|---:|---:|---:|---:|---:|
|20|4|12|4|160|20|
|22|4|14|4|198|22|
|23|5|14|4|219|23|
|24|4|16|4|240|24|
|25|5|16|4|263|25|
|26|6|16|4|287|26|
|27|6|16|5|311|27|
|29|8|16|5|364|29|
|30|7|18|5|391|30|
|31|8|18|5|420|31|
|32|7|20|5|449|32|
|33|8|20|5|480|33|

These graphs can also be used in disjoint unions of ready saturated graphs. For an insertion across components use the smaller original degree endpoint, breaking ties arbitrarily. Its single-raise certificate survives in that component, and if it ends there with seven vertices the new edge extends it.

## A restriction at order 20

The 30-edge example uses the hub edge DE. The following argument explains why at least one hub edge is needed under the other structural hypotheses of this example. Suppose there are four independent hubs of degree four, all remaining degrees are two or three, the degree-two vertices are independent, and every cubic vertex touches a hub. No saturated graph of this form has order 20 and size 30.

Indeed the degree sum gives twelve cubics and four degree-two vertices. Each of the latter misses a hub, and is ready by insertion to that hub. The raised hub must be last, and if the inserted edge is unused its raise can be undone. Every cubic component is a path or cycle. If a degree-two vertex \(x\) is raised to three, a nondecreasing path ending there can have at most one other degree-two vertex and one segment of cubics beforehand. Any new eight-path must meet \(x\), can use at most one other low vertex and one hub, and uses cubics only from components incident with \(x\). Thus the sum of the sizes of cubic components at its two neighbors, counting a hub as zero and allowing repetitions, is at least five. Summed over the four lows this requires at least twenty. A cubic component of order \(t\) contributes at most \(2t\), since it has at most two incidences available for lows. A component of order six or more cannot have a low neighbor, since traversing six cubics from a low and appending a hub would give eight. Such a component would leave at most six other cubics and a sum of at most twelve. So all components have order at most five.

At least three hubs need original seven-paths ending there. Indeed inserting an edge between any two hubs only permits a new path using that edge last. Such a seven-path needs a low and five cubics before the hub. A five-cubic component can supply at most two distinct hubs. If both ends touch lows there is just one available hub edge per end, and with only one low entrance only the far end can supply the path. Thus two disjoint five-cubic paths are necessary.

Insert the edge between their middle vertices. After their labels rise to four, the remaining cubic components have size at most two. The four original hubs were independent, and each new degree-four vertex has only one original hub neighbor. Hence a simple path in the degree-four subgraph has at most four vertices. It can be preceded by at most one low and two cubics, giving at most seven, a contradiction. This does not exclude other degree patterns, adjacent hubs or paired lows at order 20.
