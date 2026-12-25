# Directed gossip for prescribed pairs

## 1. Question and answer

In [Morawietz, §5, p. 16](https://arxiv.org/pdf/2612.31750v1#page=16), the network is fixed. Each arc gets one time, and a directed path is temporal if its times increase strictly. A labeling must connect every ordered pair in a specified request digraph. Other pairs may also be connected. The terminal version requests all ordered pairs in a subset $T$ of the vertices.

We give a static characterization by a packing of directed out-forests. The colors indexing these forests are sets of requested sources. At any vertex the colors sent out form a chain under inclusion. The roots of one forest can be supplied by several smaller forests. Sections 2–3 prove the characterization. Section 4 shows that gathering and broadcasting at a single vertex works for two terminals and can fail for every terminal count from three onwards. Section 5 gives a second description by a bounded number of arc-disjoint paths.

Let $D=(V,A)$ be a finite directed multigraph. Parallel arcs have distinct identities. Let $R$ be a relation on $V$, and let $X$ be the set of first coordinates of its pairs. Write $uv$ for an arc from $u$ to $v$, distinguishing copies where needed. Paths of length zero are allowed. Our proof also works if loops are present, counting a loop as a directed cycle of length one.

## 2. The forest criterion

Use any subset of the arcs. Assign each used arc $e$ a color $C(e)$, a nonempty subset of $X$. For nonempty $S\subseteq X$, call $v$ a **seed for $S$** if for every $i\in S$ one has

$$
i=v \quad\text{or}\quad
\text{some used arc }e\text{ entering }v\text{ satisfies } i\in C(e)\subsetneq S.
$$

**Theorem 1.** The requests can be met if and only if the used arcs and colors can be chosen with these properties.

1. For each color $S$, the arcs of that color form an out-forest. Every root of a component containing an arc is a seed for $S$. No arc of this color enters a seed for $S$.
2. The colors of the used arcs leaving any one vertex are linearly ordered by inclusion.
3. For every $(i,z)\in R$, either $i=z$ or an arc entering $z$ has a color containing $i$.

An out-forest here has indegree at most one at each vertex and no directed cycle. Isolated vertices impose no root condition. The forests are arc-disjoint, and different forests may meet at arbitrary vertices. This is a finite condition on ordinary subgraphs of $D$. It involves neither an order of calls nor a numerical time assignment. In particular, if there are $s$ requested sources, at most $2^s-1$ out-forests are needed, irrespective of the size of the network. All arcs of any one forest can be scheduled consecutively.

**From forests to times.** Each vertex initially knows its own message. In a call, the sender transmits everything known strictly before its time. Messages may be retained indefinitely. A vertex knows message $i$ before $t$ exactly when there is a temporal path from $i$ to that vertex using times below $t$. Indeed, tracing transmissions gives a strictly increasing walk, and closed subwalks can be removed. The converse follows along a path.

Process the colors in increasing order of cardinality. In each layer process arcs by increasing depth of their tails, where a root has depth zero. Ties can be broken arbitrarily. At a root the seed condition supplies all required messages by strictly smaller layers. At any other sender its incoming forest arc has already brought all messages of that layer. Thus every arc transmits at least its assigned color. Condition 3 proves the claim. Assign times also to unused arcs, for instance after all the others. This direction does not need condition 2.

In fact this argument needs only the following relaxation of condition 1.

> For each arc with color $S$, its tail can be reached from a seed for $S$ along arcs of color $S$.

Take depth to be minimum distance from any such seed. A non-seed sender has an incoming arc from a sender one level closer. The same scheduling argument applies. The extra conditions in Theorem 1 give a normal form for witnesses.

## 3. Extracting forests

**From times to colors.** Start with a feasible labeling. Color each arc by the set of messages from $X$ known to its sender strictly before its time. Ignore arcs with empty color. Condition 2 follows from retention and condition 3 from the last transmission of each message.

To verify the relaxation, consider the nonempty knowledge set $S$ just before a call at $v$. Every earlier call into $v$ carried a subset of $S$. If all these subsets are proper, then $v$ is a seed. Otherwise follow a call carrying exactly $S$ back to its sender. The same argument applies there, at a strictly earlier time. This terminates at a seed. Reading the calls forward now supplies the required route. This reasoning allows equal times on different arcs.

**Pruning.** For every $S$ form the digraph of its arcs and use the distances from its seeds, computed before deleting anything. For each reachable non-seed keep one incoming arc from a vertex one step closer. Delete all other arcs of color $S$. These choices can be made independently in every layer. Every original head as well as every original tail was reachable. The retained arcs give out-forests because each head has one parent and distance strictly increases.

One issue needs proof. An incoming arc deleted in a small layer might have been used to justify a seed in a larger layer. We claim that whenever $v$ was reachable from a seed in layer $S$ and $i\in S$, either $v=i$ or some **retained** incoming arc at $v$ carries $i$ in a color contained in $S$.

Induct on $|S|$. A non-seed kept a parent of color $S$. At an original seed, if $v\ne i$ then an original incoming arc carrying $i$ had color $U\subsetneq S$. Its head $v$ was reachable in layer $U$, so induction supplies the retained arc. This proves the claim, including the singleton case, where a seed can supply the only message itself.

Applying the claim to the original smaller incoming arcs shows that every original seed remains a seed. Deleting arcs creates no new seeds. It also follows that every required delivery survives. Outgoing chains remain chains. This proves Theorem 1.

In particular, for a terminal set one takes $R=T\times T$. With all vertices required, [Morawietz, Theorem 1.1](https://arxiv.org/pdf/2612.31750v1#page=2) gives the much more specific structure of two branchings. We next test that direct extension to a terminal set.

## 4. The precise two-terminal threshold for one pivot

Call $r$ a **pivot** for $T$ if there are disjoint sets of arcs $I,O$ such that all terminals can reach $r$ in $I$ and $r$ can reach all terminals in $O$. The root may be anywhere. Taking shortest-path trees towards and away from $r$ shows the equivalence with an arc-disjoint in-tree and out-tree each containing $T$. Extra vertices in these trees need not coincide.

**Theorem 2.** A pivot suffices. For $T=\{a,b\}$ it is necessary, even if $a=b$. For each $k\ge3$ there is a finite oriented graph with $k$ terminals which can meet all terminal requests without admitting any pivot.

**Sufficiency.** First use $I$ in decreasing order of distance of the tail to $r$ in $I$, omitting unreachable tails. Along a shortest path to $r$ that distance drops at each step. Next use $O$ in increasing order of distance of the head from $r$ in $O$, omitting unreachable heads. These phases gather and broadcast, respectively. Give all remaining arcs arbitrary times. Concatenation gives temporal walks and hence paths.

**Two terminals.** Choose temporal paths from $a$ to $b$ and from $b$ to $a$. If they are arc-disjoint, take $a$ as pivot. Otherwise choose a common arc $e$ and take its tail as pivot. Both prefixes ending there use times strictly less than the time of $e$. Both suffixes beginning with $e$ use only times at least that of $e$. This gives the disjoint sets required. With no terminals the request condition is vacuous, and an arbitrary vertex is a pivot when one exists.

**Counterexamples.** Make a terminal $t_i$ and a gate $d_i$ for each index $i\in\{1,\ldots,k\}$. Make vertices $x_p,y_p$ for each unordered pair of indices $p$. The following are all the arcs, with the indicated times.

| Time | Arc | Condition |
| --- | --- | --- |
| 1 | $t_i\to x_p$ | $i\in p$ |
| 2 | $x_p\to y_p$ | every pair $p$ |
| 3 | $y_p\to d_i$ | $i\in p$ |
| 4 | $d_i\to t_i$ | every $i$ |

There are $2k+2\binom{k}{2}$ vertices and $k+5\binom{k}{2}$ arcs. Using $p=\{i,j\}$ gives a temporal path from $t_i$ to $t_j$ whenever $i\ne j$.

Suppose we have $r,I,O$. For each $t_j\ne r$, the unique arc $d_j\to t_j$ entering $t_j$ is forced into $O$. Thus no gathering path can enter a terminal other than the pivot.

If $r=x_p$ or $r=y_p$, take a terminal indexed outside $p$. Its gathering path would have to enter one of the terminals indexed by $p$ before reaching $r$. This is impossible.

Otherwise $r=t_i$ or $r=d_i$. For every $j\ne i$, a gathering path from $t_j$ must reach $d_i$ before it can visit any further terminal. Its first pair must then contain both $j$ and $i$. Thus $I$ contains the middle arc $x_p\to y_p$ for every $p$ containing $i$. From either possible root the broadcast can go no farther than $t_i,d_i$ and the $x_p$ with $i\in p$. This contradicts the required reachability in $O$.

This example uses the whole graph as a fixed network. Only the designated terminals need to learn one another's messages.

## 5. A path description bounded by the number of requests

This section is a written supplement. Delete self-requests and duplicate requests, and let $r$ denote the remaining number. If $r=0$, the empty sequence suffices.

**Theorem 3.** For $r\ge1$, a feasible labeling exists if and only if there is a sequence of at most $r(3r-1)/2$ pairwise arc-disjoint, nonempty ordinary directed paths such that each request can be fulfilled by concatenating at most $2r-1$ whole paths from an increasing subsequence. Endpoints must match, but different paths may share vertices.

The paths in the sequence will be called segments. Their lengths in the network are unrestricted. The theorem gives finitely many patterns for each fixed request count. One can specify the endpoint identifications and the subsequences, and ask for a realization in the network by arc-disjoint paths. We make no assertion about efficient recognition.

**Proof.** Given such a sequence, assign successive times along each segment in order, finishing one segment before starting the next. Assign arbitrary times to all remaining arcs. This works for all requests simultaneously, erasing closed subwalks if necessary.

Conversely, fix a feasible labeling. We use the consistent choice of shortest paths familiar from [Coppersmith and Elkin's work on distance preservers](https://people.csail.mit.edu/virgi/6.890/papers/bodwinwill.pdf#page=5). Here the objects that must be shared consistently are arcs. Give them distinct powers of two as auxiliary costs. For each request take a minimum-cost strict temporal walk. It is a path by positivity, and is unique because the cost determines the set of arcs uniquely and their order is forced by their times.

When two chosen paths share two arcs, they agree from the first shared arc to the second. Indeed the two portions strictly between these arcs can be exchanged in either direction. Even if this creates a repeated vertex the result is still a strict temporal walk. A cheaper portion would contradict minimality. Equal costs force identical arc sets and order. In particular, on any one path the arcs it shares with another form a single interval, possibly empty.

Mark each arc in the union with the set of paths using it. Cut each path into maximal runs with constant mark. Along a fixed path, each of the other $r-1$ paths contributes at most two changes in membership. There are at most $2r-1$ runs. At most $r$ runs are private to that path, since the complement of a union of $r-1$ intervals has at most $r$ intervals.

The cuts agree on shared runs. If two consecutive arcs on one path have the same mark, every path in that mark uses both and must take them consecutively by consistency. Thus any run containing a given arc extends in both directions by exactly the same arcs on every user. Counting each distinct run once now gives arc-disjoint segments. Sorting them by the original time of their first arc works, because runs used by the same path have strictly increasing first times. Ties can be broken arbitrarily.

Let $P$ be the total number of private runs and $B$ the sum of the run counts over all paths. Every shared run was counted at least twice in $B$. Hence the number of distinct segments is at most

$$
P+(B-P)/2 \le \big(r^2+r(2r-1)\big)/2=r(3r-1)/2.
$$

**Size of the bounds.** A single request can need $2r-1$ segments. Use a directed spine of $2r-1$ arcs from its first to its last vertex. At each even-numbered arc add a private source with an arc to its tail and a private sink with an arc from its head. Request the spine and each private source-sink pair. Routes are forced, and a whole segment cannot straddle a change of users.

Quadratically many segments in total can also be necessary. At each cell of a $k$ by $k$ grid place a directed arc from an entry to an exit. Connect each exit to the entries immediately east and south wherever present. Add private sources and sinks to request each entire row from west to east and each entire column from north to south, with one incoming and one outgoing boundary arc per route. The graph is acyclic and the $2k$ routes are forced by monotonicity of the coordinates. Every cell arc is shared between a different row and column. Every intervening or boundary arc is private. Consecutive arcs on each route have different users, forcing $k^2+2k(k+1)$ segments.

## 6. Scope and related results

Morawietz proves the two-branching theorem for complete demand and supplies the one-way gossip interpretation. The forest test here addresses coverage of a prescribed relation in a fixed directed network. The forest witness on its own does not exhibit the two branchings of the complete case. The pivot examples answer the direct one-root extension. [Bellitto et al.](https://doi.org/10.4230/LIPIcs.SAND.2026.15) study sparse designs with connectivity requirements when the network itself can be chosen. The exact reachability condition discussed in [Morawietz, §5](https://arxiv.org/pdf/2612.31750v1#page=16) has additional prohibitions on pairs outside the relation. We allow all such extra connections.
