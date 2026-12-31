# A reduction to repeatable graphs

Žarko Ranđelović asks for existence and the value of the limit in [Problem 15, §5, p. 12](https://arxiv.org/pdf/2612.26514#page=12) of *On the saturation number for degree-monotone paths*. For a fixed integer \(k\), write \(q=k-1\). Paths are simple, their order counts vertices, and increasing means nondecreasing in the ambient vertex degrees. A saturated graph has no increasing path of order \(k\), but adding any missing edge creates one, using the new degrees.

**Claim.** For every fixed \(k\ge7\), the limit exists and equals the infimum of the densities \(e(J)/|J|\) of the connected ready saturated graphs \(J\) defined below. The [values for all orders](README.md) follow by matching finite lower bounds with repeatable constructions. Together with the smaller cases this proves existence for all fixed \(k\ge2\).

For \(k=2,3,4,5,6\) the limits are respectively \(0,1/2,1,7/6,5/4\). The empty graph works for \(k=2\). For \(k=3\) at most one vertex can be isolated, and for \(k=4\) the lower bound \(h(n,4)\ge n\) for \(n\ge3\) is due to Caro, Lauri and Zarb as recalled in [Ranđelović, p. 1](https://arxiv.org/pdf/2612.26514#page=1). For these two cases packing cliques of order \(q\) with bounded padding as below gives matching upper limits. For the next two values see [Davoodi, Theorem 1.1](https://arxiv.org/pdf/2612.23384v1#page=2) and [Ranđelović, Corollary 2 and Theorem 3](https://arxiv.org/pdf/2612.26514v1#page=2).

For \(k\ge7\) we obtain a further conclusion. If saturated \(G_m\) have density tending to this limit, then for some integers \(T_m\) a disjoint union of \(T_m\) copies can be made ready and saturated by adding or deleting \(o(T_m m)\) vertices and edges, counting all changed incidences. The construction may link the copies.

More quantitatively, given \(\varepsilon>0\) the proof gives a finite explicit degree bound \(D_*(k,\varepsilon)\) within which the infimum is at most the limit plus \(\varepsilon\). No bound on the order of such a block is asserted.

The idea is to keep a bounded-degree middle part with the original degree labels. A thin lower boundary is replaced by paths supplying exactly the lost prefixes. The upper part may have linearly many incoming edges. They can be grouped into pieces with negligible overhead that supply the lost suffixes. To make the remaining unready vertices ready, one incidence per vertex at a common maximum is redirected. This last operation can add linearly many vertices, so its edge cost per added vertex matters.

## Starting facts

Raise just the label of a vertex \(x\) by one, with no change to the edges. Call it ready if the resulting labels give either an increasing path of order \(q\) ending at \(x\), or one of order \(k\) anywhere. A graph is ready if all vertices are. [Davoodi, Lemma 5.1, pp. 6–7](https://arxiv.org/pdf/2612.23384v1#page=6) uses the endpoint condition for blocks of maximum degree at most \(q-1\). The second alternative lets the path occur anywhere in the block. The packing argument below allows different blocks and places no cap on their degrees.

A disjoint union of ready saturated graphs is ready and saturated. For an insertion between components take the certificate at the endpoint of smaller original degree, breaking a tie arbitrarily. An ending path extends across the new edge. The cliques of order \(q\) and the graphs obtained from a clique of order \(q+1\) by deleting one edge are ready and saturated. In the latter, the two smaller labels cannot both begin an increasing Hamilton path, while raising just one makes such a path possible. The other vertices end paths of order \(q\) in a clique. Thus for the infimum \(c\) in the claim,
\[
 \limsup h(n,k)/n\le c.
\]
Indeed, for any fixed repeatable block use the two coprime orders to fix one padding graph per residue modulo its order, then fill with copies. Components of a ready saturated graph are themselves ready and saturated.

A peak has no strictly higher neighbor. Every peak of degree strictly above an unready vertex's degree must be adjacent to that vertex. Otherwise insert the edge. The raised peak can only be last, and if the new edge is unused one can undo its label increase. Either outcome certifies readiness. Also any two unready vertices of maximum degree must be adjacent. After the insertion no old increasing step is enabled and one endpoint must supply a prefix of order \(q\). In particular, for bounded maximum degree the number of unready vertices is bounded. For a related transfer of an insertion witness at \(k=6\), see [Zixuan He, §1.4](https://worldresearchstate.com/research/papers/WRS-P012020/v/1/).

We use the lower bound \(e(G)\ge 4|G|/3-O(1)\) for \(q\ge6\) from the accompanying [component and density bounds](bounds/PROOF.md). A derivation is included below for completeness. We use the elementary structure from [Davoodi, Lemmas 2.1 and 2.2, pp. 2–3](https://arxiv.org/pdf/2612.23384#page=3) for order greater than \(q\). There are no isolates, at most one leaf, with neighbor of degree at least four, and the degree-two vertices induce isolated vertices and disjoint edges. Call the latter pairs.

### A failure of direct identification

Even identification of a single maximum of a ready graph with its counterpart need not preserve saturation. Use four cycles of length \(q-1\) and a separate hub adjacent to the four vertices in each column, as in [Davoodi, §5.3](https://arxiv.org/pdf/2612.23384#page=8). Degrees are three and four. Every hub ends an increasing path of order \(q\). Raising a cycle vertex permits a whole different cycle, its hub in the appropriate column and the raised vertex. Choose the other row to avoid a second cycle endpoint. A second hub endpoint cannot be the hub used, as that hub is adjacent to the raised vertex. Two hub endpoints use a whole cycle followed by the two hubs. Thus the graph is ready and saturated.

Identify one hub in two copies, making it degree eight. Take a cycle vertex \(x\) incident to this hub and a different hub \(y\) in the other copy. Inserting \(xy\) enables no new step along old edges. The new edge must be last, yet a prefix ending at \(x\) can use only its own cycle, of order \(q-1\). This misses the required order by one.

### Counting bounds for the activation costs

First, when there is an unready vertex of degree two, we have
\[
                  e(G)\ge 7|G|/5-O(1).                         \tag{1}
\]
Indeed there are at most two peaks of degree at least three. Write \(N\) for the number of cubic vertices, \(H\) for the number of vertices of degree at least four, \(A=\sum_{d(v)\ge4}(d(v)-4)\), and \(B\) for the number of edges between the latter vertices. Each high nonpeak has an edge to a strictly higher vertex, giving \(B\ge H-2\). Similarly \(N\le4H+A-2B+2\).

At most two ends of pairs have a neighbor of degree at least four. For such an end \(x\), the increase to three enables no new step on old edges. Inserting an edge to any nonadjacent peak of degree at least three would give at most the mate, \(x\), and the peak. Thus its high neighbor is the sole such peak. Two nonadjacent such ends cannot saturate their missing edge, since they have only their mates and that common peak as old neighbors, giving order at most four.

Count each end of a pair once at its outside neighbor and each isolated degree-two vertex with half weight at each neighbor. The weight at cubic vertices is at most \(N+O(1)\). Apart from the at most two cubic peaks, a cubic vertex has a higher neighbor. If it has a cubic neighbor too, there is at most one remaining slot. Otherwise it cannot have a paired neighbor \(x\). Inserting from \(x\) to a maximum forces a path ending in \(x\) followed by that maximum, with at most two degree-two vertices and the cubic vertex preceding \(x\). At high vertices the weight is at most \((4H+A-2B-N)/2+O(1)\). Thus, writing \(s=e(G)-|G|\),
\[
 |G|\le 3N/2+3H+A/2-B+O(1),\qquad
 2s=N+2H+A+O(1).
\]
Consequently \(3s-|G|\ge A+B-O(1)\), while \(s\le3H+A-B+O(1)\le 2B+A+O(1)\). These imply (1).

For clarity, the bound on paired ends with a high neighbor used above does not need the existence of a specified unready vertex. Nor does the weight bound of one at any cubic nonpeak.

**General bound.** Here is the argument for \(4/3\) with no assumption on unready vertices. Keep \(N,H,A\) as above. Let \(C\) be the graph induced by cubic vertices, \(L\) its vertices that are peaks in \(G\), and \(E\) the other cubic vertices. Write \(L_j\) for members of \(L\) having \(j\) neighbors of degree two, and \(F\) for members of \(E\) with two cubic neighbors.

For nonadjacent cubic peaks at least one ends an original increasing path of order \(q\) avoiding the other. Indeed raising both enables no step along an old edge, and the added edge must be last. Thus peaks without such an order-\(q\) path to themselves, called deficient, form a clique of size at most four. A path of order \(q\) ending at a cubic peak must contain all its cubic neighbors, since an omitted one could be appended. Consequently a nondeficient cubic peak cannot have a cubic neighbor whose only cubic neighbor is that peak. Such a neighbor would have to be penultimate with at most two lower predecessors. Also \(L_3\) consists of deficient vertices, since an increasing path ending there has order at most three.

Apart from a bounded number of exceptions, no vertex \(v\in L_2\) has a paired neighbor. Exclude deficient vertices and their neighbors. From the leaf \(v\) of \(C\) follow the chain through \(E\), whose members have at most two cubic neighbors. A peak reached immediately would be deficient by the preceding paragraph. If the chain first reaches another peak \(w\) after \(t\ge1\) intervening vertices, these intervening vertices have only their chain neighbors and one higher neighbor. A path of order \(q\) to \(v\) avoiding \(w\) must come through the intervening vertices, and likewise one to \(w\) avoiding \(v\) must include its last intervening neighbor. Either path can use at most \(t+1\) vertices, yet \(q\ge t+2\) by the chain itself. This contradicts the peak-pair condition. If no peak is reached, the entire component in \(C\) is a path of order \(r\) ending in \(E\). A paired neighbor at \(v\) would give a path of order \(r+3\) by starting with the pair and finishing at a higher neighbor of the other end. But a path to \(v\) has order at most \(r+2\), again impossible. Hence the total weight at \(L\) is at most \(|L|-|L_0|+O(1)\).

Also \(|L|\le2|F|+2|L_0|+O(1)\). A nondeficient peak in \(L_1\) or \(L_2\) touching \(E\) has a neighbor in \(F\), and each such neighbor accounts for at most two peaks. A member of \(L_2\) with its cubic neighbor in \(L\) touches a deficient peak. For \(v\in L_1\) with its two cubic neighbors \(a,b\) in \(L\), they must be adjacent. Otherwise a path of order \(q\) to either avoiding the other must have \(v\) penultimate with at most two lower predecessors. In the triangle \(v,a,b\), both \(a,b\) must be in \(L_0\) outside the bounded exceptional neighborhood. If \(a\) has no third cubic neighbor, a path of order \(q\) to \(b\) must include both \(a,v\), which attach to the rest of \(C\) only at \(b\). Its order is at most five. The same applies with \(a,b\) exchanged. Each member of \(L_0\) in such a triangle has a neighbor in \(L_0\), so at most two neighbors of the kind \(v\). Counting the two incidences at each \(v\) proves the estimate.

The weight at \(E\) is at most \(|E|-|F|\), and at high vertices it is at most \((4H+A-|E|)/2+O(1)\), since each member of \(E\) has a higher neighbor. Adding gives
\[
 |G|\le 3N/2+3H+A/2+|L|/2-|L_0|-|F|+O(1)
       \le 3(e(G)-|G|)+O(1).
\]
This proves the required general bound.

## Replacement pieces

All constructions below use as many identical copies of the retained part of a finite graph as needed. Requirements for groups of a fixed size can be met by taking a common multiple. In particular, group copies of the *same* missing incidence at a time. This avoids repeated edges even if a vertex needs several new neighbors. Auxiliary constructions can be duplicated as a whole before the last groups are filled.

### A peak for a vertex of degree d at least three

For \(d\ge3\) use pairs of disjoint cycles of length \(q-1\). Give corresponding vertices of the two cycles a common new neighbor, and give each cycle vertex \(d-3\) further private new neighbors. Call all these neighbors tops. Fill the remaining slots of each top with edges to outside vertices of degree \(d\), so each top has degree \(d+1\). The cycle vertices now have degree \(d\). There is no increasing path into a cycle from outside the piece. Every top can end a path of order \(q\) coming from an entire cycle.

A raised cycle vertex gives order \(k\) by coming through the other cycle and the common top. Its common top cannot be the other endpoint of an insertion. If that other endpoint is in the other cycle, traverse the first cycle ending at the raised vertex, then take the new edge and append a top at the second endpoint. This works also when the designated cycles have other neighbors outside. A raised outside vertex attached to a top gives order \(k\) via a full cycle, that top and the raised vertex. The cycle-vertex case already handles interference in this path, and the top is adjacent to the outside vertex.

Per cycle vertex the number of new vertices is \(d-3/2\) and the number of new edges, **excluding the replacement edges to the outside**, is \(d-1\). Their ratio is at most \(4/3\).

Use the case \(d=3\) also to fill unused slots at auxiliary cubic vertices. Each such vertex has at least one support. Its raise is handled internally for every nonedge, subject only to the cycle case already checked. A **feeder of length** \(p\in[1,q-1]\) consists of a path of \(p\) cubic vertices with one end attached to a specified vertex of degree at least four. Fill all free slots with these supports. Each vertex has at least one free slot before filling. The feeder supplies exactly \(p\) vertices before its attachment. A path turning to a support has at most \(p+1\le q\) vertices.

### Ending a path with a prescribed number of high vertices

Fix a cutoff \(D\ge 5\). Suppose a retained vertex of degree less than \(D\) needs an outgoing edge that can supply \(s\in[1,q-1]\) further vertices. Choose \(M>D+q\). For \(s=1\), use independent vertices of degree \(M\), each taking \(M-1\) such edges and one feeder of length \(q-1\). For \(s\ge2\) put \(r=s-1\). Take a clique of \(r\) vertices, each with its own feeder of length \(q-r\), and \(M-r+1\) independent entry vertices adjacent to the whole clique. Each entry takes \(M-r\) of the required edges. Entries have degree \(M\) and clique vertices degree \(M+1\).

Each input can take exactly \(s\) further vertices. This remains possible after raising any one clique vertex, by taking it last. For \(s=1\) the same holds upon raising the single terminal. Every single terminal and every clique vertex ends a path of order \(q\) via its feeder or a feeder followed by the clique. When just that vertex is raised, start the clique at a different vertex if \(r>1\). Raising an entry gives order \(k\) via a feeder, the whole clique and the entry. All clique vertices of this piece are adjacent to the entry, and feeder raises have already been handled. The total additional edges and vertices, excluding input edges but including feeders and their supports, are \(O_k(1/M)\) per input for \(M\ge2q\).

### Activating an isolated degree-two vertex

Use this piece for outside vertices \(x\) of degree two whose other neighbor has degree at least three. Take five disjoint cycles of length \(t=q-3\), viewed as rows. Give the five vertices in each column one common hub. Each row vertex \(v\) gets a private neighbor \(u\) incident with two outside vertices \(x\). Thus the degrees at \(u,v,\) and the hub are \(3,4,5\). With the original labels an input gives at most \(1+1+t+1=q\) vertices including \(x\), because nothing can precede \(x\). Per \(5t\) positions this costs \(11t\) new vertices and \(15t\) edges excluding input edges. The ratio \(15/11\) is smaller than \(7/5\).

A hub ends an increasing path of order \(q\) via an input, its \(u\), and a whole row. A raised row vertex gives order \(k\) by using a different row ending at its column, that hub and the raised vertex. Choose the row to avoid the other endpoint, including its assigned row if it is an input. Its hub is adjacent to it. A raised \(u\) ends a path of order \(q\) via an input, another cubic vertex, the entire row ending at its own neighbor, and \(u\). When the other endpoint has degree at least three, append it, except that row vertices were already handled. There are two choices of starting row vertex, so a second cubic endpoint can be avoided. The cases involving a degree-two endpoint are checked below.

## Cutting the graph

Take a sufficiently large saturated graph \(G\) with \(m\) vertices and \(e(G)=h(m,k)\). By using the two coprime padding orders we have \(2e(G)\le qm\). Fix \(0<\rho\le1/(4q)\). We will choose an integer cutoff \(D\) between \(\lceil1/\rho\rceil\) and a finite bound \(B_*=B_*(q,\rho)\).

Put vertices of degree greater than \(D\) in \(U\). In the rest remove the vertices of degree exactly \(D\) and their entire downward closure, namely every vertex with an increasing path to such a vertex. Use the same downward closure for the additional bounded sets described shortly. Denote the lower removed set by \(W\) and the remaining vertices by \(R\). Then
\[
 d(v)\le D-1\ (v\in R),\qquad d(u)\ge D+1\ (u\in U),\qquad
 vw\in E,\ v\in R,\ w\in W\ \Longrightarrow\ d(w)<d(v).           \tag{2}
\]
Concatenating increasing paths and erasing repetitions proves closure, including all ties.

**Finite cutoff lemma.** For integers \(h,L\ge1\) and \(0<\eta<1\), there is a finitely supported probability law on integers at least \(L\) with this property. For any finite rooted tree of positive integer labels nondecreasing away from the root, with at most \(h\) vertices per root-to-leaf path and each vertex having at most its label many children, the chance that a draw is a label in the tree is at most \(\eta\).

For \(h=1\), use the uniform law on \(\lceil1/\eta\rceil\) consecutive integers starting at \(L\). For the induction take \(b=\lceil2/\eta\rceil\) successive blocks, mixing their laws with equal probabilities. Set \(a_0=L-1\). In block \(i\) use the law at depth \(h-1\), lower bound \(a_{i-1}+1\), and tolerance \(\eta/(2\max(1,a_{i-1}))\). Let \(a_i\) be its largest support point. For root label \(a\), blocks with \(a_i<a\) cannot meet the tree. If no block reaches \(a\) the probability is zero. Otherwise the first block reaching \(a\) costs at most \(1/b\), and in every later block the root is missed and the union bound over at most \(a\le a_{i-1}\) children costs at most \(\eta/2\) conditionally. This proves the lemma.

Apply the lemma to trees of all increasing simple paths starting at each vertex, labelled at a path by the degree of its last vertex. Their height in vertices is at most \(q\). Use \((h,L,\eta)=(q,\lceil1/\rho\rceil,\rho)\) and let \(B_*\) be the largest support point. Weight roots by degree. Averaging over the cutoff gives a choice with degree sum in the degree-\(D\) closure at most \(2\rho e(G)\le q\rho m\). Any bounded number of additional seeds of degree at most \(D\) adds only \(O_{B_*,q}(1)\) vertices in the closure, by the path length bound within the graph of degrees at most \(D\). Consequently
\[
 w:=\sum_{v\in W}d(v)\le q\rho m+O_{B_*,q}(1),
 \qquad |U|\le 2e(G)/(D+1)\le q\rho m.                       \tag{3}
\]

**Additional seeds.** Include the leaf, if any, and its neighbor if outside \(U\). Call the case \(\Delta(G)\le D\) the bounded case. There include every unready vertex and its neighbors, a set of size \(O_{B_*}(1)\). Call \(\Delta(G)>D\) the upper case. All unready vertices in \(R\) must be adjacent to *every* maximum. Include all paired ends having a high neighbor of degree at least four, and their neighbors outside \(U\). There are at most two such ends by the proof of (1).

For a maximum-degree vertex \(z\), let \(s(z)\) be the greatest order of an increasing path starting there. Choose a maximum \(z_0\) minimizing \(s(z)\). For the upper case consider also isolated degree-two vertices \(x\) adjacent to \(z_0\) with other neighbor \(a\) of degree at least four, for which there is no increasing path of order \(q-1\) starting at either neighbor. There is at most one such vertex. Otherwise joining two of them enables no step on old edges, and a path using the new edge must begin with its two endpoints and continue with at least \(q-1\) more vertices. Include this exceptional vertex and its neighbors outside \(U\) among the seeds.

It follows that any unready degree-two vertex retained in the upper case is isolated among degree-two vertices and has neighbors \(z_0,a\) with \(d(a)\ge3\). If \(d(a)\ge4\), there is a path of order \(q-1\) starting at \(a\). Indeed all maximum vertices are adjacent to \(x\), so there are at most two, and \(s(z_0)\le2\). Every paired end adjacent to a retained cubic vertex is ready. In the bounded case this follows from the seeds. In the upper case neither its mate nor the cubic neighbor is a maximum.

## Reconstruction

Take identical copies of \(G[R]\), retaining the original degrees as the numbers of slots to fill. All attachments described next restore those degrees exactly.

**Lower inputs.** For each edge from \(w\in W\) to \(v\in R\), let \(p\) be the greatest order of an increasing path ending at \(w\). Such a path stays in \(W\), and \(1\le p\le q-1\) since it extends to \(v\). If \(d(v)\ge4\), use a feeder of length \(p\) entering \(v\). For a retained cubic vertex the lost neighbor has degree two and \(p=1\) or \(2\). No retained vertex of smaller degree has a lower input. Use these rules at cubic vertices.

* For \(p=1\), attach a fresh degree-two vertex \(b\) to \(v\). Group two copies of the same attachment and connect their \(b,b'\) to the two ends of a path of \(q-2\) cubic vertices. Fill the remaining slots of the path with cubic supports.
* For \(p=2\), if the two members of the old pair both have retained cubic neighbors, restore that pair and its outside edges unchanged. Otherwise keep the member \(b\) at \(v\) and give it a new mate \(f\). Group two copies, and attach \(f,f'\) to the two ends of a path of \(q-3\) cubic vertices. Again fill free slots with supports. The path is disjoint from the retained graph. Any input at a retained vertex of degree at least four on the other side of the old pair is treated independently by the feeder rule.

Call the retained vertices together with the restored paired ends and the kept ends \(b\) of the second rule **old vertices** of their respective copies. In particular the \(b\)'s of the first rule are new. Every kept or restored paired end was ready.

**Upper outputs.** In the upper case, at each unready retained vertex \(x\) divert its edge to \(z_0\) to the activation piece of its own degree. For degree two this is the five-row piece, and for higher degrees it is the cycle-and-top piece. All other edges from \(R\) to \(U\) are replaced by the prescribed high endings, with \(s\) the maximum increasing order starting at the original upper neighbor. This is at most \(q-1\) because the original input could be prepended. In particular, the following property holds even after increasing the labels of up to two old vertices. Every original exit into \(U\) can still supply at least its previous number of vertices after the exit. For a diverted edge with \(s(z_0)=1\), take the adjacent top or the cubic neighbor in the five-row piece. If \(s(z_0)>1\), another maximum neighbor of \(x\) has at least that capacity and its edge was not diverted. The gap in (2) keeps every undiverted exit available. In the bounded case there are no upper outputs or diversions.

All groups can be filled exactly. First take a common multiple of the numbers of inputs of the various pieces for individual incidences, in particular using distinct copies for the two sides of each paired attachment. Next duplicate the whole construction as necessary to group outstanding support slots, using the \(d=3\) cycle-and-top construction. Different slots at one vertex may be assigned to separate pieces. No support used by an auxiliary vertex needs to be shared with a diverted edge.

## Verification

**Forbidden paths.** Within the old part every old edge has its original labels. An increasing path entering \(R\) from a lower input consumes at most the original prefix available on that input. A cubic feeder has no incoming outside step, and the auxiliary paths at degree-two inputs cannot return to degree two. Each retained part can be followed only by a terminal segment. An undiverted high ending contributes at most its prescribed capacity, a diverted top contributes one vertex, and an unraised degree-two input to a five-row piece has no preceding vertex and yields at most \(q\) in total. Thus any path passing through \(R\), except for this last explicitly bounded case, is bounded by a corresponding original path. The old lower prefix, retained segment and upper suffix use disjoint sets of original vertices. Restored pairs serve as prefixes exactly as before. A path using a kept end and its new mate in the other direction enters the auxiliary path with at most two initial vertices.

Inside the auxiliary pieces the cycle-and-top paths have at most \(q\) vertices, as do the high endings entered from their feeders. At the two kinds of cubic paths joining copies, an entering prefix has at most one or two vertices respectively, followed by at most \(q-2\) or \(q-3\) cubic vertices and one top. Therefore the whole constructed graph is free of increasing paths of order \(k\).

**Transfer for old vertices.** In the original graph let \(O\) consist of \(R\) and the degree-two ends designated old, and put \(P=W\setminus O\). The reconstruction induces exactly \(G[O]\) in each copy, with all labels restored. Consider either an original insertion witness for a nonedge inside \(O\), or a single-label readiness certificate for a vertex of \(O\). Every changed label and the inserted edge, if present, are inside \(O\). The path meets a changed vertex.

The gap in (2) prevents a return from \(U\) to \(O\) or \(P\) even after the changes. Every edge between \(P\) and \(R\) is still strictly increasing towards \(R\). The only other edges between \(P\) and \(O\) are from removed mates to kept ends in the second lower rule. A step from a kept end \(b\) into its removed mate requires \(b\) to be unraised. It must be the very first step, since the only other neighbor of \(b\) is cubic. In that case absorb \(b\) itself into the initial lower prefix. This prefix consists of unchanged vertices of \(W\) and must later enter \(R\) to reach a changed vertex. It cannot enter another kept end through a removed mate since a degree-two pair has no other degree-two neighbor.

Consequently the path consists of an optional unchanged lower prefix, one nonempty segment in \(O\), and an optional suffix in \(U\). A prefix entering a kept end via its removed mate consists just of that mate, so use the fresh mate. A prefix entering \(v\in R\) through \(w\in W\) has order at most the prescribed \(p\) at that incidence. Use the final part of the corresponding feeder or the fresh degree-two input. A paired end at a retained cubic vertex would itself be in \(O\), so those pairs are already covered by the preceding rule or preserved in full.

Keep the middle segment exactly, including any new edge it uses, and take the necessary number of vertices from the replacement upper exit. The replacement prefix and suffix are disjoint from the middle and from one another. This preserves the witness order and, for an ending certificate, its original last vertex. It handles all old nonedges within one copy without assuming the endpoints were ready.

An unready old vertex of degree at least three is now activated by its top. At an unready degree-two vertex \(x\), write \(u\) for its new cubic neighbor. When \(a\) is cubic, raise \(x\) and use
\[
             a,x,u,\text{ the whole row from the neighbor of }u,
             \text{ its final hub}.
\]
This has order \(3+(q-3)+1=k\). When \(d(a)\ge4\), use \(u,x\) followed by the original \(q-1\) vertices starting at \(a\), with their upper exit replaced if necessary. That path stays in \(R\) and then \(U\), or starts in \(U\), by (2). Any diverted exit on it is at a vertex of degree at least four, so it does not return to \(u\). These are single-label certificates. They and the transferred certificates can be chosen with no old vertex from another copy. In particular a high ending shared among copies uses only new vertices after the exit. Hence for an insertion between old vertices of different copies the smaller endpoint's certificate survives and suffices.

**Insertions involving new vertices.** Here is an exhaustive check, using earlier cases first. Single raises at the new vertices use the same paths without the extra endpoint when a prefix suffices.

1. Cycle vertices of the cycle-and-top pieces, the cubic vertices filled with supports, row vertices in the five-row pieces, and the independent entries of the high endings have already been checked for all insertions. In the entry check the feeding path consists of supported cubic vertices, and all clique vertices are adjacent to the entry. The same internal activation works at an old vertex with a diverted edge to a top, since that top is adjacent and interference by a cycle vertex has been handled.
2. At a new degree-two input \(b\) in the first lower rule, start at \(b'\), follow the \(q-2\) cubic vertices, then \(b,v\). Its order is \(k\). The vertex \(v\) is adjacent to \(b\). If \(b'\) is raised as well, the same sequence still works since both ends now have label three.
3. At a fresh mate \(f\) of the second lower rule take \(b',f'\), the cubic path of order \(q-3\), then \(f\). This gives order \(q\) ending at \(f\), and any other endpoint can be appended. The only remaining interferences are \(f'\) and \(b'\). For the nonedge \(ff'\), take \(b,f,f'\), the entire cubic path starting next to \(f'\), then a support top at the far end. For \(fb'\), use the transferred readiness certificate of \(b'\) and append \(f\) if needed. The two sides came from different copies and this certificate does not use \(f\). Indeed a fresh mate is only used as an initial vertex on its own side in the transfer.
4. The remaining new vertices are the cubic vertices \(u\) of five-row pieces and peaks (tops, hubs, clique vertices and single terminals). In a pair with an old vertex of degree at most the new vertex's degree, use the old certificate. For a transferred certificate only its ending outside the old copy could encounter the new vertex. Each terminal still works when raised, a raised clique vertex goes last, and a diverted output using a cubic \(u\) or top as a single final vertex still works. For the activated degree-two case with cubic \(a\), the path uses its own \(u\), which is adjacent, then a row and a hub, which may be raised at the end. With higher \(a\), the continuation has the same robustness under a raised peak, and does not use any other five-row cubic vertex. In an ending certificate for an originally ready vertex the final vertex is old, so the new endpoint is unused and can be appended.
5. If an old vertex has larger degree, use the new vertex's own order-\(q\) prefix and append the old vertex. The only old vertices in these particular prefixes are degree-two inputs of five-row pieces, strictly smaller than the new vertex. For two remaining new vertices use the smaller one's prefix. For a cubic \(u\) the two starting choices described above avoid another \(u\), and the row-vertex case has already been checked. For a peak, its prefix contains no other remaining peak except possibly in its own clique, where the two endpoints are adjacent. In particular a hub uses a cubic vertex of degree strictly below its own.

This proves both readiness and saturation of the reconstruction.

## Density and conclusion

Let \(T\) be the number of copies of the retained part. Let \(L\) and \(F\) be the numbers of extra vertices in the degree-at-least-three and degree-two diversion pieces respectively, excluding outside vertices. Use \(M=2(B_*+q+1)\).

Here are explicit overhead bounds. In the cubic support construction the total cost is three edges per filled slot, including the slot edge, since \(2(q-1)\) slots use \(4(q-1)\) internal edges. A feeder of length \(p\) costs \(p+3(p+1)\le4q\) edges. For the degree-two attachments, two inputs use at most \(4(q-2)+3\) or \(4(q-3)+5\) edges respectively including the path supports. These too cost at most \(4q\) per input. Thus all lower inputs together cost at most \(4qw\) per copy.

Each upper input costs one edge as in the old graph. The extra cost of prescribed endings is at most \(12q/M\) per input. For a single terminal this follows from the cost of one feeder per \(M-1\) inputs. For a clique of order \(r\), put \(l=M-r+1\). There are \(l(M-r)\) inputs and at most \(rl+r(r-1)/2+4qr\) extra edges. Use \(l\ge q\), \(M-r\ge M/2\). It follows that
\[
 \begin{split}
 |J|&\ge T(m-|U|-|W|)+L+F,\\
 e(J)&\le T\bigl(e(G)+4qw+12q e(G)/M\bigr)+\tfrac43L+\tfrac{15}{11}F .
 \end{split}
\]
By the initial lower bound, \(4/3\le e(G)/m+O(1/m)\). If \(F>0\), (1) gives the same statement for \(15/11\). Every reconstructed vertex has degree at most \(M+1\). Write \(c_{M+1}\) for the infimum restricted to connected ready saturated graphs with this degree bound. By (3), \(|W|\le w\), \(1/M\le\rho\), and \(e(G)/m\le q/2\), we obtain
\[
 c\le c_{M+1}\le e(J)/|J|
 \le h(m,k)/m + \frac{11q^2\rho}{1-2q\rho}+o_{m\to\infty}(1)
 \le h(m,k)/m+22q^2\rho+o_{m\to\infty}(1).
\]
The error term is uniform for fixed \(q,\rho\), since \(D\le B_*\). Take the liminf and let \(\rho\downarrow0\). Together with packing, this proves convergence to \(c\). Taking \(\rho=\min(1/(4q),\varepsilon/(22q^2))\) gives the promised degree bound \(D_*=M+1\).

## Consequences for near minimizers

Suppose now that \(G\) ranges over any sequence of saturated graphs with \(m\to\infty\) and \(e(G)/m\to c\). The following two conclusions hold.
\[
 \#\{x:x\text{ is unready}\}=o(m),\qquad
 \lim_{b\to\infty}\limsup_{m\to\infty}
 \frac{e(G[\{v:d(v)>b\}])}{m}=0.                              \tag{4}
\]

Indeed the proof still applies since \(2e(G)\le qm\) eventually, by packing cliques of order \(q\) with bounded padding. In the edge estimate one can subtract \(T e(G[U])\), as no original edge internal to \(U\) is retained or counted as a replaced input. Using \(e(J)\ge c|J|\) gives
\[
 \frac{e(G[U])}{m}
 +(c-4/3)\frac L{Tm}
 +(c-15/11)\frac F{Tm}
 \le 11q^2\rho+o(1).
\]
The first two terms on the left are nonnegative. The third is also nonnegative eventually, since if \(F>0\) infinitely often then (1) implies \(c\ge7/5\). For fixed \(\rho\), vertices of degree above \(B_*\) lie in \(U\), proving the edge assertion upon letting \(\rho\) decrease.

If a positive fraction of all vertices were unready along a subsequence, a maximum would have degree linear in \(m\). In fact unready vertices below the maximum are all adjacent to it, and unready maxima form a clique. The general counting bound above gives \(3(e(G)-m)-m\ge A-O(1)\) by keeping the difference of the coefficients of \(A\), so this subsequence has \(c>4/3\). For some fixed \(K\), a positive fraction of the unready vertices have degrees at most \(K\), by the degree sum. Choose \(\rho\) sufficiently small that \(D>K\) and the removed lower set cannot contain half of that fraction. All remaining such vertices are diverted. Each diversion of degree at most \(K\) contributes a positive number of added vertices per input bounded below solely in terms of \(K,q\), because the finitely many pieces have fixed capacities. Their coefficients in the last display are bounded away from zero. This contradicts the display for sufficiently small \(\rho\), proving (4).

### Sublinear edits per copy

The first reconstruction can redirect linearly many edges between \(R\) and \(U\). The conclusions (4) allow the following refinement, preserving **all** those edges.

For each fixed small \(\rho\), choose \(D\) by the cutoff lemma as before. Add to the seeds every unready vertex outside \(U\) and all its neighbors outside \(U\). There are \(o(m)\) such seeds for fixed \(\rho\), since \(D\le B_*\). Their downward closures also have degree sum \(o(m)\) for fixed \(\rho\), by the same bounded-radius argument. It follows from (3) and (4) that, taking \(\rho\downarrow0\) sufficiently slowly, we have simultaneously
\[
       |U|+w+e(G[U])=o(m).
\]
Indeed \(D\ge1/\rho\), and for each fixed \(\rho\) the error from the extra seeds tends to zero after division by \(m\). All surviving old vertices, including the kept or restored paired ends at cubic vertices, are now ready originally. There is no need for any diversion.

Keep the original copies of \(G[R]\) and perform the lower-input repairs as before. Erase every edge within \(U\). Delete upper vertices having no neighbor in \(R\). For each remaining upper vertex \(z\) put \(b_z=|N_G(z)\cap R|\), \(s_z\) equal to its original maximum increasing order starting there, and \(M_z=d_G(z)+q\). We have \(1\le s_z\le q-1\) and \(M_z>D+q\). Keep \(z\) itself in each copy, with its \(b_z\) original edges into that copy of \(R\). Use these vertices as the terminals or entries of the prescribed endings, of degree \(M_z\), as follows.

* If \(s_z=1\), give \(z\) its feeder of length \(q-1\) and fill the remaining \(M_z-1-b_z\) slots with feeders of length one.
* If \(s_z\ge2\), put \(r=s_z-1\) and group \(M_z-r+1\) copies of \(z\) as the entries of one ending. Give the new clique of order \(r\) the same feeders as before. At each entry keep the \(b_z\) original inputs and fill the remaining \(M_z-r-b_z\) slots with feeders of length one.

The multiplicity \(T\) may be chosen as a common multiple, followed by duplication for support slots. The extra length-one feeders are allowed since \(1+s_z\le q\). Their unique cubic vertices are supported. For the insertion checks these copies of \(z\) play exactly the role of the **new** terminals and entries in the preceding proof. No upper vertex is treated as an old vertex in the transfer. All earlier arguments use only the prescribed capacity, the strict degree gap, the internal activation on raising an entry and the ability to put a raised clique vertex last. None requires different endings to have the same \(M\). Thus the resulting graph is ready and saturated.

Deleting \(W\), replacing its lower inputs and deleting the upper edges and unused upper vertices costs \(O_q(T(w+e(G[U])+|U|))\) edits. For a fixed \(z\), clique edges, clique feeders and entry-to-clique edges cost \(O_q(1)\) per entry, including support costs. The number of additional one-vertex feeders per copy is bounded by
\[
 \sum_{z\in U}(q+d_G(z)-b_z)
 \le q|U|+2e(G[U])+w.
\]
Each costs a bounded number of vertices and edges after filling its supports. Thus all edits together cost \(o(Tm)\), even counting separately every edge at a deleted or added vertex. In the uniformly bounded-degree case one can take \(D>\Delta(G)\) and use only the original bounded seed sets, giving \(O_{k,\Delta}(1)\) edits per copy.

The [component estimates](bounds/PROOF.md) give \(27/20\le c\le25/16\) for \(k\ge7\). The sharp values are [\(32/23\) for seven](seven/PROOF.md), [\(1025/718\) for eight](eight/PROOF.md) and [\(455/316\) for nine](large/NINE.md). At [order ten](README.md#order-ten) a different construction gives \(9710/6707\), below the density of the equal-depth trees. These trees attain the limit for [eleven](large/ELEVEN.md), [twelve](large/TWELVE.md), [thirteen](large/THIRTEEN.md) and [all larger orders](large/UNIFORM-FINITE.md).

## Finite checks

Run `python3 -B check.py` in this directory. It checks the original path prohibition and every single-label readiness test by simple-path search. An unordered nonedge is certified directly if the smaller endpoint has a computed certificate avoiding the other endpoint, using either orientation for tied degrees. On every remaining nonedge it inserts the edge, recomputes the two labels and searches for a path through a changed vertex. The search may restrict the start to vertices that can reach a changed vertex under the new labels.

| Assembly | k | Vertices | Edges | Nonedges | Insertions needing fresh search |
|---|---:|---:|---:|---:|---:|
| Four cycles before identification | 7 | 25 | 40 | 260 | 25 |
| Mixed lower inputs, degree-two diversions and all high suffix lengths | 7 | 2412 | 4194 | 2903472 | 3391 |
| Same families | 8 | 3372 | 5896 | 5677610 | 5787 |
| Clique inputs with one maximum replaced | 7 | 155 | 400 | 11535 | 28 |
| Clique inputs with two tied maxima replaced | 7 | 351 | 787 | 60638 | 321 |

In the two mixed assemblies the high endings use different degrees, and unused input slots take supported cubic sources of length one. The separate identification test confirms maximum increasing order six both before and after the specified missing edge is inserted in the 49-vertex graph. These are finite tests of the replacement pieces and their interactions. The proof for arbitrary input graphs uses the transfer and counting arguments above.
