# No subcubic example at order eight

**Theorem.** Let \(G\) be a finite simple graph of maximum degree at most three. Suppose it contains no simple path on eight vertices with nondecreasing degrees, but adding any missing edge and recomputing degrees produces such a path. Then \(G\) is complete, hence has at most four vertices. Conversely all these complete graphs satisfy the conditions.

In particular the restricted minimum in [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12) is over an empty set for every \(8\le n\le33\), and indeed every \(n\ge8\). This says nothing about the minimum among graphs with higher maximum degree.

## Endpoint tests and small degrees

Path orders count vertices. A peak is a vertex with no neighbor of higher degree. For nonadjacent peaks \(u,v\) of the same degree, there is an original nondecreasing seven-vertex path ending at one and avoiding the other. Indeed, after insertion neither raised endpoint can leave along any old edge, and raising them enables no new direction on old edges. The new edge must therefore come last. For unequal degrees the same reasoning forces the original seven-path to end at the smaller peak. Any original seven-path ending at a peak contains **all** its equal-degree neighbors, or it extends to eight.

We may assume \(n\ge8\), since below eight even one missing edge is impossible. Every noncomplete component has at least eight vertices by internal insertion. A component of maximum degree at most two must be complete. Otherwise it is a cycle of order at least eight, already forbidden, or a path of order at least eight. In the latter case vertices three and five along it are nonadjacent peaks, neither able to end a seven-path containing both its degree-two neighbors. If all components are complete, take two smallest components when there are at least two. Unless both have order four, their union has order at most seven and a cross-edge fails. If both have order four, the equal-peak test fails across them. A single complete component cannot have order eight or more.

Thus there is a cubic vertex, meaning one of degree three. A complete component of order at most three is now impossible by the unequal-peak test with a cubic vertex. A degree-two vertex with two degree-two neighbors would likewise need a seven-path ending there, since it misses every cubic. Such a path would be confined to the induced graph of vertices of degree at most two. This graph is a union of paths and isolated vertices, as a cycle would be a whole component. Both neighbors cannot occur. Hence the degree-two vertices induce only singletons and pairs.

A leaf \(x\) adjacent to a degree-two vertex cannot occur. Insert an edge from \(x\) to a cubic vertex. The latter rises to four and must be last if used. Apart from the new edge, the only new direction is into \(x\) from its old neighbor, after which only the new edge can follow. At most a leaf and two degree-two vertices can precede \(x\) this way, far too few. Any remaining leaf has a cubic neighbor and must be adjacent to every cubic vertex by the same insertion test, now with no new direction on old edges. With only one cubic vertex, every other vertex is adjacent to it or is the mate of a degree-two neighbor, since every component contains a cubic vertex. This gives at most \(1+2\cdot3=7\) vertices. Thus there are no leaves.

## The cubic subgraph

Let \(C\) be the subgraph induced by the cubic vertices. All degrees in this section, except when describing a path in \(G\), are within \(C\). A seven-path ending at a cubic consists of at most two initial degree-two vertices of \(G\) followed by at least five vertices in a single component of \(C\). The cubic suffix contains every neighbor in \(C\) of its last vertex. In particular a cut vertex of its component cannot be last, since the suffix before it can meet only one component left by its deletion.

**Triangle lemma.** Suppose \(v\) has two neighbors \(a,b\) and either has no other neighbor or has just one further neighbor \(x\) of degree one. Then \(a,b\) are adjacent and cannot both have degree three.

If \(a,b\) are nonadjacent, apply the equal-peak test to them. A seven-path to \(a\) avoiding \(b\) must contain \(v\). Its cubic suffix can only be a terminal segment of \(x,v,a\), omitting \(x\) when absent, since the only exit from \(v\) other than the leaf is \(a\). The other orientation is symmetric. This proves adjacency.

Suppose both have third neighbors \(a',b'\) outside the triangle. If \(a'=b'=w\), test the nonedge \(v,w\). Avoiding \(w\), the cubic suffix ending at \(v\) is confined to the triangle and possibly \(x\). Avoiding \(v\), a suffix to \(w\) must contain \(a,b\), which can connect to the rest only through \(w\). It has at most three vertices.

If \(a'\ne b'\), test the nonedge \(a,b'\). A suffix to \(a\) avoiding \(b'\) must contain \(b,v\). After deleting \(a,b'\) their component consists of \(b,v\) and possibly \(x\), giving at most four vertices including \(a\). A suffix to \(b'\) avoiding \(a\) must contain \(b\). After deleting \(a,b'\) the same component bound applies. Neither case allows the five required vertices. This proves the lemma.

**A component with a leaf is a single edge.** Suppose \(x\) has degree one with neighbor \(v\). If \(v\) has degree one we have a single edge. Degree two is impossible by the triangle lemma at \(v\), since \(x\) cannot be adjacent to the other neighbor. At degree three the lemma makes the other neighbors \(a,b\) adjacent, with at least one, say \(a\), of degree two. The lemma at \(a\) now prevents \(b\) from having degree three, because \(v\) has degree three. This leaves just the triangle and \(x\). The nonedge \(x,a\) fails the equal-peak test in a component of order four.

**A component with a degree-two vertex is a triangle.** By the lemma such a vertex lies in a triangle with a second degree-two vertex. If the third vertex \(c\) has degree three, let \(y\) be its outside neighbor. By the leaf case \(y\) has another neighbor. The edge \(cy\) is a bridge and \(y\) is a cut vertex, so it cannot end a seven-path. Test \(y\) against a degree-two vertex of the triangle. Avoiding \(y\), the cubic suffix ending in the triangle has at most three vertices. This is impossible.

**A 3-regular component is complete.** Otherwise the equal-peak test gives a path on seven vertices there, all cubic. The component is also a whole component of \(G\), of order at least eight. Neither end has a neighbor off the path. The ends cannot be adjacent, since the resulting cycle could be entered from outside and traversed to give eight vertices. The four extra edges at the ends therefore use four distinct internal vertices, each of which has only one spare incidence. Of the five internal vertices only one spare incidence remains, and connectivity forces it to lead outside. This is the unique crossing edge. From its attachment on the path take four vertices along the longer direction, including the attachment. From its outside endpoint take four vertices outside, starting there. This is possible greedily since that endpoint has two outside neighbors and each subsequent vertex has all three neighbors outside, with at most two earlier vertices when extending. Joining across the crossing edge gives eight, a contradiction.

Thus all components of \(C\) are cliques of order at most four. Two such components would violate the equal-peak test between them. For the unique clique of order \(m\), every degree-two vertex of \(G\) uses at least one incidence there. Hence
\[
 n\le m+m(4-m)=m(5-m)\le6,
\]
contrary to \(n\ge8\).

## Bounded check

The optional command `python3 -IBO subcubic.py` tests connected candidates for a component of \(C\) through order eight. It tries every nondecreasing degree sequence and all its simple realizations, allowing repetitions up to isomorphism. It tests the endpoint condition directly by path search, allowing any prefix of one or two lows whenever the first cubic has spare degree. It also excludes all-cubic eight-paths. Of \(1,1,2,9,45,407,3459,61770\) connected realizations respectively, only the four cliques pass. This checks necessary conditions only and is independent of the proof.

## Relation to earlier arguments

The small-degree facts are credited to [Akbar Davoodi, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3) in [the finite proof](../PROOF.md) and were derived above for this case. The endpoint tests and 3-regular argument follow that proof. The triangle lemma adapts the final section of [the four-degree argument](../FOUR.md) by allowing one additional leaf and using only insertion tests at nonadjacent vertices. This removes the need to assume that every cubic vertex can end a seven-path. The two subsequent component exclusions replace the spanning-tree bound \(n\le30\) in [the cutoff proof](../CUTOFF.md). No enumeration or priority claim is needed.
