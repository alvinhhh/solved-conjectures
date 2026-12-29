# Excluding a deficit of three with at most two high peaks

For degree-monotone saturation at order eight, suppose the maximum degree is at least four and there are at most two high peaks. Then
\[
                         2e\ge 3n-2.
\]
This strengthens the [two-peak bound](../TWOPEAKS.md) by excluding equality in that bound. All notation and local reductions are from that proof. In particular a high vertex has degree at least four, and a high peak has no neighbor of strictly greater degree.

Suppose \(2e-3n=-3\). Remove whole cubic components as there, preserving this equality. There are still at least eight vertices, since with fewer the graph must be complete, whereas a clique with maximum degree at least four has positive \(2e-3n\). A row is a component of the cubic subgraph consisting of four vertices with paired low inputs at both ends. Let
\[
             F=z+J+2T-2r-N.
\]
A singleton cubic component with \(h\) high neighbors contributes \(\max(0,h-2)\) to \(F\), a row contributes zero, a nonrow path of order \(m\ge2\) contributes \(m-2\) plus its share of \(J\), and a cycle contributes \(m\). Thus \(F\ge0\). Keeping this slack in the two-peak calculation gives
\[
           z=4P-X+A+2R+J+F,\qquad
           X=6P-6+3\ell+b.                              \tag{1}
\]
Here \(P\) counts high peaks, \(A\) is total degree above four among highs, \(R\) counts high edges not chosen for strict ascent, and \(J\) is the number of cubic-to-high incidences beyond the first per cubic. The marking argument through (3) of the two-peak bound is unchanged. The sum of \(s\) and the unused allowances equals \(X\).

If \(P=1\), then \(X\le3\). The equal-edge and path-length arguments for \(X\le4\) in the two-peak bound give \(2z\le X\) before using the lower bound on \(z\). By (1), \(z=1,\ X=3,\ A=R=J=F=0\). Thus there is one leaf, no paired low touching a high, and the only high is the degree-four peak. Its three remaining slots give \(N+E=3\), so no row is possible. There are no paired lows and
\(2I=2N-2T+E\le6\). This gives \(n\le8\), impossible since \(n\) is odd.

We are left with \(P=2\), so \(\ell=b=0,\ X=6\), and
\[
              2z=4+2A+4R+2J+2F.                         \tag{2}
\]

## Accounting for long paths

The set \(Z\) consists of singleton cubics having one high neighbor. Each has two isolated low neighbors. The high neighbor is in \(W\) or is a peak. Let \(W\) consist of the high nonpeaks adjacent to a cubic with exactly one high neighbor, and \(U\) of the remaining high nonpeaks. Each member of \(W\) has degree four, ends a six-path and has only terminal strictly higher neighbors.

Any all-high path of order five has to start at degree four with an equal step. If it meets \(W\), this follows from the degree-four label and the fact that a strict step from \(W\) terminates the path. If it avoids \(W\), let \(j\) count strict steps. Each equal edge leaves at least two unused units. The \(j\) strict sources are members of \(U\) with distinct increasing degrees at least four. Thus
\[
       6\ge 2(4-j)+s\ge 2(4-j)+\binom j2+\mathbf1_{j>0}.
\]
Only \(j=2,3\) are possible, with equality. Every equal edge must join two members of \(U\), since an incidence at a peak leaves two units unused by itself. The sources of strict steps use the entire allowed degree excess in \(U\). Thus the first equal step starts at degree four, since its source is not the source of any strict step in this path. It is necessarily the first step.

Write \(K\) for a nontrivial connected component of the graph induced by the degree-four vertices. Let \(m,f\) be its order and size, \(q_v\) the degree in \(K\), \(u\) its number of members of \(U\) and \(p_K\) its number of peaks. As in the two-peak bound, its edges leave at least
\[
 C_K=\sum_{v\in K\cap W}2(q_v-1)+\sum_{v\in K\cap U}q_v+
                   \sum_{v\text{ peak in }K}2q_v
 \ \ge\ 2f-m+u+2p_K
\]
unused units, with \(C_K=4f-2m+2p_K\) when \(u=0\).

An **available slot** is an incidence at \(v\in K\) on an edge leaving \(K\) and outside its one chosen strict edge if it is a nonpeak. There are at most \(3-q_v\) at a nonpeak and \(4-q_v\) at a peak. Give each slot at most the following weight.

* At a member of \(W\) starting a high path of order at least four, a slot to \(Z\) has weight four.
* At any vertex starting a high path of order at least five, a slot to an isolated low has weight one.
* All other slots have weight zero.

Let \(G_K\) be the total. We have
\[
                    2z\le 6-s+\sum_K(G_K-C_K).                \tag{3}
\]
Indeed every isolated low \(x\) touching \(Z\) misses a high peak and is ready. If its other neighbor is an ordinary cubic outside \(Z\), charge the \(Z\)-incidence at \(x\) to the opposite cubic incidence, paid for by the unused cubic allowances as in (3) of the two-peak bound. Otherwise \(x\) touches two members of \(Z\), or one and a high vertex. Upon its raise at most two vertices can precede \(x\), so an eight-path through \(x\) is required. It must continue through a singleton and at least four highs, or directly to at least five highs. In the latter case use the direct slot. In the former case use the slot to the singleton if the first high is in \(W\), necessarily with an equal neighbor.

To see why these charges suffice even when the first high is a peak, observe that the high neighbor of any member of \(Z\) has degree four. The singleton misses at least one high peak and must be ready, and with a neighbor of degree above four its raise would add no step and could not give a seven-path ending there. If both high peaks have degree four there are only two highs, so no long high path. Otherwise there is at most one degree-four peak \(v\). If \(x\) already touches \(v\) directly, a long continuation from \(x\) via a singleton to \(v\) would require at least six highs starting at \(v\), so the direct slot qualifies. If \(x\) misses \(v\), insert \(xv\). Raising \(v\) adds no old step, and it can only occur last. Using the new edge cannot suffice since at most two vertices precede \(x\). The eight-path on old edges must use \(x\), and cannot continue via a singleton to \(v\), now terminal. Undoing the raise of \(v\) therefore gives a qualifying continuation via \(W\) or a direct slot.

A slot to a singleton can pay for two lows, each having up to two \(Z\)-incidences. This explains the factor four. A direct slot pays only once. The cubic allowances used above are disjoint from the unused equal-edge allowances. This proves (3). Combining (2) and (3), since \(R\ge\sum_K f\), gives
\[
           s+2A+2J+2F-2\ \le\ \sum_K D_K,\quad
                         D_K=G_K-C_K-4f.                     \tag{4}
\]

## The degree-four components

If \(s+C_K\ge5\), a nondecreasing path ending in \(K\) has at most two vertices before entering it. This is the entry observation of the two-peak bound with total allowance six. A longer entry from a nonrow cubic path costs two additional units. A row end requires a terminal neighbor. At a cycle or a row interior, either two units are unused, or its mark at \(W\) frees two units above \(C_K\) on equal edges.

If \(u\ge1\), then \(s\ge1\), and if \(u\ge2\), then \(s\ge2\). Indeed if \(s=1\) all members of \(U\) have degree four and all their choices go directly to peaks, so there is only one such member. A member of \(W\) has a six-path ending there which contains every equal nonpeak neighbor, since otherwise we could append the omitted neighbor and its strictly higher neighbor. In a tree \(K\), a member of \(W\) thus has at most one nonpeak neighbor in \(K\). If the maximum degree exceeds four, a degree-four peak ends a seven-path containing all its equal neighbors, and hence must be a leaf in a tree \(K\).

We will also need a restriction on \(U\) adjacent in \(K\) to \(W\). No cubic neighbor can supply a prefix of order at least four into such a member of \(U\). Indeed it could supply at most four, by appending the member of \(U\), its neighbor in \(W\) and a strict successor. It must have two or more high neighbors by definition of \(U\), hence for a prefix of four it is a double end of a nonrow cubic path. The path has order three with a low at the opposite end, or order four with both ends double. In the former case its allowance is seven and its marks cost at most two, and in the latter the allowance is twelve and marks cost at most four. These follow because no vertex can supply an order-five prefix, so only unit marks from \(U\) at double ends are possible. In either case at least five unused units are needed besides \(s+C_K\ge2\), impossible.

If \(K\) is not a tree, then \(f\ge m\). With \(u=0\) we get \(2m\le6\), forcing a triangle of members of \(W\), which cannot end six-paths by the entry observation. With \(u\ge1\) we have \(s+C_K\ge m+u+s+2p_K\), forcing \(m\le4\). At order four equality forces \(u=1\) and all members of \(W\) to be leaves, impossible on a cycle. At order three at least one vertex must belong to \(W\), but the entry observation again applies.

We may therefore assume a tree. A tree with no members of \(W\) has at most
\(3m+p_K-2f\) total slot weight and \(C_K\ge2f\), so \(D_K\le3m+p_K-8f<0\) unless possibly two peaks alone, where the slot weight is zero. A tree with no \(U\) and with a member of \(W\) has at most one peak, necessarily a leaf. Its nonpeaks form a tree with maximum degree one. This gives at most two nonpeaks, so a path starting from either nonpeak can use at most three highs, and even a peak cannot start a five-path. Thus \(D_K<0\).

Suppose both types \(W,U\) occur. The bound \(6\ge s+C_K\ge s+m-2+u+2p_K\) rules out \(m\ge5\) for \(u\ge2\). For \(u=1,\ m\ge5\) no peak can occur and every member of \(W\) is a leaf. The required star center would have degree at least four in \(K\) and no strict successor. At orders three and four with a peak we have \(s+C_K\ge5\) (at order three the two possible trees with one vertex of each type have \(C_K\ge4\)). The entry observation rules out order three, and at order four equality forces a star with center in \(U\), also too short. A single edge between \(W\) and \(U\) is impossible, since its six-path ending in \(W\) must come through \(U\) with a preceding prefix of four.

Only the following cases remain.

* At order three, two members of \(U\) would give \(s+C_K\ge5\). The only possibility is \(W,U,W\) in path order. Each end needs a six-path through the center. The restriction on \(U\) forces entry via the opposite end with at least three preceding vertices. Thus each end uses at least one slot on an ordinary cubic, leaving at most one slot for weight four. The center cannot start a five-path since its first step would have to go to \(W\), followed at most by a terminal. Hence \(G_K\le8,\ C_K=2,\ D_K\le-2\).
* At order four with two or more members of \(U\), we have \(u=2,\ s=2,\ C_K=4\). A star fails the entry observation. On the path \(W,U,U,W\) we have \(G_K\le18,\ D_K\le2\). If \(A=1\), every strict step from degree four is terminal, so neither internal vertex can start a five-path. Hence \(G_K\le16,\ D_K\le0\) in that case.
* At order four with one member of \(U\), it is the center of a star with three members of \(W\) as leaves. Each six-path ending at a leaf passes through the center, which has no slot. Thus at least two distinct leaves allow entry with a prefix of order at least three, spending a slot each. The total is \(G_K\le16\), with \(C_K=3,\ D_K\le1\).

## Closing the count

There can be at most one of the order-four components just listed since two would use at least six units besides \(s\ge1\). In the path case \(s+2A-2\ge2\), and when \(A\ge2\) it is at least four. Both violate (4) by the two respective bounds on \(D_K\). In the star case equality is necessary throughout, with \(s=A=1,\ F=J=0,\ R=3\), no other nontrivial equal component, and \(z=9\). In particular there is just one degree-five peak and every high nonpeak must touch it, so \(H\le7\).

The two required entry slots on the leaves come from nonrow cubic paths of order two. Indeed \(F=J=0\) excludes longer ordinary paths and cycles, and row interiors supply five vertices, which would extend to eight via the leaf, the center and another leaf. Row ends require terminal neighbors. Such a two-vertex path consumes two unused units, so there is exactly one since \(6-s-C_K=2\). The other peak, of degree four, is isolated at that degree and must end a seven-path. This requires a row, since no ordinary cubic can supply six. But the nine singletons and the two-vertex path require at least ten isolated lows, and a row requires two paired lows. Thus
\[
             H+4=H+A+3=I+2r\ge12,
\]
by the degree sum. This contradicts \(H\le7\).

Finally, without either order-four component, all \(D_K\) are strictly negative. If any such \(K\) exists and \(A\ge1\), this contradicts (4). If \(A=0\), the only possible nontrivial component is a pair of peaks giving \(D_K=-8\), again impossible. Therefore the sum in (4) is empty. Retaining \(4R\) on the left now gives
\[
                    2A+2J+2F+4R+s\le2.
\]
In particular \(R=0,\ A+F\le1\); all-high paths have order at most \(1+A\). Since \(z\ge2\), take a low incident to \(Z\). It must be opposite an ordinary cubic, by the same readiness argument as in (3). That cubic lies in a nonrow path or singleton of order \(m\le 2+F\). A path through the raised low, in either direction between the two cubic components, has at most one other low, the two cubic segments, the raised low and a high suffix. Its order is at most
\(1+1+m+1+(1+A)\le7\). A path ending at the raised low has at most \(m+2\le5\) vertices. This contradicts readiness and proves the bound.

The [local check](deficit_three.py) tests cubic path contributions and the degree-four cases. It uses the structural reductions above.
