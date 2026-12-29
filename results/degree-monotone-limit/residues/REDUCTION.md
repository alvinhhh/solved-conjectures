# A smaller threshold for the finite reduction

Use the degree classes and the readiness test of [the density proof](../seven/PROOF.md). A low vertex has degree two and a high vertex has degree at least four. Define
\[
                  g=23e-32n,\qquad T=5e-7n=(5g-n)/23 .
\]

**Lemma.** For a saturated graph on \(n\ge23\) vertices with \(T\le1\), there is no leaf and all low and cubic vertices are ready. The same holds for \(n\ge27\) and \(T\le2\). Here \(T=(5g-n)/23\) is integral. In particular these conclusions apply when \(n\ge23,\ g\le11\), and also at \((n,g)=(29,15),(39,17)\).

### Preparations

Apply [Akbar Davoodi, *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3) with his parameter \(q=6\). There are no isolated vertices, at most one leaf, whose neighbor has degree at least four, and the low vertices induce isolated vertices and disjoint pairs. A peak is a vertex having no strictly higher neighbor.

There must be a high vertex. Otherwise the maximum-degree-three argument of the density proof gives a single component on the cubic vertices. Indeed, every such component needs a peak without an order-six ending path, and two such peaks cannot be nonadjacent. Write \(N\) for the number of cubic vertices. A spanning tree on them has maximum degree at most three and diameter at most five, since a path of seven cubic vertices is forbidden. If \(N\le10\), there are at most \(3N-2(N-1)=N+2\) further incidences and each low vertex needs at least one, so \(n\le22\). If \(N>10\), the tree has diameter five, since a ball of radius two in it contains at most ten vertices. About the central edge at least \(N-6\) vertices lie at distance two, and each ends a tree path on six vertices. These vertices cannot have a low neighbor, which would extend that path to order seven. Each therefore needs two further cubic incidences. At most \(N+2-2(N-6)=14-N\) low vertices remain possible, also a contradiction.

Each unready vertex is adjacent to every strictly higher peak. Indeed, after insertion to a nonadjacent higher peak, the raised peak can occur only last. A path using the new edge gives a six-vertex ending path at the smaller endpoint after raising it. Off that edge the label of the higher peak can be restored without breaking the path. All cubic peaks are therefore ready. The proof excluding cubic peaks in the density argument still applies. It uses just the low structure, the tests at peaks, and the avoidance test obtained by inserting an edge between a paired low vertex and a cubic peak. In particular that last test is needed only for paired low vertices whose other neighbor is cubic. Each such low vertex is ready by nonadjacency to a high peak. Thus every cubic vertex has a high neighbor. Every cubic component touching a paired low vertex is a three-vertex path with one paired low neighbor at each end, by the same five-vertex prefix argument. Call these components rows.

Let \(P\) count high peaks, \(\ell\) leaves, and \(b\) paired low vertices whose other neighbor is high. A leaf and each of the \(b\) vertices are unready, so in their presence \(P=1\), and each sees the same unique maximum. We have \(b\le2\) and \(\ell b=0\). Indeed, two nonadjacent vertices of the latter kind cannot produce a long path when joined. There is no new increasing step on old edges, and a path through the new edge can only use a mate before it and the maximum after it. The same obstruction holds for a leaf and such a vertex.

### Exact counting

Let \(H,N\) count high and cubic vertices, \(A=\sum_{u\text{ high}}(d(u)-4)\), \(B\) count high-high edges and \(L\) high-low edges. Put
\[
 q=B-H+P,\qquad f=\sum_{v\text{ cubic}}(h_v-1),\qquad
 C=\sum_{v\text{ cubic}}(1-p_v-i_v/2),
\]
where \(h_v,p_v,i_v\) count high, paired low and isolated low neighbors. All these parameters are nonnegative. In particular one may mark an edge from each high nonpeak to a strictly higher neighbor. These marks are distinct, so at most \(q\) high edges have equal degrees at their ends.

The high degree sum and the low count give
\[
 N=2H+A+2P-2q-\ell-L-f,\qquad
 n=2N+H+(L+b)/2+\ell-C .
\]
Combining these with \(2(e-n)=N+2H+A-\ell\) gives
\[
 T=A+3q-3P+\tfrac32 f+\tfrac12 L-b-3\ell+2C.                 \tag{1}
\]

Let \(Z\) consist of the cubic vertices with two isolated low neighbors. Let \(I\) count isolated low incidences at cubic vertices outside \(Z\). Then
\[
                     N-|Z|+I/2\le3C.
\]
Indeed each row contributes three on each side. Each remaining cubic vertex outside \(Z\) has at most one low neighbor and contributes at least one half to \(C\).

Call \(v\in Z\) active if an increasing path of order three starts at its high neighbor \(u\). Then \(v\) is ready, since otherwise \(u\) is the unique maximum and the path cannot start there. Readiness forces \(d(u)=4\) and a five-vertex prefix to \(u\), since a new step into the raised \(v\) must use \(u,v\) and stop. The path of order three from \(u\) must therefore start along an equal-degree edge. A strictly higher first step and the next vertex would extend the prefix to order seven.

Let \(Y\) count isolated low vertices joining two members of \(Z\). Each such vertex \(x\) is ready by nonadjacency to a high peak. At least one of the two members is active. Indeed, after the raise one can have at most two vertices before \(x\) and then the second cubic vertex, so three further vertices are necessary. If just one high vertex serves all active members and it is a peak \(u\), then \(Y=0\). Inserting \(xu\) would cut off these continuations, and the new edge itself must be last and is too short.

Counting both incidences at every member of \(Z\) gives
\[
  2|Z|\le2Y+I+L-b,\qquad N\le3C+Y+(L-b)/2 .
\]
Eliminating \(H\) gives the identity and estimate
\[
\begin{aligned}
 n&=\tfrac52N+q+L+\tfrac12 b+\tfrac12 f-\tfrac12 A-P+\tfrac32\ell-C\\
  &\le\tfrac{13}2 C+\tfrac52 Y+q+\tfrac94 L-\tfrac34 b+\tfrac12 f
                     -\tfrac12 A-P+\tfrac32\ell.                      \tag{2}
\end{aligned}
\]

### Excluding a failure of readiness

Suppose there is a leaf or an unready low or cubic vertex. Then \(1\le P\le3\). For \(P=3\), it must be a cubic vertex seeing all three peaks, so \(f\ge2\) and \(C\ge1\). Put \(f_0=2\) in that case and \(f_0=0\) otherwise. If \(A=0\), all high vertices are peaks and \(N\le4H-L-\ell-f\), so \(n\le9P-2f-C\le22\). Assume \(A\ge1\).

Let \(D=1\) for the first range of the lemma and \(D=2\) for the second. By (1),
\[
 \begin{aligned}
 K&=2C+\tfrac12(L-b)+\tfrac32(f-f_0)\\
  &\le D+3P+\tfrac12 b+3\ell-\tfrac32 f_0-3q-A
    \le D+6-3q-A.                                                      \tag{3}
 \end{aligned}
\]
Here \(P=1\) if \(\ell+b>0\), \(\ell b=0\) and \(b\le2\). In particular \(q\le2\). Substituting \(K\) in (2) and dropping a nonpositive multiple of \(f-f_0\) gives
\[
 n\le\tfrac52Y+q+\tfrac92K-\tfrac52C+S-A/2,\qquad
 S=\tfrac32b+\tfrac12 f_0-P+\tfrac32\ell.                             \tag{4}
\]
We will use \(S=-2\) for \(P\ge2\), \(S=1/2\) for a leaf, and \(S\le2\) in general. When \(P=1\) without a leaf, (3) improves to \(K\le D+4-3q-A\).

**Case \(q=0\).** No equal-degree high edge exists. Hence \(Y=0\). For \(P=1\) without a leaf, (4) gives \(n\le(9/2)(D+3)+3/2\), at most 19.5 or 24 in the two ranges. For \(P\ge2\) and \(C\ge1\), (4) gives \(n\le(9/2)(D+5)-5\), at most 22 or 26.5. If \(P\ge2\) and \(C<1\), there are no rows or nontrivial cubic paths or cycles. A member of \(Z\) would be ready, but a five-vertex prefix to its degree-four neighbor is impossible with only isolated cubic vertices and no equal-degree high edges. Thus \(N\le1\) by \(N-|Z|+I/2\le3C\) and \(C\le1/2\). Since \(L+f\le2K\le14\), the identity in (2) gives \(n<23\).

It remains to handle a leaf. If \(A\ge6\), (3) gives \(K\le2\) and (4) suffices. Otherwise all increasing paths of high vertices have order at most three because a strictly increasing path of order four starting at degree at least four would use at least \(1+2+3=6\) units of \(A\). No isolated low vertex \(x\) can join a high vertex to another high vertex or to \(Z\). In either case it would be unready, since even on the \(Z\) side it would have at most two predecessors and at most three vertices could follow it. Thus it must be adjacent to the unique peak, the maximum. Insert from the leaf to \(x\). The leaf enables no new step on old edges, and a path using the new edge begins with the leaf and \(x\). It can continue through at most three high vertices, or a member of \(Z\) and at most two high vertices, since no member is active. This contradicts saturation.

Consequently \(2|Z|+L\le I\), so \(N\le3C-L/2\). The identity in (2) now gives
\[
 n\le\tfrac{13}2 C-\tfrac14 L+\tfrac12 f+\tfrac12-A/2
       \le\tfrac{13}4 K\le\tfrac{13}4(D+5),
\]
at most 19.5 or 22.75.

**Case \(q=1\).** We claim \(Y\le4\). Each active member of \(Z\) must be attached to an end of the single possible equal-degree high edge. If just one end serves active members, it must be a nonpeak for \(Y>0\), leaving room for at most two such members. If both ends serve, each has a strictly higher neighbor in order to continue the path from the other. Neither end can now see two members of \(Z\). Indeed, if one end \(w\) does, a five-vertex prefix to the other end \(p\) cannot contain \(w\), which could only be penultimate with two lower predecessors. Nor can it avoid \(w\), since then it extends through \(w\) and its higher neighbor to order seven. This contradicts readiness at a member of \(Z\) attached to \(p\). Hence when \(Y>0\) there are at most two active members, yielding \(Y\le4\). In that case \(C\ge1\), since a five-vertex prefix to their degree-four neighbor needs three lower vertices and thus a nontrivial cubic component.

For \(P\ge2\), (4) gives \(n\le11+(9/2)(D+2)-5/2\), at most 22 or 26.5. For \(P=1\) with a leaf the same estimate follows from the saving of \(5/2\) when \(Y>0\), and is immediate when \(Y=0\). For \(P=1\) without a leaf use \(K\le D\) and \(S\le2\), giving \(n\le21.5\).

**Case \(q=2\).** Equation (3) gives \(K\le1\), excluding \(P=3\) and forcing \(f=0\). In fact \(C=0\). A row already costs one, and an isolated cubic vertex with just one high neighbor belongs to \(Z\). Any other nontrivial component would have at least two vertices costing at least one half each. Hence all cubic vertices belong to \(Z\). Also \(L\le2\), since the improved bound for \(P=1\) without a leaf excludes that case, so \(b=0\).

Every ready member of \(Z\) forces a five-vertex prefix to its degree-four neighbor. This prefix must use at least three high vertices, all of degree four. Thus if any such member exists the two equal-degree edges form a path and its two ends are the only possible neighbors of ready members. For \(P=2\) every member is ready, so \(N\le6\). For \(P=1\) there is a leaf. Since \(A\le2\), there is just one vertex of degree above four. Two degree-five vertices would both be peaks. Every degree-four vertex is adjacent to this maximum, and every unready member of \(Z\) is adjacent to it too. If any member is ready, the three degree-four vertices on the path and the leaf leave room for at most two unready members at the maximum, and each end of the path can see only two ready members. Hence again \(N\le6\), also clear if none is ready. The identity in (2) gives \(n\le19\).

This proves the lemma. The integer calculations in [check.py](check.py) also verify the order estimates using (2) and the case restrictions on its parameters.
