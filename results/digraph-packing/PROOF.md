# An all-orders argument for Wojda's digraph packing conjecture

The proof uses finite counting and explicit polynomial identities. Section 6 gives optional exact checks and examples.

**Theorem.** Let $n\ge2m\ge4$ be integers and $q=\lfloor n/m\rfloor$. Two loopless digraphs $A,B$ of order $n$, with no repeated arcs but allowing opposite arcs, pack whenever
$$
 e(A)\le n-m,\qquad e(B)\le 2n-q-1.
$$
Here $e(G)$ denotes the number of arcs of $G$. A packing is a bijection that sends no arc of the first digraph to an arc of the second.

Thus the least second size permitting nonpacking at first size $n-m$ is exactly $2n-q$, by the example in §7. This is [Wojda’s Problem 69](https://www.sciencedirect.com/science/article/pii/0012365X85901712), also stated as [Konarski and Żak, Conjecture 1.3](https://opuscula.agh.edu.pl/vol37/4/art/opuscula_math_3731.pdf#page=2). The latter paper reports that Wojda and Woźniak had claimed the cases $m=2$ and $m=n/2$, with proofs then unpublished. The arguments below include these cases independently.

[Cisiński and Żak, Theorem 1 and Corollary 14](https://arxiv.org/pdf/2612.18481v1), establish the result for sufficiently large orders, first for fixed $m$, then uniformly. Their Lemmas 5 and 8 use small trees through high-degree vertices to cover target arcs. Here a subset exchange simultaneously controls the number of covered arcs and the sparsity needed to host the tree. At low degrees we adapt the reserved-position repair from [Cisiński and Żak, proof of Theorem 4](https://arxiv.org/pdf/2601.13085v1#page=5). We prescribe individual images at the neighbors of one reserved vertex. These prescriptions themselves participate in repairs.

## 1. Minimality and the high-degree reduction

Enlarge the arc counts to $a=n-m$, $b=2n-q-1$. Total degree counts incident arcs, with an opposite pair contributing two. A neighborhood counts distinct adjacent vertices in either direction. A complete nonneighbor of a vertex is a different vertex with neither incidence present. The coverage of a set counts incident arcs once, including internal arcs once. The following product and sum criteria are due to Benhocine, Veldman and Wojda, as recorded by [Konarski and Żak, Theorems 1.1–1.2](https://opuscula.agh.edu.pl/vol37/4/art/opuscula_math_3731.pdf#page=1). For digraphs of sizes $a_0,b_0$ on $p\ge2$ vertices, a uniform bijection has $a_0b_0/[p(p-1)]$ coincident arcs in expectation. A product less than $p(p-1)$ suffices. A sum at most $2p-2$ also suffices, as the product is then at most $(p-1)^2$. On one vertex packing is automatic.

Take a counterexample of least order across all parameters. We may assume $ab\ge n(n-1)$, hence $n>2m$. We have at least $m$ oriented tree components of $A$, including isolates, because only such weak components contribute positively to vertices minus arcs, and each contributes one. A smallest one $T$ has order $t\le q$.

If $A$ has a nontrivial tree component then every vertex of $B$ of degree at least two has both semidegrees positive. Otherwise put a source of that component at a vertex of zero outdegree or a sink at one of zero indegree. Deleting these vertices removes at least one source arc and at least two target arcs. The smaller instance has the same $m$ and the new floor is at most $q$, so minimality applies.

Write $r=n-mq$, $I=\mathbf1_{r=m-1}$, $\delta=\delta(B)$ for the minimum total degree, $v$ for a maximum-degree target vertex and $d=d_B(v)$. We claim the following degree caps in the least counterexample.

| Parameters | Upper bound $D$ for $d$ |
|---|---|
| $m\ge3$ | $q-1+I$ |
| $m=2,t=1$ | $n-q$ |
| $m=2,t=2$ | $n-q+1-\delta$, improved to $n-q-1$ for $n=5,7,9$ |
| $m=2,t\ge3$ | $n-q-1$ |

When $t=1,m\ge3$ there is also the cap
$$
 d\le1+\lfloor(n-1)/(m-1)\rfloor-q.                              \tag{1}
$$

Put $p=n-t$ and $q'=\lfloor p/(m-1)\rfloor$, including $q'=p$ when $m=2$. A packing of $T$ covering
$$
 c=2t+q'-q
$$
target arcs suffices. Since $T$ is a component, the remaining source has $p-(m-1)$ arcs and the remaining target has at most $2p-q'-1$. If $m\ge3$, apply minimality at $(p,m-1)$ since $p\ge2(m-1)$. When $m=2$, both sizes are at most $p-1$, so the sum bound applies. This proves (1) and the $m=2,t=1$ cap immediately.

Assume the applicable cap in the table fails. We seek to include $v$ in the image and cover at least $R=\max(0,c-d)$ more arcs in $J=B-v$. We always have $d\ge t+q'-q$. For $m\ge3$, the function $t+\lfloor(n-t)/(m-1)\rfloor$ is nondecreasing on $1\le t\le q$ and at $t=q$ equals $2q+I$. For $m=2$ the required lower bound is $n-q$, and $\delta\le2$ since $2b/n<3$. Thus $R\le t$.

**Orders one and two.** If $R=0$, place the isolate at $v$ or use any missing incidence at $v$ for the two-vertex tree, choosing which endpoint to place there. Such an incidence exists since $b<2(n-1)$. For $t=2$ and $R>0$, a vertex of degree at least $R$ in $J$ that is not joined both ways to $v$ suffices. If none exists,
$$
 2(b-d)\le(n-1)(R-1)+\lfloor d/2\rfloor\max(0,d-2-(R-1)).        \tag{2}
$$
Indeed at most $\lfloor d/2\rfloor$ vertices are joined both ways to $v$, each of degree at most $d-2$ in $J$.

For $m=2,t=2$, $c=n-q+2$. Outside $n=5,7,9$, failure of the cap gives $R\le\delta$, and $d<c$ implies $d\le n-2$ because $q\ge3$. Take any complete nonneighbor of $v$. For the three exceptional orders, the margins by which the left side exceeds the right at $d=c-2,c-1$ are respectively $(4,2),(4,4),(4,2)$.

For $m\ge3$ the bound $\lfloor(q-t+r)/(m-1)\rfloor-I\le\lceil(q-t)/2\rceil$ gives $R\le t-(q-t)+\lceil(q-t)/2\rceil$ whenever $R>0$. Thus $q\le2$ for $t=1$ and $q\le5$ for $t=2$. For $t=1$ this gives $c\le3<2b/n$, impossible. For $t=2$, $d\le c-1\le5$, so the left side of (2) is at least $4n-22$ and the right side at most $n+5$. This rules out $n\ge10$. If $7\le n\le9$ then $q\le3$ and $d\le4$, so the left side is at least $4n-16>n+3$, again impossible.

**Subset exchange for larger trees.** We will use the following elementary fact. Let $G$ have $p+w$ vertices. A pool of eligible vertices has size $P\ge w\ge1$. We want a $w$-subset inducing at most $w-1$ arcs and covering at least $k$ arcs in $G$. Assume the pool covers at least $k$, and some $w$-subset of it induces at most $w-1$ arcs. The initial subset exists for $w=1$, or by averaging if
$$
 e(G)(w-1)<P(P-1).
$$
For $k\le w$ these assumptions suffice. We can also take $k=w+1$ or $w+2$ if $e(G)\ge p-1+k$, with these additional conditions.

* For $k=w+1$ at most one vertex is ineligible. If present it has degree at most $p$.
* For $k=w+2$ all vertices are eligible.

To prove this, let $W$ be the current subset and $C$ its coverage. If $C<k$ and $C<w$, some vertex of $W$ has no external arc. Replace it by an eligible endpoint of any uncovered arc touching the pool. Coverage increases and all new internal arcs were previously covered, so their total is at most $w-1$.

If $w\le C<k$, at least $p$ arcs remain on the $p$ outside vertices. Choose an eligible outside vertex $z$ of outside degree at least two. Otherwise the degree sum there would be at most $p+(p-1)$. For $v_0\in W$, let $g(v_0)$ count arcs in either direction between $v_0$ and $O\setminus\{z\}$, where $O=V(G)\setminus W$, $G_0=\sum_{v_0\in W}g(v_0)$, and let $h(v_0)$ be its degree on $W\cup\{z\}$. For $W'=W-v_0+z$, partitioning the arcs gives
$$
 \operatorname{cov}(W')-C=d_{G[O]}(z)-g(v_0),\qquad
 e(G[W'])=C-G_0-h(v_0).
$$
Arcs between $z$ and $v_0$ are covered both times. Thus coverage increases if $g(v_0)\le1$. Put $j=C-w+1\in\{1,2\}$. If $G_0\ge j$, choose $g(v_0)\le1$ by averaging, since $G_0\le C<2w$ for $w\ge2$. If $G_0<j$, all $g$'s are at most one and some $h(v_0)\ge j-G_0$, since their sum is at least $C-G_0=w-1+(j-G_0)$. This is at least $w$, and exceeds $w$ when $j-G_0=2$, so integrality gives the assertion. Both choices work. For $w=1,k=2$ only $C=1$ needs this argument, and $G_0\le1$. For $w=1,k=3$ the full graph has at least $p+2$ arcs on $p+1$ eligible vertices, so choose any vertex of degree at least three. This proves the exchange. An oriented forest on $w$ vertices packs on the selected subset by the sum bound.

**Embedding lemma for $t\ge3$.** In this step only, $T$ can be any oriented tree of order $3\le t\le q$ and $c$ any integer with
$$
 0\le c\le n,\qquad b-c\ge p-1,\qquad d\ge\max(t,c-t),
 \qquad d\ge n-q\ \text{if }m=2.
$$
Here $B$ has exactly $b$ arcs, $v$ has maximum degree $d$, $p=n-t$, $J=B-v$ and $R=\max(0,c-d)$. We claim that $T$ packs through $v$ covering at least $c$ arcs. The hypotheses hold for the reduction above. Indeed $c=n-q+t$ for $m=2$, $c\le2q+1\le n$ for $m\ge3$, $b-c=2p-q'-1\ge p-1$ and $q'\ge q$. The bound on $d$ follows from failure of the respective degree cap.

When $d\ge n-1,R=0$, there are at most $n-q\le p$ arcs in $J$. If neither semidegree is universal, put a leaf at $v$ and its parent at an allowed vertex. For universal outdegree put a sink there and assign its neighbors to distinct missing in-neighbors of $v$, of which there are at least $q-1$. Reverse both digraphs for universal indegree. Complete the tree in rooted order since at least $p+1$ positions remain at every step. In the remaining cases $d\le n-1$.

If some semidegree at $v$ is at most one, put a source of $T$ there for small outdegree, or a sink for small indegree. Exclude the at most one offending vertex from $J$, leaving a pool touching every arc. Apply the exchange for $G=J$, $w=t-1,k=R$. For $m=2$, $e(J)\le n-1$, and $(n-1)(t-2)<(n-2)(n-3)$ since $n\ge2t\ge6$. For $m\ge3$, $e(J)<2(n-2)$ and $2(w-1)\le n-3$. If $k>w$, then $R=t$, hence $d=c-t\le p$. Also $e(J)=b-c+k\ge p-1+k$. This verifies the exchange assumptions.

Now both semidegrees at $v$ are at least two. Put a leaf at $v$. Its parent's list $L$ of allowed images has size at least $n+1-d\ge2$, and at least $R+1$. Choose $y\in L$ of minimum degree $h$ in $J$.

If $h\ge R$, no additional coverage is needed. When $d\le p$ finish greedily in rooted order. If $d>p$, then $e(J)\le n+t-q-2\le n-2\le2p-2$. If there is at most one vertex of degree at least $p$ in $J$, the minimum choice avoids it and we can exclude it thereafter, leaving at least $p$ positions at every step. Two such vertices cover at least $2p-2$ arcs, forcing equality throughout, $n=2t=2p$, $m=2$ and $d=p+1$. They cover every arc of $J$, so the other $2p-3$ vertices are independent. Since $|L|\ge p\ge3$, choose the parent image afresh in this independent set and in $L$. Every choice in $L$ has degree at least $h\ge R$. Put all remaining vertices of $T$ in that independent set as well, since $2p-3\ge t-1$.

If $h<R$, take as pool $U$ all complete nonneighbors of $y$ in $J$, excluding $y$. The set $U\cup\{y\}$ covers at least $R$ arcs in $J$. For $h\le1$ at most one vertex is outside this set. For $h\ge2$, at least $R-h$ vertices of $L\setminus\{y\}$ are in $U$, each of degree at least $h$, none adjacent to $y$. This gives coverage at least $h+(R-h)h/2\ge R$.

Use the exchange for $G=J-y$, $w=t-2,k=R-h$, $P=|U|\ge n-2-h\ge p-1$. For $m=2$, $e(G)\le n-1-h\le P+1$ and $w-1\le P-2$, giving the initial subset. For $m\ge3$, $2(w-1)\le P-1$ and $2P-e(G)\ge q+d-h-3>0$ since $d\ge t$. Also $e(G)=b-c+k\ge p-1+k$. For $k=w+2$ we have $h=0$. For $k=w+1$ we have $h\le1$, with $h=1$ only if $R=t$, when $d\le p$. All extra exchange conditions hold. This places the remaining forest compatibly with $y$, proving the lemma and hence the degree caps.

For $m\ge3$ the caps imply $q\ge4$, as $2b/n>q$ at $q=2,3$ with $n>2m$. When $m=3,q=4$, the first cap and the average degree force $n=14$. For $m=3$ and $n=14,15,16$, (1) would give $d\le3<2b/n$, so a source with an isolate requires $n\ge17$ in this range of $m$.

## 2. A repair estimate with prescribed vertices

Choose a minimum-degree vertex $u$ of $B$. From now on write $d=d_B(u)=\delta\le3$, $S=N_B(u)=\{s_1,\ldots,s_s\}$, $\lceil d/2\rceil\le s\le d$, and let $D$ be any upper bound for $\Delta(B)$ as specified above. When $m=2$, $d\le2$. Put
$$
 N=n-s-1,\quad B_0=B-(S\cup\{u\}),\quad K=2N+2s+1-d-q=b-d.
$$
Write $h_i$ for the number of arcs joining $s_i$ to $B_0$ in either direction, $h=\sum_i h_i$, and $j=e(B[S])$. Then
$$
 h_i\le D-1,\quad h\le sD-d-2j,\quad
 b_0=e(B_0)=K-h-j,\qquad
 h+j\ge c_0=\lceil d(s+1)/2\rceil-d.                             \tag{3}
$$
The last inequality sums the degrees in $S\cup\{u\}$.

For $d=3$ or $m=2,d=2$ we may choose $u$ among the minimum-degree vertices so that
$$
 h\le(d+1)s-d+D(2b/n-d).                                        \tag{4}
$$
Indeed put $X=\sum_w(d_B(w)-d-1)_+$ and let $L$ count vertices of degree $d$. Then $L=(d+1)n-2b+X$ with $(d+1)n-2b>0$. The average over minimum-degree vertices of the sum of the positive parts on their neighborhoods is at most $DX/L$, since each vertex can occur in at most $D$ neighborhoods. Since $L\le n$, we have $X/L=1-((d+1)n-2b)/L\le2b/n-d$. Subtract the $d$ arcs back to $u$. This selection is made before splitting into cases according to $s$.

Reserve an isolate $x$ of $A$ if possible, otherwise a leaf $x$ with parent $y$. A leaf has exactly one incident arc. Use independent marker vertices $z_i$ of $A$ at the positions $s_i$, none adjacent to $x$. All their neighbors are in the free graph $A_0=A-(\{x\}\cup\{z_i\})$. A free vertex is called exposed if putting it at $u$ would cause a coincidence with a prescription. We will make the exposed vertices independent, and $y$ safe when present. The sole exception involving adjacent exposed vertices will be estimated separately.

Use a uniform bijection of the free sets and put $x$ initially at $u$. This last placement is allowed because all neighbors of $u$ have prescribed preimages nonadjacent to $x$. Count one unit per coincidence. To repair a single coincidence, move an endpoint to $u$ and put $x$ in the vacated position. A free coincidence has at least one safe endpoint. For a coincidence involving $z_i$, we may move $z_i$, as all its neighbors have free images. If the other endpoint is safe we may move it instead. In each case only the new position of $x$ needs checking, since $u$ has no neighbors in the free set. When the sole coincidence meets $y$, moving $y$ repairs it because $y$ is safe and its old position is free and nonadjacent to $u$.

Count one extra unit on a coincidence if every such move would put $x$ in a forbidden position relative to $y$. An arc already charged two need never be repaired, since we will select an outcome of total cost below two. No extra unit is needed for an isolated $x$. Thus an outcome of cost below two is either a packing or a bijection with exactly one repairable coincidence. Write $C$ for $N$ times the expected cost and $C_{\mathrm{free}}$ for the part from arcs of $A_0$. It suffices to show $C<2N$, since then some outcome has cost below two.

Write $H_i$ for the sum, over the source arcs at $z_i$, of the number of free images of their other endpoints that create a coincidence at $s_i$, and $H=\sum_i H_i$. For a leaf $H_i$ is the relevant external semidegree, and for an isolate it is zero. The prescriptions below satisfy $H_i\le h_i$.

### Isolated reserve

Let $a_0=e(A_0)$. The exact expectation gives
$$
 C=\frac{a_0 b_0}{N-1}+H.                                      \tag{5}
$$
If $l$ markers are isolated then $a_0\le N-m+1+l$. When choosing which markers are isolated, we can assign them to the largest $h_i$'s whenever the other markers can be permuted freely. This gives $H\le(s-l)h/s$ for $s>0$. The choices for an isolated reserve in Section 3 permit this assignment.

### Leaf reserve

Here $a_0\le A_*=N-m$ since all prescribed vertices have at least one incident arc. Reverse both digraphs if necessary so $y\to x$ is the arc at $x$. Let $k$ count arcs from $S$ to the free target, so that $h-k$ go in the other direction. For a vertex $v$ of $B_0$ write $i_v,o_v$ for its indegree and outdegree there, and set
$$
 P=\sum_v i_vo_v,\quad L=\sum_v i_v(i_v-1),\quad
 W=P+L=\sum_v i_v(i_v+o_v-1).
$$

For any free source arc the extra charge requires an ordered target arc $\alpha\to\beta$ and a distinct third vertex, the image of $y$. An arc incident to $y$ is never charged extra. When only the tail may move, the third vertex must send an arc to $\alpha$, giving at most $P$ ordered triples. When only the head may move there are at most $L$ triples. When both can move, use $\min(P,L)$. Suppose the sum of degrees of exposed vertices in $A_0$ is at most $A_*/2$. Each forced type then occurs on at most $A_*/2$ free arcs. Consequently the total number of triples over all free arcs is at most $A_*W/2$, by using the larger bound on at most half the terms and the smaller bound on the rest, padding with zeros if needed. The probability of a specified ordered triple of distinct images is $1/[N(N-1)(N-2)]$. Adding the ordinary coincidence expectation and multiplying by $N$ gives
$$
 C_{\mathrm{free}}\le \frac{A_*b_0}{N-1}+\frac{A_*W}{2(N-1)(N-2)}.  \tag{6}
$$

Always $W\le (D-1)b_0$. When $d\ge2$ and we have a nontrivial tree, every target vertex has positive indegree by minimality. At least $N-k$ free vertices still have positive indegree, since there are no arcs from $u$ to free vertices. Therefore
$$
 \begin{aligned}
 (D-1)b_0-W
 &=\sum_v i_v(D-i_v-o_v)\\
 &\ge D(N-k)-2b_0,
 \end{aligned}
 \qquad W\le (D+1)b_0-D(N-k).                                  \tag{7}
$$
This saving uses both the total degree bound and the orientation of the arcs at the prescribed positions.

For each marked position $s_i$, let $l_i$ be the number of arcs from free vertices into $s_i$. First suppose the marker is a leaf. The extra charge requires that the image of its parent cause the coincidence and that the image of $y$ forbid $x$ at $s_i$. If the parent is $y$ it can move, so there is no extra charge. Otherwise the two images are distinct, and the number of ordered pairs is at most $l_i(h_i-1)$. Indeed for each arc into $s_i$ from the image of $y$, only the other external arcs can cause the coincidence. Choosing the coincident arc first gives the alternative bound $H_i(h_i-1)$, since the arc from the image of $y$ must be different. If the parent is safe, the image of $y$ must also send an arc to the image of the parent, giving the further bound $b_0$. Thus, with the degree-two exception justified below,
$$
 C-C_{\mathrm{free}}\le H+\frac{\sum_i l_i(h_i-1)}{N-1}
             \le H+\frac{(h-k)(D-2)}{N-1}.                     \tag{8}
$$
Both directions of an opposite pair are counted separately.

## 3. Prescriptions on the source side

Unless otherwise indicated, take $x$ from a different component from all the prescriptions. The following details verify independence and the degree bound used in (6). Whenever a choice calls for a leaf with a safe parent at a one-way incidence of $u$, assign the leaf to an out-neighbor of $u$ if its arc points to its parent, or an in-neighbor of $u$ if its arc points from its parent. In either case moving the parent to $u$ avoids that marked arc. A parent with more than one marked neighbor must avoid every marked arc to be safe.

**Isolated $x$.** Use one leaf or isolate in each of $s$ other tree components whenever possible. When there are too few, necessarily $s=m=d\in\{2,3\}$ and there are exactly $m$ tree components. Use the $m-1$ other trees and, if present, the extra component described next. If there is no extra component, choose two leaves in the largest remaining tree. For $m=2$ the tree then has order $n-1$, with $n\ge7$ in the applications. For $m=3$ the remaining two trees together have order $n-1\ge16$. In either case choose two leaves with equal or nonadjacent parents in a tree of order at least five, using one leaf or isolate in the other tree when $m=3$. Any placement of these leaves has independent exposed parents. An isolated marker, when present, can still occupy a largest $h_i$.

**Extra component.** If there are exactly $m$ tree components, then every non-tree component has as many arcs as vertices, by equality in the component count. If one has a leaf, use it. When $x$ is a leaf and the parent of this extra leaf could have large degree, use a position making that parent safe, possible since $d=s\ge2$ and both directions occur at $u$. With isolated $x$ there is no degree restriction, so any position works.

If the non-tree components have no leaf, every vertex in them has total degree two. Each such component is an oriented cycle or a pair of opposite arcs. Use a vertex with one arc in each direction if possible. This gives $H_i=h_i$, and at most one neighbor is exposed since the incidence between $u,s_i$ is one-way. For a degree-two marker, sum the extra ordered pair counts over both incident arcs, even if they share the same other endpoint. In this case the sum in (8) is at most $l_i(l_i-1)+(h_i-l_i)l_i=l_i(h_i-1)$. Otherwise we have an alternating even cycle with at least four vertices. Choose a sink if $l_i\le h_i-l_i$ and a source otherwise. Use the global orientation in which $y\to x$ when that arc exists, and either orientation for an isolated $x$. Then $H_i\le h_i$ and the two neighbors are nonadjacent. The extra pair count is at most $2l_i(l_i-1)$ in the first case and $2(h_i-l_i)l_i$ in the second, both at most $l_i(h_i-1)$. The contribution to the sum of exposed degrees is at most two.

**No isolates.** Write $t_1,\ldots,t_m$ for the orders of the $m$ smallest trees in increasing order. One leaf in tree $i$ contributes at most $t_i-2$ to the exposed degree sum. Two or three leaves in one tree of order $t_i$ whose set of parents is independent contribute at most $t_i-3$ or $t_i-4$, since every remaining arc is counted at most once. A tree of order at least three admits two leaves with equal or nonadjacent parents except for the four-vertex path. Indeed take siblings or the ends of a diameter of length at least four. A tree of diameter three with no siblings is that path. For a single leaf in a nonstar tree of order $t$, the contribution can be bounded by $t/2-1$, since two distinct leaf parents have degree sum at most $t$.

* For $s=0$ there is nothing to prescribe. For $s=1$ use the smallest tree. For $s=2,m\ge4$ or $s=3,m\ge6$, use one leaf in each of the $s$ smallest trees. The sum of the first $s$ tree orders is at most $sn/m$. In all these nonempty cases $sn/m-2s\le(N-m)/2$, as $m\ge2s$ and $n\ge2m$.
* When $s=2,m=3,d=2$, use the two smallest trees. Both directions occur at $u$ by the pure-vertex reduction. If the two leaves have opposite orientations then both parents can be made safe. Otherwise permute the leaves so only the parent in the smaller tree is exposed. The exposed contribution is at most $t_1-2\le(n-6)/2$. When $s=2,m=3,d=3$, use two leaves in the first tree when possible. Otherwise $t_1=2$ or it is a four-vertex path. Take one leaf there, of contribution zero or one, and another in the second tree. Since $t_2\le(n-t_1)/2$, the bound is again $(n-6)/2$.
* When $s=m=2$, both directions occur at $u$. Use two leaves of the first tree when possible, contributing at most $t_1-3\le(n-5)/2$. For a four-vertex path one parent can be made safe by permuting the leaves, leaving at most one exposed vertex of remaining degree one. If $t_1=2$ and $t_2\ge3$, use one leaf of the first tree and two leaves of the second, one of the latter being $x$ and the other prescribed with a safe parent. Even if this parent equals $y$, it is safe. The other prescription has a parent of remaining degree zero. If both trees have order two use the rule for all-edge components below.
* For $s=3,m=4,5$, use a pair in one of the first two trees, and a singleton in the other, if possible. Their contribution is at most $t_1+t_2-5\le(n-m-4)/2$. Otherwise each of the first two trees is an edge or a four-vertex path. Use a pair in the third tree if possible and one leaf in the first. Since $t_3\le(n-t_1-t_2)/(m-2)$, the contribution is at most $(n-m-4)/2$. If no such pair exists use one leaf in each of the first three trees. Each four-vertex path contributes one and adds two vertices to the minimum order $2m$, so the bound follows.
* For $s=m=3$, all three target incidences are one-way and both directions occur. Thus even on a four-vertex path we may use a pair of leaves. Allocate a suitable one-way target incidence to the first leaf so that its parent is safe. The remaining parent contributes at most one. If $t_1=2$ or the first tree is a four-vertex path, take a singleton there and a pair in the second tree when $t_2\ge3$. The bound follows from $t_2\le(n-t_1)/2$, with the possible pair on a four-vertex path contributing at most one. If $t_1=t_2=2<t_3$, use a singleton in each of the first two trees, and choose $x$ and a leaf with a safe parent in the third. Otherwise, when the first tree admits an independent pair of parents and $t_2\ge3$, use that pair and a single leaf of the second tree if it is a nonstar. The contribution is at most $t_1+t_2/2-4\le(n-7)/2$. For a star of order $t_2\ge4$, use three leaves of that star with contribution at most $t_2-4\le(n-7)/2$. When $t_1=t_2=3$, a pair and a singleton contribute at most one.

If $s=m$ and all of the first $m$ trees are single edges, take $x$ in an extra tree if present, prescribing one leaf from each of the edges. Otherwise take $x$ in one edge, prescribe one leaf from each other edge, and use the extra component above. The exposed degree bound holds immediately for $m=3$, since $n\ge14$ after the degree caps, and for $m=2,n\ge9$. For $m=2,d=2$ the caps and average degree force $n\ge7$. At $n=7$ the three remaining vertices cannot form an alternating even cycle, so the contribution is at most one. At $n=8$, if the contribution is two then $a_0\le A_*-1=2$, $N=5$, $D=3$. Even if both free arcs force the same move, their triple count is at most
$$
 2\max(P,L)\le \tfrac32 W+\tfrac12(D-1)b_0.
$$
The extra term divided by $(N-1)(N-2)$ is at most the saving $b_0/(N-1)$ on ordinary coincidences. Thus (6) remains valid.

## 4. Completing the proof for $m\ge3$

Use $D=q$ unless specified otherwise. Replace $m$ in the free source bounds by any indicated $M\le m$. This only increases (5) with the source count bound, or (6), before we substitute upper bounds for $b_0,W$.

**An isolate is reserved.** Put $M=\min(m,4)$. Place isolated markers at the largest external degrees as in Section 3. We have
$$
 C\le \frac{(N-M+1+l)(K-\max(c_0,h))}{N-1}
 +\frac{(s-l)h}{\max(1,s)}.                                     \tag{9}
$$
The expression is affine in $l$, so check $l=0,s$. At zero the first factor $(N-M+1)/(N-1)$ is below one. Since $h\le3q<2N$ and $K\le2N$, using $K-h$ for the second factor gives strictness. At $l=s$, for $s\le1$ the numerator of the first factor is at most $N-1$, and $K-c_0<2N$. For $s=2$ use $K-c_0\le2N+2-q$, and for $s=3$ use $K-c_0\le2N+1-q$. If $M=4$ the respective source counts are at most $N-1,N$ and $q\ge4$. If $M=3$ they are at most $N,N+1$ and $q\ge5$ by (1). These bounds all give $C<2N$, including $(N+1)(2N-4)<2N(N-1)$.

**A leaf is reserved.** Put
$$
 Z=2(N-1)(N-2),\qquad F_0=(N-M)(2N-5+D),\qquad F_1=(N-M)(2N-3+D).
$$
For $d\le1$, (6) and (8) give
$$
 ZC\le F_0 K+h\bigl(Z-F_0+2(N-2)(D-2)\bigr).                  \tag{10}
$$
For $d\ge2$ use (7) as well. Substitute $b_0\le K-h$ and $H\le h$. The coefficient of $k$ is $(N-M)D-2(N-2)(D-2)\le0$ since $D\ge4$. We obtain
$$
 ZC\le F_1 K-(N-M)DN+h\bigl(Z-F_1+2(N-2)(D-2)\bigr).          \tag{11}
$$
The following table bounds $K$ by $2N+c-q$ and $h$ by $H_*$, using (3) except where indicated. The coefficients of $h$ are positive. In (10) it is $(D+1)N-D-3$ for $M=3$, and in (11) it is $(D+2M-7)N+(M-4)(D-3)$.

| Row | Range | Bound | $M$ | $c$ | $H_*$ | $N_0$ | $q_0$ |
|---|---|---|---:|---:|---|---|---:|
| A | $d\le1$ | (10) | 3 | 2 | $q-1$ | $3q-2$ | 4 |
| B | $d\ge2,m\ge4$ | (11) | 4 | 4 | $3q-3$ | $4q-4$ | 4 |
| C | $d\ge2,m=3,s\le2$ | (11) | 3 | 3 | $2q-2$ | $3q-3$ | 4 |
| D | $m=d=s=3,q\ge6$ | (11) | 3 | 4 | $9+q/3$ | $3q-4$ | 6 |

Row D uses (4), since $2b/n-3=1-(2q+2)/n\le1/3$. Set $u_0=q-q_0$, $v_0=N-N_0$, both nonnegative. The margin between $2NZ$ and the indicated upper bound, multiplied by three for row D only, expands as $P_0+P_1v_0+P_2v_0^2$. In the following table $x=u_0$.

| Row | $P_0$ | $P_1$ | $P_2$ |
|---|---|---|---|
| A | $357+216x+31x^2$ | $93+29x$ | $6$ |
| B | $324+212x+56x^2+8x^3$ | $99+45x+6x^2$ | $6+x$ |
| C | $138+119x+41x^2+6x^3$ | $51+29x+5x^2$ | $4+x$ |
| D | $171+662x+284x^2+33x^3$ | $177+124x+20x^2$ | $12+3x$ |

The only remaining row has $m=d=s=3$ and $q=4,5$. At $n=14,15,16$ the sharper cap gives $D=4$. Every degree is three or four, and at most $2b-3n\le4$ vertices have degree four. Some degree-three vertex has at most one degree-four neighbor, since there are at most 16 such adjacencies and at least ten degree-three vertices. Take it for $u$. If $s<3$ use row C. Otherwise, using $h\le7,K\le2N$ in (11) gives margin at least $2N^2-19N+7>0$ for $N\ge10$. At $n=17$, (4) gives $h\le10$. Substitute $D=5,N=13,K=25$ in (11) to get margin at least 14. This proves $C<2N$ throughout.

## 5. The case $m=2$

### 5.1. The source has an isolate

Let $l$ now be the total number of isolates of $A$, and recall $a=n-2$, $b=2n-q-1$, $\Delta(B)\le n-q$, $d\le2$. We first give several direct small-order arguments. They also handle orders where too few vertices would remain for a repair estimate.

If the underlying source edges form a star, packing is immediate. For $l\ge2$, assign the center to $u$ and use isolates for all its neighbors in $B$. For $l=1$ the $n-2$ edges have no opposite pairs. If all point the same way relative to the center, use a target vertex with that semidegree at most one by averaging. For a mixed star choose $u$. If there is a bidirected neighbor, place the isolate there. If there are two one-way neighbors, the isolate can take one and an appropriately directed leaf the other. Fewer neighbors are easier.

**Product equalities.** We use the following facts. At expected coincidence count exactly one, the existence of a bijection with at least two coincidences suffices, since otherwise the nonnegative integral count cannot average one and be always positive. In particular this applies when both graphs contain two arcs with disjoint endpoints. Any simple underlying graph with no two disjoint edges is supported on a star or a triangle. Indeed if two edges meet, every other edge meets both, and an edge avoiding their common vertex forces a triangle. On three vertices, four directed arcs include a pair with common tail, a pair with common head, a pair of opposite arcs, and a directed path of length two with distinct ends. The latter claim follows by taking an orientation of the triangle if present, or the two opposite pairs on a path otherwise.

When there are enough isolates, match them to successively maximum-degree target vertices. A remaining target with $b'$ arcs on $p'$ vertices loses at least $\lceil2b'/p'\rceil$ arcs at the next step. The map $z\mapsto z-\lceil 2z/p^{\prime}\rceil$ is nondecreasing on the integers for $p^{\prime}\ge2$, because the ceiling rises by at most one per step. We can therefore iterate upper bounds as in the following table.

| $n$ | isolates used | remaining target arcs | remaining order |
|---|---:|---:|---:|
| 5, 6 | 1 | 4, 5 | 4, 5 |
| 7, 8 | 2 | 4, 5 | 5, 6 |
| 9 with $\Delta(B)\ge4$ | 2 | 6 | 7 |
| 6, 7, 8 | 3 | 1, 2, 3 | 3, 4, 5 |
| 9, 10, 11 | 5 | 1, 2, 3 | 4, 5, 6 |

The last two rows give a strict product bound. In the first three rows the bound is at most equality. In equality cases the residual maximum target degree is at most three, by the last greedy removal. For example, at $n=7,8$ the first removal costs at least three and the second can cost at most three if equality holds. Thus the target cannot be a star. If it has no disjoint pair, it must be on a triangle with exactly four arcs by the degree cap. The residual source has at least two arcs sharing a vertex, and the four-arc observation provides two coincidences.

If the source has no disjoint pair and is not a star, it is on a triangle, so the last two rows suffice except at $n=5$. At $n=5$ the only remaining source is an oriented triangle and two isolates. It has a directed path of length two. The original target has one as well. Otherwise every vertex with both semidegrees positive lies in an isolated opposite pair, with all other arcs going from sources to sinks, giving at most six arcs on five vertices instead of seven. At least four target vertices have degree three, since the degree sum is 14 and the maximum at most three. Delete one of degree three outside the path for an isolate. Align the two paths to give two coincidences in the product equality. This settles all entries in the table.

**Using the reserve.** We may now take $n\ge7$. If $s=0$, (5) gives $C\le b=2N+1-q<2N$. For $l=1$, prescribe only active (nonisolated) vertices as in Section 3. Then $a_0\le N-1$, so $C\le K$. This is strict enough for $s=1$ since $q\ge3$, and for $s=2$ unless $n=7$, where $K=2N=8$. At that order a degree-two prescription gives a saving of one source arc, or if $b_0=0$ use $H\le2(D-1)\le6$. With two leaf prescriptions we can ensure at least one exposed parent. Choose the assignment of two leaves in distinct components, or use a pair with equal or nonadjacent parents in the sole remaining tree of order six if there is no other component. If there is another component, its leaf or the degree-two rule is available. Both directions occur at $u$. When $j=0$, choose a marked leaf $z_i$ whose own incidence would cause a coincidence if its parent moved to $u$. A shared parent need only have one such incidence. By the pure-vertex reduction the opposite incidence at $s_i$ exists and must meet the free set. Thus $H_i\le h_i-1$, giving $H<h$. When $j>0$, $b_0<K-h$. Either gives strictness.

For $l\ge2$ the table leaves only $n\ge9$, with $\Delta(B)=3$ at $n=9$. When $s=1$, use a second isolate as marker. Then $N=n-2$, $a_0=N$, and $b_0\le b-d<2(N-1)$ for $n\ge10$, also for $n=9$ since then $d=2$ by the degree sum. This suffices in (5).

Suppose $s=d=2$, and put $c_*=h+j\ge1$. For $l=2$ use one isolated and one active marker, giving the active one the smaller $h_i$. If there is no leaf, the $n-2$ active vertices all have degree two by averaging, so the cycle rule in Section 3 supplies the active marker. Otherwise use any leaf. Now $a_0\le N$, hence
$$
 C\le N(K-c_*)/(N-1)+\lfloor c_*/2\rfloor .
$$
The bound decreases with $c_*$. It is less than $2N$ already for $c_*=1$ at $n\ge10$. At $n=9$ all vertices except $u$ have degree three by the degree sum. Thus $c_*\ge2$, and the bound at two is $59/5<12$.

For $l\ge3$ use two isolated markers. Here $a_0=N+1$, so we need
$$
 (N+1)(K-c_*)<2N(N-1).
$$
This holds for $n\ge12$ even at $c_*=1$, by $q\ge6$. It also holds at $n=10,11$ when $c_*\ge2$ and at $n=9$ when $c_*\ge3$. In the remaining cases the three vertices $\{u\}\cup S$ form an isolated component with three arcs at $n=10,11$ or four arcs at $n=9$. Indeed for $n=10,11$ their coverage is three and all have degree at least two, forcing every covered arc to be internal. For $n=9$ their degrees are $2,3,3$ and coverage is four, with the same consequence.

It suffices to map to this triple one isolate and two vertices of $A$ with at most one arc between them that together cover at least five arcs. The triple admits the single arc since it has a missing incidence. The remaining product is at most $(n-7)(b-3)<(n-3)(n-4)$ for these orders. Here is the required source pair. We have $3\le l\le4$ by the table, so there are at least five active vertices and their degree sum is $2(n-2)>2(n-l)$. If the maximum degree is at least five, pair a maximum vertex with an isolate and use one more isolate. For degree four choose a nonadjacent active vertex if available. Otherwise exactly four others are active and every incidence with them is single, so take any endpoint of a residual arc. If the maximum is three, the number of degree-three vertices exceeds the number of degree-one vertices by $2(l-2)\ge2$. Two degree-three vertices suffice unless all such pairs are bidirected. There can then be only two degree-three vertices, each with at most two distinct neighbors, and no degree-one vertices. Pair one of them with a nonadjacent degree-two vertex. This completes the isolated case.

### 5.2. The source has no isolate

Use the degree caps from Section 1, and write
$$
 z=2(N-1),\qquad f=2N-5+D,\qquad B_*=2Nz-fK.
$$
The elementary bound on $W$ in (6) gives $z C_{\mathrm{free}}\le f b_0$, since $A_*=N-2$.

**At most one neighbor.** When $d=0$, use $D=n-q+1$ except for $n=5,7,9$, where use $n-q-1$. It suffices that $B_*>0$.

When $d=s=1,t=2$, put one endpoint of the edge component at $s_1$, choosing the orientation with $H_1\le h/2$. The extra ordered pair count is at most $H_1(h-1)$. Here $D=n-q$ except that we use $n-q-1$ at $n=5,7,9$. In particular
$$
 zC\le f(K-h)+h(N-1+h-1)\le fK,
$$
because $h\le D-1$ and $N\ge3$. Again use $B_*>0$.

For $d=s=1,t\ge3$ use $D=n-q-1$. If the prescribed parent is safe, the bound in (8) and the further bound on its pair count give
$$
 zC\le fK+h(z-f)+2\min(K-h,h(h-1)),\qquad 0\le h\le D-1.     \tag{12}
$$
If the parent is exposed and $h\ge1$, then $H_1\le h-1$. Indeed the incidence at $u$ uses the same direction relative to $s_1$ as the coincidence being counted, and the opposite direction occurs at $s_1$ by minimality. Thus
$$
 zC\le fK+h(z-f)-z+2(h-1)^2.                                    \tag{13}
$$
The right side is convex in $h$, so check $h=1,D-1$. At one the right side is $fK-f$. At $h=0$ use $zC\le fK$ separately.

If $d=2,s=1$, take $D=n-q-1$ and $h\le D-2$. Use
$$
 zC\le fK+h(z-f+2(D-3)).
$$
Check both endpoints. The margin table below shows that in all these cases $C<2N$.

**Two neighbors.** Here $d=s=2,D=n-q-1$, and $n\ge7$ by the average degree. Both directions occur at $u$, and every target vertex has positive indegree and outdegree. By (4),
$$
 h\le4+D(2b/n-2)<4+D,
$$
so $h\le D+3$. Unless in the four-vertex path exception below, we can arrange
$$
 H\le h-\mathbf1_{j=0}.                                        \tag{14}
$$
Only $j=0$ needs proof. Each $h_i\ge1$. If there is a prescription from a two-vertex tree, choose the orientation giving $H_i\le h_i/2$, even if the other leaf must be made safe. Otherwise we use the pair of leaves in the first tree. We can arrange for one to have an exposed parent by permuting them, whenever the two parents are equal or nonadjacent. Choose a marked leaf whose own incidence witnesses the failed move of its parent to $u$. As for (13), the opposite incidence at that position goes to the free set since $j=0$, giving $H_i\le h_i-1$.

If the first tree is the four-vertex path, first permute its leaves to leave at least one safe parent. If (14) fails, we must have $j=0,H=h$, and both parents are safe. Both external sets of incidences are then one-way, opposite to the corresponding arcs at $u$ relative to the marked positions. The leaves have opposite directions. Interchanging their two images makes $H=0$, leaving two adjacent exposed parents. The single arc between them is their only free incidence. Count a cost of two if it coincides. All other free arcs have both endpoints safe, so the elementary triple bound works for them alone. The exceptional arc contributes at most $2b_0/(N-1)$ to $C$. Each of the other at most $N-3$ free arcs uses the smaller triple count $\min(P,L)\le W/2$. As $h\ge2$, we obtain
$$
 z(N-2)C\le \big((N-3)f+4(N-2)\big)(K-2)<2Nz(N-2)             \tag{15}
$$
by the margin table below for $n\ge8$. This settles the exception.

In the other cases use (6)–(8) with (14). Since $z=2(N-1)$,
$$
 \begin{aligned}
 zC &\le (2N-3+D)(K-h-j)-D(N-k)\\
    &\hspace{12mm}{}+z(h-\mathbf1_{j=0})+2(h-k)(D-2)\\
    &\le (2N-3+D)K-DN+(D-3)(D+3)\\
    &\hspace{12mm}{}+(4-D)_+\,2(D-1)-z.
 \end{aligned}                                                   \tag{16}
$$
Indeed $2N-3+D\ge z$, $D\ge3$, $h\le D+3$, and $k\le h\le2(D-1)$. The final bound is strictly below $2Nz$ for $n\ge8$.

At $n=7$, $N=4,D=3,K=8$. By (6) with the elementary bound, (8) and (14),
$$
 C\le8-j-\mathbf1_{j=0}+(h-k)/3.
$$
If $j\ge1$, then $h\le4-2j\le2$, as required. If $j=0$, we have $k\ge1$ by the mandatory outgoing incidence at the position receiving an arc from $u$. Thus equality at eight requires $h=4,k=1$. But then $b_0=4$, so (7) yields $W\le16-9=7<8=(D-1)b_0$. The strict saving proves $C<8$.

### 5.3. Margins for the leaf reserve

Here is a hand check of the arithmetic in Section 5.2. Write $x=q-4$, so $n=2q+r$, $r=0,1$. In the first two rows initially use $D=n-q+1$ and $D=n-q$ respectively, before the improvements at small odd orders. In the other rows use $D=n-q-1$. The table gives the margin of the relevant upper bound from $2Nz$, or from $2Nz(N-2)$ for (15).

| Bound tested | $r=0$ | $r=1$ |
|---|---|---|
| $d=0$, margin $B_*$ | $14+7x+x^2$ | $3+4x+x^2$ |
| $d=1,t=2$, margin $B_*$ | $10+5x+x^2$ | $2x+x^2$ |
| $d=2,s=1$, $h=D-2$ | $30+12x$ | $23+7x$ |
| $d=1,t\ge3$, margin $B_*$ | $20+8x+x^2$ | $12+5x+x^2$ |
| (13) at $h=D-1$ | $28+10x$ | $19+5x$ |
| (15) | $44+54x+20x^2+2x^3$ | $39+40x+15x^2+2x^3$ |
| (16) before the $(4-D)_+$ term | $13+6x+2x^2$ | $4+4x+2x^2$ |

For $d=2,s=1$, the coefficient of $h$ is $D-3\ge0$. In (16) for $n\ge8$ the only correction to the table is subtracting four at $n=8$, leaving nine. For $q\ge4$ the only zero in the table is the second row at $n=9$, where using the sharper cap $D=4$ gives margin 12. At $n=5$ the degree cap contradicts the average degree. At $n=6$ only the first two rows are possible, both positive at $x=-1$. At $n=7$ the cap forces $d=2$ because $2b=20$ and $D=3$. For $s=1$ the third row is positive, and $s=2$ was checked separately.

For (12), $z-f=3-D\le0$ in the possible cases. For $h>0$ the margin is strictly larger than $B_*-2K$, since the minimum in (12) is at most $K-h$. Direct expansion gives $B_*-2K=x^2+2x$ for even orders and $B_*-2K=x^2-x-12$ for odd orders. This suffices for all even orders and for odd orders with $q\ge8$. For odd orders with $q=4,5,6,7$, substitution of the integers $0\le h\le D-1=q-1$ into (12) gives minimum margins $3,4,14,24$, respectively. The case $h=0$ in general uses the fourth row of the table.

Thus in every remaining case the expected cost is below two. This contradicts minimality and completes the proof.

## 6. Reproducible checks

All estimates in the proof can be checked by hand. The [checker](verify.py) uses exact coefficient comparisons for the polynomial identities and rational arithmetic for the finite bounds. It also tests the exchange on all 4,096 labeled digraphs of order four, computes repair costs for 20 explicit families, and checks 56 sharp obstructions through order 17. For each obstruction it verifies a packing after each single-arc deletion from the target. The obstructions themselves do not pack. See [the check descriptions](scope.md) for coverage and commands. The graph examples are illustrations, separate from the proof for general orders.

## 7. Sharpness

For completeness the standard obstruction recalled by [Cisiński and Żak, p. 22](https://arxiv.org/pdf/2612.18481v1#page=22) gives the other direction. Take $m$ inward stars of orders $q,q+1$ distributed to sum to $n$. The target has all $n-1$ arcs out of one vertex and $n-q+1$ arcs into it. Its size is $2n-q$. Only a star center could map to that vertex, requiring at least $q-1$ distinct missing in-neighbors, but there are only $q-2$. This demonstrates sharpness of the target bound.
