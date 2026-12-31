# The non-matching complex at the perfect-matching threshold

Let $H$ be a finite loopless graph on $2n$ vertices, $n\ge2$. Parallel edges are distinguished. Let $X(H)$ be the complex of edge sets that contain no perfect matching, equivalently $I_n(L(H))$. Write $L$ for the Leray number over any fixed field, $C$ for the collapsibility number, and $R$ for the least dimension of a realization as a nerve of convex sets. We use [Wegner's inequalities](https://physics.mff.cuni.cz/wds/proc/pdf08/WDS08_132_i4_Tancer.pdf#page=1) $L\le C\le R$.

Suppose $H$ has a perfect matching. Discard edges in no perfect matching to get $H_0$, on the same vertex set. Let $c$ be the number of components of $H_0$. A **tight cut** meets every perfect matching exactly once. Split each component along nontrivial tight cuts until none remain, retaining parallel edges. Write $b$ for the number of nonbipartite terminal pieces (bricks). Call a piece **Birkhoff–von Neumann** if its perfect matching polytope is defined just by nonnegativity and the equations setting the sum at each vertex equal to one.

**Theorem 1.** If every brick is Birkhoff–von Neumann, then
$$
              L(X(H))=C(X(H))=R(X(H))=2n-c+b-1 .
$$
For $H=H_0$ the complex is homotopy equivalent to $S^{2n-c+b-2}$. In particular, for **every bipartite graph with a perfect matching** the three numbers are $2n-c-1$. For a graph without a perfect matching the complex is a simplex.

There is a formula for the homotopy type even without the hypothesis on the bricks. If $P$ is a polytope in the nonnegative orthant, let $D(P)$ denote the order complex of its nonempty proper faces that contain a point with every coordinate strictly positive. The vertices of this complex are those faces and its simplices are chains under inclusion. Use the simplicial convention that the order complex of the empty poset is $\{\varnothing\}=S^{-1}$, the unit for join.

**Theorem 2.** Suppose $H=H_0$. With $P_B$ the perfect matching polytope of a brick $B$ of the decomposition, one has
$$
                X(H)\simeq S^{2n-c+b-2} * \mathop{*}_{B} D(P_B).
$$
In particular, the full complex has zero reduced homology below $2n-c+b-2$. In that degree its reduced homology is one-dimensional if every brick is Birkhoff–von Neumann, and zero otherwise. For a connected graph split along a nontrivial tight cut into $H_1,H_2$, the formula gives
$$
                X(H)\simeq X(H_1)*X(H_2).
$$
The conclusions concern the full complex on allowed edges. Every discarded edge is a cone vertex of $X(H)$, so a single one makes the full complex contractible. Removing all such vertices preserves each of the three numerical invariants whenever Theorem 1 applies.

## 1. A geometric calculation

Let $\mathcal A$ be a nonempty family of $n$-sets covering a ground set of size $N$. Let $X$ consist of the sets containing no member of $\mathcal A$. Set
$$
 P=\operatorname{conv}\{\mathbf 1_A:A\in\mathcal A\},\qquad
 d=\dim P,\qquad r=N-d.
$$
Suppose $r\ge2$. We claim that
$$
                         X\simeq S^{r-2}*D(P).                 \tag{1}
$$

Use the simplex $\Delta=\{x\ge0:\sum_i x_i=n\}$. The face on a nonempty set $S$ meets $P$ exactly when $S$ contains a member of $\mathcal A$. Indeed a zero in a convex combination of nonnegative vectors is zero in every summand of positive weight. Thus $X$ consists of the faces of $\Delta$ disjoint from $P$.

First, $|X|\hookrightarrow\partial\Delta\setminus P$ is a homotopy equivalence. Starting with $|X|$, adjoin $T\setminus P$ for every proper nonempty face $T$ meeting $P$, in order of increasing dimension. Its attaching set is $\partial T\setminus P$. If $T\subseteq P$ this step does nothing. Otherwise choose $p\in T\cap P$. For $x\in T\setminus P$ extend the ray from $p$ through $x$ up to its last point in $T$. This projection is continuous even for $p\in\partial T$. In simplex coordinates of total one its endpoint is
$$
         p+\frac{x-p}{\max_{j:p_j>0}(1-x_j/p_j)}.
$$
The denominator is positive by equality of the coordinate sums. The segment from $x$ to the endpoint misses $P$ by convexity. It stays in the boundary if $x$ starts there, since a coordinate zero at $x$ either forces $x$ to be the endpoint or remains zero. Thus the projection and the inclusion are homotopy inverses on the attaching pair.

For clarity, the gluing in this argument can be done with finite simplicial complexes. Triangulate $\partial\Delta$ compatibly with its faces and $P\cap\partial\Delta$, for example by cutting with all the defining hyperplanes first and then subdividing. In the barycentric subdivision, deletion of the vertices belonging to $P$ gives a deformation retract of the complement by renormalizing the remaining weights. These retractions restrict to every union of the original faces. At each attachment the inclusion on the resulting subcomplexes is therefore a homotopy equivalence and a cofibration, so gluing it in preserves homotopy type.
Take the average $p_0$ of the generating points. It is in the relative interior of $P$ and in the relative interior of $\Delta$ by coverage. If $d=0$ then $P$ is a point, $X=\partial\Delta$ and (1) follows. Otherwise project radially from $p_0$ onto the unit sphere in the direction space of $\Delta$. The image of $\partial P$ is the equatorial sphere of the $d$-dimensional direction space of $P$. The whole sphere is its join with the unit sphere in the orthogonal complement, which has dimension $r-2$ as a sphere. In this description the removed set $P\cap\partial\Delta$ lies entirely in the equator, where it corresponds exactly to
$$
                 U=\{x\in\partial P:\text{some }x_i=0\}.
$$
Indeed, the ray to such a point reaches the boundaries of both convex sets simultaneously.

Triangulate the equator by the barycentric subdivision of $\partial P$ transported by the radial homeomorphism. The union $U$ of the coordinate zero faces is a subcomplex and becomes induced in this subdivision. Give the complementary sphere any finite triangulation and take the join. Deleting the vertices of $U$ again gives a deformation retract of the complement. On the equator the remaining vertices correspond exactly to the faces in $D(P)$, since a face has a strictly positive point precisely when its barycenter is strictly positive. This proves (1).

The poset defining $D(P)$ is empty exactly when
$$
                     P=\operatorname{aff}(P)\cap\mathbb R^N_{\ge0}.       \tag{2}
$$
For the forward direction, a nonnegative point of the affine hull outside $P$ would give a strictly positive first boundary point along the segment from $p_0$ to it. Conversely under (2) every strictly positive point in $P$ is relatively interior.

Under (2) there is an explicit convex representation. Write $\operatorname{aff}(P)=\{x:Ax=b\}$ with $A$ of full row rank $r$. We have $b\ne0$ since every point of the affine hull has coordinate sum $n$. The affine space $b^\top y=-1$ has dimension $r-1$. In it take the halfspaces $A_i^\top y\ge0$, one per column $A_i$ of $A$. For a set $S$, the system of these inequalities for $i\in S$ is feasible exactly when $b$ is outside the cone of the corresponding columns, by Farkas' lemma. By (2) that is equivalent to the face on $S$ missing $P$. This realizes $X$, and (1) gives
$$
                      r-1\le L(X)\le C(X)\le R(X)\le r-1.              \tag{3}
$$
Extra cone vertices can be realized by copies of the whole space, while the induced original complex still certifies the lower bound.

## 2. Full-support faces at a tight cut

For each allowed-edge graph use its perfect matching polytope, in coordinates indexed by its edges. We call a nonempty face **full-support** if it contains a strictly positive point, or equivalently if every edge occurs in a matching of the face. Include the whole polytope in the poset $\mathcal F^+(P)$ of full-support faces. The order complex after removing its greatest element is $D(P)$.

Suppose $H=H_0$ is connected and splits at a nontrivial tight cut $T$ of size $t$. Contract each shore in turn, removing loops, to obtain the two graphs $H_1,H_2$. A perfect matching restricts to a perfect matching on each side, with the same edge of $T$. Conversely any such pair combines to a perfect matching. Both contractions are matching-covered since all original edges are allowed, and each matching in one can be combined with a matching in the other because each cut edge occurs there. With $P_i=P(H_i)$,
$$
                 P(H)=\{(x_1,x_2)\in P_1\times P_2:
                                  x_1|_T=x_2|_T\}.                       \tag{4}
$$
We identify the repeated coordinates. To prove the nontrivial inclusion, express $x_i$ as expectations of random matchings. Choose a common cut edge according to their common distribution. Given that edge, choose the two matchings independently from the conditional distributions and combine them.

The same formula with $P_i$ replaced by full-support faces $F_i$ produces a full-support face of (4). It is a face by restriction of supporting equations. It projects onto each $F_i$ because each matching there can be paired at its cut edge. In particular all edges occur. Conversely, take a relative interior point of any full-support face of (4). Its two projections are strictly positive. Let $F_i$ be the minimal faces of $P_i$ containing the projections. The point is relatively interior to $F_1\times F_2$, hence relatively interior to its intersection with the cut equations. The latter face must equal the given face. Projections and intersection thus give inverse order isomorphisms
$$
              \mathcal F^+(P(H))\cong\mathcal F^+(P_1)\times\mathcal F^+(P_2).
                                                                    \tag{5}
$$
For a disjoint union of graphs the same statement follows immediately by taking the ordinary product of polytopes.
For finite posets $Q_i$ with greatest elements, let $D_i$ be the order complex of the proper part obtained by deleting just the greatest element. Deleting the greatest element of $Q_1\times Q_2$ gives an order complex homeomorphic to $D_1*D_2$. Indeed each chain in the proper part misses the top in at least one coordinate, as seen at its largest member. The standard staircase triangulation of a product of two simplices identifies the realization of an order complex of a product with the product of the two realizations, compatibly with subposets. It subdivides each product of chains by all interleavings of their steps. Hence the required space is
$$
          (|D_1|\times\operatorname{cone}|D_2|)
          \ \cup\;
          (\operatorname{cone}|D_1|\times|D_2|),
$$
a model of the join. If either $Q_i$ is a singleton, the corresponding factor simply drops out. Iterating (5) therefore expresses $D(P(H))$ as the join of the corresponding complexes of the terminal pieces.

## 3. Dimension and terminal pieces

For completeness we derive the dimension count, which in the connected case is the [classical perfect matching polytope formula](https://arxiv.org/pdf/2511.03863#page=5), equation (3) there. In (4) each projection to the cut coordinates maps onto the entire $(t-1)$-simplex. The equality therefore imposes exactly $t-1$ independent affine restrictions on the product of the affine hulls. This is also the dimension drop for the polytopes since the average of the matchings of $H$ projects to relative interior points on both sides. Every matching on each side occurs in that projection. Thus with $N_i=|E(H_i)|$ and $r_i=N_i-\dim P_i$,
$$
        N=N_1+N_2-t,\qquad r=r_1+r_2-1.
$$
The vertex counts satisfy $|V(H)|=|V(H_1)|+|V(H_2)|-2$.

On a connected terminal piece $J$, the affine hull is given by the vertex equations. Indeed by [Edmonds' perfect matching polytope theorem](https://arxiv.org/pdf/2511.03863#page=2), equation (1) there, the other inequalities are nonnegativity and the odd cut inequalities $x(\delta(U))\ge1$. At the average of all perfect matchings the first are strict. Each nontrivial odd cut inequality is strict since the piece has no nontrivial tight cut. Trivial odd cuts are vertex equations. This proves the affine hull assertion. The equations have rank $|V(J)|-1$ in a bipartite piece and $|V(J)|$ otherwise. A row dependence assigns opposite values at adjacent vertices, so a value at one vertex propagates uniquely and must vanish around an odd cycle.

For a bipartite piece, (2) holds. In an odd shore the two bipartition classes differ in size, so subtracting the two sums of vertex equations over the shore shows that the nonnegative total on the cut is at least one. For a nonbipartite piece, (2) is exactly the Birkhoff–von Neumann condition. This argument covers a terminal piece consisting of two vertices joined by one or more edges as well.

The dimension recurrence now gives $r=2n-1+b$ on a connected graph and $r=2n-c+b$ on all the components together. In particular $r\ge n\ge2$. Joining the terminal complexes in (1) proves Theorem 2. The tight-cut identity for $X$ follows from $r=r_1+r_2-1$ and $S^{r_1-2}*S^{r_2-2}\cong S^{r-2}$. Both shores of a nontrivial tight cut have odd size at least three, so the two contractions have at least four vertices each. When every terminal complex is the join unit, (2) and (3) give Theorem 1. When some factor has a vertex, the join of the terminal complexes is nonempty and its $(r-1)$-fold suspension has zero reduced homology through dimension $r-2$.

## 4. Bipartite supports and earlier results

For a bipartite graph $H$ on $2n$ vertices with a perfect matching let $J$ be the ideal generated by the squarefree monomials of its perfect matchings, over any field. For a set of edges $W$ write $H_W$ for the spanning subgraph with edges $W$. By [Hochster's formula as stated by Shan, Lu and Wang](https://arxiv.org/pdf/2609.02621#page=3), Theorem 1 gives the entire multigraded Betti table
$$
 \beta_{i,W}(J)=
 \begin{cases}
 1 & \text{if }H_W\text{ has a perfect matching, every edge of }W
     \text{ lies in one, and }i=|W|-2n+c(H_W),\\
 0 & \text{otherwise.}
 \end{cases}
$$
Here $c(H_W)$ counts components, and multidegrees outside the squarefree ones vanish. When $W$ is empty the ideal has no generator there. For nonempty $W$ without a perfect matching the induced complex is a simplex, and a disallowed edge gives a cone. In all other cases the induced complex is the sphere up to homotopy in Theorem 1. Equivalently in this case $i$ is the dimension of the corresponding perfect matching face.

For simple bipartite graphs, matching-covered supports correspond to faces of the ordinary Birkhoff polytope on the same bipartition. For distinguished parallel edges, the relevant supports give coordinate faces of $P(H)$, with the same dimension formula $|W|-2n+c(H_W)$. The simple-graph correspondence and the cyclomatic rank formula are classical. See [Beniamini and Nisan, Theorem 3.11 and Corollary 3.14.1](https://arxiv.org/pdf/2001.07642#page=12), crediting Billera and Sarangarajan for the face lattice. The sphere and halfspace construction in the absence of full-support proper faces is related to [Ayzenberg, Claim 4.1](https://arxiv.org/pdf/1310.5487#page=7) on Gale diagrams and Alexander duality. The argument above allows non-coordinate facets via the extra join factor in (1).

[Holmsen and Lee, Theorem 1.1](https://arxiv.org/pdf/2003.11270#page=2) bound the Leray number at any matching threshold. [Shan, Lu and Wang, Corollary 2.3](https://arxiv.org/pdf/2609.02621#page=5) give equality $2t-2$ for bipartite graphs containing a cycle of length at least $2t$. At the perfect-matching threshold $t=n$, the exact criterion here is that the allowed-edge graph is connected. This requires no Hamiltonian cycle. No criterion for $t<n$ is assumed.

## Line graphs of maximum degree three

[Separated degree-three vertices](SEPARATED.md) gives an upper bound for simple graphs $H$ with a perfect matching and $\Delta(L(H))\le3$. Under the hypothesis on bricks in Theorem 1, the maximum collapsibility number is exactly $2n-2+\lfloor(n-1)/7\rfloor$. The same maximum holds without that hypothesis for $2\le n\le11$.

## Finite checks

Run [polytope.py](polytope.py) with Python 3.10 or later. It uses only the standard library. The expected output includes all 32,832 labeled simple graphs on four and six vertices. For the 3,270 supports covered by their perfect matchings it compares reduced homology over $\mathbb F_2$ with the prediction from the cut decomposition. It also checks 144 such supports inside four other hosts, including a multigraph and the Petersen graph. These are checks of the homology consequences. The homotopy equivalences and convex representations use the proofs above.

### Output of `polytope.py`

```text
Complete hosts on four and six vertices
allowed supports 3270
cones from disallowed edges 21590
contractible or acyclic supports 870
labeled graphs 32832
nonempty brick factors 1546
support families 32774
tight splits 1230
Additional allowed supports 144
```
