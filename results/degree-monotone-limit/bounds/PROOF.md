# Bounds and a component criterion for degree-monotone path saturation

**Initial bounds.** For fixed k ≥ 7 the arguments below give
\[
 \frac{27}{20} \le \liminf_{n\to\infty} \frac{h(n,k)}n
 \le \limsup_{n\to\infty} \frac{h(n,k)}n \le \frac{25}{16}.
\]
For k = 7 the upper bound improves to 3/2. The lower error in the edge count is O(1), and the upper error is O(k) for n ≥ 15(k−2). The component formula below gives a necessary and sufficient criterion for convergence. The [limit proof](../PROOF.md) shows that its first alternative always holds.

## Background and the ready-vertex test

The question is Žarko Ranđelović, [On the saturation number for degree-monotone paths, §5, Problem 15, p. 12](https://arxiv.org/pdf/2612.26514#page=12). Write q = k−1. We count vertices, orient paths in nondecreasing order of their ambient degree labels and require simple paths. Akbar Davoodi's [Theorem 1.1](https://arxiv.org/pdf/2612.23384#page=2) gives 5/4 ≤ liminf h(n,k)/n ≤ limsup h(n,k)/n ≤ 8/5 for k ≥ 7. His [Lemma 5.1](https://arxiv.org/pdf/2612.23384#page=7) uses a sufficient endpoint condition. The following variant removes the maximum-degree restriction and permits paths activated internally by a single change of degree.

For a vertex x, raise its label alone by one, preserving the edges. Call x ready if there is an increasing path of order q ending at x, or an increasing path of order q+1 anywhere, with the new labels. Call a saturated graph ready if every vertex is ready. A disjoint union of ready saturated graphs is ready and saturated. For a new cross-edge xy, use the certificate of the endpoint of smaller degree, breaking a tie arbitrarily. An internal certificate survives, and an ending certificate can be extended across xy.

There are ready blocks of orders q and q+1. Use the clique on q vertices and the clique on q+1 vertices missing one edge. In the latter block only the ends of the missing edge have smaller degree, and they cannot both occur at the start of an increasing Hamilton path because they are nonadjacent. Adding the missing edge makes a clique. Raising one lower label gives a Hamilton path starting at the other lower vertex and visiting the raised vertex last. Each higher vertex can end a q-vertex clique path. The two block orders are coprime. Consequently for the infimum c of edge/vertex ratios over connected ready saturated graphs, limsup h(n,k)/n ≤ c. Indeed for each fixed block of order b use a fixed nonnegative combination of the two padding blocks for each residue modulo b, then fill with copies.

In any saturated G, all components except possibly one are ready. In fact fix a maximum-degree vertex z. For any vertex x of lower degree nonadjacent to z, a new increasing path upon adding xz either uses xz as its final edge or avoids it. In the former case its prefix certifies readiness. In the latter case the increase of z, now the unique maximum, can be undone, since z if present is last and the preceding vertex has label at most the old maximum. Thus x is ready. For distinct nonadjacent maximum-degree vertices at least one is ready by the same argument, since both are then strict local maxima after insertion and no new increasing step on an old edge is enabled. Any two unready vertices of maximum degree must therefore be adjacent. If any exists choose it as z. This puts every unready vertex in the closed neighborhood of z. Each component is saturated in isolation, since an internal insertion cannot change any other component.

If the exceptional component has order $o(n)$ along a sequence realizing the lower limit, discarding it in the lower bound gives convergence to $c$. A large exceptional component requires a different argument. Even a component with very few unready vertices can contain a positive fraction of the graph. The [reconstruction](../PROOF.md) replaces the parts responsible for the failure of readiness.

## A uniform lower bound for k ≥ 7

**Claim.** For q ≥ 6 and n > q, every saturated graph G has at least (4/3)n − O(1) edges, with an absolute error.

Call a vertex a peak if all neighbors have degree at most its own. Call it deficient if it is a peak that cannot end an increasing q-vertex path in G. For two nonadjacent peaks adding the edge enables no new increasing step on an old edge, and the new edge must be last. Thus for two such peaks of equal degree one must end an original increasing q-vertex path avoiding the other. In particular deficient peaks of degree three form a clique of size at most four. We also use [Davoodi, Lemmas 2.1 and 2.2, pp. 2–3](https://arxiv.org/pdf/2612.23384#page=3). There are no isolates, at most one leaf (with neighbor of degree ≥4), and the vertices of degree two induce isolated vertices and disjoint edges. Call the ends of the latter edges paired. An increasing path ending at a cubic vertex uses at most two lower-degree vertices before entering its component of the graph C induced by cubic vertices. If it has order q, its endpoint must have every cubic neighbor on the path, since any unused one extends it.

Write L for the cubic peaks, E for the other cubic vertices. Write L_i for the peaks with i neighbors of degree two, and F for the vertices in E with two cubic neighbors. Vertices in E have at most two cubic neighbors. A few observations will suffice.

1. A nondeficient vertex v in L cannot be adjacent to a cubic vertex u whose only cubic neighbor is v. Indeed a q-path ending at v must include u, which must be penultimate with at most two predecessors. In particular every nondeficient v in L neighboring E has a neighbor in F. Vertices in L_3 are deficient.

2. Except for O(1) vertices, no v in L_2 has a paired neighbor. Discard deficient v and neighbors of deficient cubic peaks. From the leaf v of C, follow the unique chain through E until it ends or first hits another cubic peak w. If w is adjacent, observation 1 applied to w is a contradiction. Otherwise, if w is reached, write the chain as v,u_1,...,u_t,w with t ≥ 1. Every u_i has precisely its two chain neighbors in C and one higher neighbor. A q-path ending at v and avoiding w must come from within the chain, so has order at most t+1, whereas q ≥ t+2 by the chain itself. A q-path ending at w avoiding v must include u_t, and can only approach it from inside the chain, so satisfies the same impossible bound. This contradicts the peak-pair condition. In the remaining case the whole C-component is a path of order r from v to a vertex in E. If v has a paired neighbor, start with the associated pair, traverse this path and append a higher neighbor. This gives r+3 ≤ q. Yet a q-path ending at v has order at most r+2, a contradiction.

3. We have |L| ≤ 2|F| + 2|L_0| + O(1). For the members of L_1 and L_2 neighboring E use observation 1 and count at most two per vertex of F. A vertex of L_2 with sole cubic neighbor in L has a deficient neighbor by observation 1. Consider now v in L_1 whose two cubic neighbors a,b are in L. They must be adjacent. Otherwise a q-path ending at a and avoiding b must use v penultimately, with at most two predecessors, and likewise with a,b reversed. In this triangle both a and b must be in L_0, apart from the bounded neighborhood of deficient peaks. Indeed if a has no third cubic neighbor, a q-path ending at b must include both v and a, which attach to the rest of C only via b. Its order is at most five. The same holds interchanging a,b. Each vertex in L_0 can be adjacent to at most two of these v, since it also has a neighbor in L_0. Counting two incidences per v gives the claim.

4. At most two paired vertices have a neighbor of degree ≥4. If x is such a vertex, with high neighbor z, then any other peak y of degree ≥3 would make xy impossible to saturate. The increase of x from two to three enables no new increasing step on old edges, and neither does raising y. A new path must end with x,y and has at most the mate of x before them. Thus z is the unique peak of degree ≥3, using existence of a global maximum. Two nonadjacent such x,x' cannot occur, since their insertion enables no new step on old edges, and using the new edge gives at most a mate, the two endpoints and z. Hence all such vertices are pairwise adjacent.

For the count write N = |L|+|E|, H for the number of vertices of degree ≥4, T for the sum of d(v)−3 over these H vertices, and l ≤ 1 for the number of leaves. Assign each paired vertex weight one at its neighbor of degree ≥3, and each isolated degree-two vertex weight one half at each of its two neighbors. This counts each vertex of degree two once. At cubic peaks the total is at most |L|−|L_0|+O(1) by observations 1 and 2. At members of E it is at most |E|−|F|. Indeed a vertex of E with a cubic neighbor has at most one low neighbor, and one in F has none. If a member u of E has no cubic neighbors, it cannot have a paired neighbor x. Add the edge from x to a global maximum z, distinct from u. In the new labels x cannot have a new increasing step into it from u except as the last step of a prefix ending at x, since its other old neighbor has degree two. Thus any new long path must end with x,z. A prefix ending at x can have at most two lower vertices followed by u,x, since u has no cubic neighbor. This is too short. Thus such u has at most two half-weights.

Finally at high vertices the weight is at most (3H+T−|E|)/2 + O(1) by observation 4 and the at least |E| edges from E to high vertices. Altogether
```
n ≤ 2N + (5H + T − |E|)/2 − |L_0| − |F| + O(1)
  ≤ (3/2)N + (5H + T)/2 + O(1)
  ≤ (3/2)(N + H + T) + O(1).
```
The middle estimate uses observation 3, the last uses T ≥ H. As 2(e(G)−n) = N + H + T − l, this proves the claim.

## Upper bounds from three or four degree levels

**Claim.** For every fixed k ≥ 7, h(n,k) ≤ (25/16)n + O_k(1). For k = 7 one has h(n,7) ≤ (3/2)n + O(1).

Put t = q−3 ≥ 3. Make five disjoint cycles of order t, regarded as rows indexed 0,...,4 with columns in the cyclic group of order t. Each cycle vertex c has a private neighbor a(c), and there is one hub per column adjacent to all five cycle vertices of that column. In each column connect the five a-vertices cyclically in row order, subdividing each edge of that five-cycle once. Call these subdivision vertices b. The degrees of b, a, c and the hubs are 2, 3, 4 and 5, respectively. Each of the first three classes has 5t vertices, and there are t hubs. Thus the order is 16t and the size 25t. Every increasing path uses at most one b, one a, one row of c-vertices, and one hub, for order at most t+3 = q.

Here are all the insertion checks, always using the new labels.

* If b is an endpoint, call its two a-neighbors u and v. Follow the other b-neighbor of u, then u,b,v, then the whole row beginning at the cycle neighbor of v. This gives t+4 = k vertices. If the second endpoint is another b, choose the direction so the first vertex does not equal it, since the two possible first vertices are distinct. If the second endpoint is a c, choose the direction so the row avoids it. An a-endpoint of the nonedge can be neither u nor v. The same witness works when only b is raised.
* If a c-vertex x is raised and the other endpoint is not a b, take a different row avoiding the other endpoint and its row if it is an a or c. Start with b,a entering that row, traverse the row ending at the column of x, then use its hub followed by x. The hub itself cannot be the other endpoint, since it is adjacent to x. This gives t+4 vertices and also works for raising x alone.
* For an a-vertex x paired in the insertion with another a-vertex or a hub, traverse the row of its c-neighbor ending at that neighbor, starting with b,a at the first vertex of the traversal. There are two possible first cycle vertices, the two cyclic neighbors of the last one. Choose one whose attached a is not the other endpoint. Append x to get a q-path ending at x and then append the other endpoint. The q-path works for raising x alone.
* For two hubs, take b,a, a whole row ending in the column of the first hub, then both hubs. The same prefix ending at a single hub works for raising that hub alone.

The graph is therefore ready and saturated, so padding applies. This construction uses the cycle and hub idea of [Davoodi, §5.3, pp. 8–9](https://arxiv.org/pdf/2612.23384#page=8), with two additional lower levels and a different degree sequence.

For k = 7 use two disjoint copies of K_4 in place of the five rows, omit the hubs and attach an a-vertex to each clique vertex. Connect the eight a-vertices in a cycle alternating between the two cliques, subdividing each edge once to give the b-vertices. This gives 24 vertices and 36 edges. An increasing path has order at most 1+1+4 = 6. For a b-endpoint use the same construction with the chosen clique replacing the row, giving 4 + 4 = 8 vertices, of which the first seven suffice. For two a-endpoints, start with b,a and visit all four clique vertices ending at the neighbor of the first endpoint, choosing the initial a distinct from both endpoints. Append the first endpoint. This also witnesses the single increase of an a. For an a-endpoint x and clique endpoint y, begin with b,a and visit three clique vertices in the clique of x's neighbor, avoiding y and ending at x's neighbor. Append x then y, giving order seven. Finally two nonadjacent clique endpoints lie in different cliques. Start with b,a, then use the entire first clique ending at its raised endpoint, then the other endpoint. The six-vertex prefix certifies readiness of the first clique vertex. This proves the second upper bound.

## Linear dependence of the upper-bound error on k

In fact the first construction gives h(n,k) ≤ (25/16)n + O(k) for n ≥ 15(k−2), with an absolute implied constant. Here are details of the adjustment to the padding method in [Davoodi, §5.3, pp. 8–9](https://arxiv.org/pdf/2612.23384#page=9). Assume q ≥ 10, since the finitely many smaller fixed q are already covered after increasing the constant. Remove as many main blocks of order 16(q−3) as possible while leaving r ≥ 15(q−1) vertices. Thus r < 31q. Choose d among 2,3,4,5,6 congruent to r modulo five. Use a block of four cycles of length q−d−1 ≥ 3, with one hub adjacent to the four vertices in each column, as in Davoodi's construction. At this smaller threshold its maximum increasing order is q−d and any missing edge gives order at least q−d+1. Join this block to a clique of d new universal vertices, forming J of order 5(q−d−1)+d. The d universal vertices have degree strictly larger than all the old vertices even after one insertion among old vertices. They can occur only at the end of an increasing path, and can all be appended. Thus J is saturated for our q and has minimum degree 3+d ≥ 5.

The remaining r−|J| = 5h vertices have h ≥ 2(q−1). Use Davoodi's cycle construction at order 5h, which is saturated, ready and of maximum degree four. Explicitly, take 4h cycle vertices in cycles of length at most q−1, including at least 2h vertices in cycles of length exactly q−1, and partition into groups of four, each meeting two distinct full-length cycles. Give each group its own hub. The existence and insertion checks for these groups are in the cited section. All components outside J are ready of maximum degree at most five, so every edge to J is covered by their readiness. The r vertices cost only O(q) edges since the cycle blocks have bounded degree and d ≤ 6. This proves the claimed uniform error.

## Sharpening the lower bound to 27/20

We give the extra counting details because the strict gain does not follow from the weight estimate alone. Keep all the preceding notation. In inequalities below write f = |F|, l_0 = |L_0| and s = e(G) − n. Let A = T − H, let B be the number of edges joining two high vertices (of degree at least four), and let R be the number of edges from E to high vertices minus |E|. These are nonnegative. Let Y be the vertices in E having exactly one cubic neighbor. Let u count the edges from F to nondeficient peaks in L_1 or L_2.

**Refining the count of cubic peaks.** We have
```
u ≤ f,                 |L| ≤ u + (3/2)l_0 + O(1).                    (1)
```
Indeed, if a vertex in F has two such peak neighbors, they must be adjacent. Otherwise a q-path to one avoiding the other must use this F vertex penultimately and cannot even have a predecessor there. If adjacent, these three vertices form an entire triangle component of C, too small to supply a q-path to either peak. This gives u ≤ f.

Observation 3 counts all the peaks in L_1 and L_2 touching E using u, with bounded exceptions. The remaining nonexceptional peaks in L_1 form triangles with two L_0 vertices. A vertex a in L_0 lies in at most one of these triangles. Otherwise its three cubic neighbors must consist of two such L_1 vertices v,w and a common L_0 vertex b. These four vertices form a component of C. Since v,w are nonadjacent peaks, one must end a q-path avoiding the other. This allows at most three cubic vertices and two lower vertices, impossible. Thus the number of these triangles is at most l_0/2, giving (1).

**Counting the high vertices.** We claim
```
H ≤ A + 2B + 2f − u + R + O(1).                                     (2)
```
There are at most A vertices of degree at least five and at most 2B vertices touching a high-high edge. Every remaining high vertex is a degree-four peak. At most five of these are deficient, since deficient peaks of this degree form a clique. For each other such peak choose the penultimate vertex of a q-path ending there. It is cubic, lies in E and ends an increasing path of order q−1 ≥ 5 in G. Call a cubic vertex eligible if it has these last two properties.

An eligible vertex must be in F or Y, since it requires a cubic predecessor. An eligible member of Y has its sole cubic neighbor in F, apart from O(1) exceptions. Indeed a cubic neighbor with at most one cubic neighbor of its own gives a path of order at most four to the Y vertex. A cubic neighbor in L must be deficient by observation 1, accounting for only boundedly many incident vertices. Assign each eligible Y vertex without these exceptions to its unique neighbor in F.

For each vertex in F count itself if eligible and its assigned Y vertices. This count is at most two. If it has two Y neighbors then a path ending at it has at most two lower vertices followed by one Y vertex and itself. So in this case it is not eligible. Moreover, a vertex in F incident to one of the u edges cannot have any Y neighbor. Otherwise a q-path ending at the nondeficient peak across this edge must contain that F vertex, and the only possible approach is through its Y neighbor, with at most two lower vertices before that. This gives at most five vertices. Thus for each of these u distinct F vertices the count is at most one. There are at most 2f−u+O(1) eligible vertices. Their total number of edges to high vertices is at most this count plus R, proving (2).

**Combining the inequalities.** In the earlier weight estimate at high vertices we may subtract B + R/2, since the 2B incidences in high-high edges and the R extra incidences from E are unavailable. Using (1) gives
```
3s − n ≥ A + B + R/2 + f + l_0 − |L|/2 − O(1)
       ≥ A + B + R/2 + f − u/2 + l_0/4 − O(1).
```
On the other hand, |E| ≤ 4H + A − 2B − R by counting high incidences. Thus
```
s ≤ 3H + A − B − R/2 + |L|/2
  ≤ 4A + 5B + (5/2)R + 6f − (5/2)u + (3/4)l_0 + O(1)
  ≤ 7(3s − n) + O(1).
```
Here the second line uses (1) and (2), and the last uses 6f − (5/2)u ≤ 7(f − u/2) because u ≤ f. Rearranging yields 20s ≥ 7n − O(1). Consequently **h(n,k) ≥ (27/20)n − O(1) for all k ≥ 7**, with an absolute implied constant.

## Explicit errors

For clarity, one may take **h(n,k) ≥ (27/20)n − 16** when n > q ≥ 6. Here is the accounting. At most four deficient cubic peaks and at most twelve neighbors cover all the exceptional vertices in (1), so the additive error there is at most 16. In (2) one may use 17 for five deficient degree-four peaks and at most twelve exceptional Y neighbors of deficient cubic peaks. In the weight estimate, the at most sixteen exceptional L_2 vertices cost at most one extra each, the at most four L_3 vertices at most two each, the at most two high paired incidences one extra in total, and the leaf one vertex. Thus the count of n incurs at most 26 extra. In passing to 3s−n allow another 3/2 for the leaf in the degree sum and 8 from (1). The lower bound on 3s−n loses at most 36. The upper bound on s in the penultimate display above loses at most 3·17+8 = 59. Consequently 20s ≥ 7n − 7·36 − 59 ≥ 7n − 320.

For q ≥ 10 and n ≥ 15(q−1), the upper construction gives **h(n,k) ≤ (25/16)n + 32q**. Indeed the r residual vertices use at most (8/5)r + 5d(q−d−1) + d(d−1)/2 edges by the cycle counts and the join. The last two terms sum to at most 30q, and r < 31q.

## Finite checks

Run `python3 -B check.py` in this directory. It checks the forbidden path condition, readiness under each single label change, and saturation after every actual nonedge insertion using direct simple-path search. The two k=7 examples give (vertices,edges,nonedges) equal to (24,36,240) and (48,75,1053). The cycle examples for k=8,9 give (64,100,1916) and (80,125,3035). The general arguments above are independent of those tests.

## Exact component formula and a criterion for convergence

A useful converse makes the exceptional-component reduction exact. For a connected saturated H which is not ready (called exceptional below), put d(H) equal to the smallest degree of any unready vertex. A ready connected saturated block J can coexist with H in a saturated disjoint union **if and only if**
```
Δ(J) ≤ d(H).
```
Indeed, when this holds every cross-edge has a ready endpoint of smaller or equal degree. If it fails, join an unready vertex of minimum such degree in H to a maximum-degree vertex in J. The latter is a strict peak after the increase. A path using the edge must end with it, certifying readiness of the former vertex. A path avoiding it must be entirely in H or entirely in J. In H this would also certify readiness, and in J an increase at a peak cannot enable any new increasing step. This proves the converse. In particular a connected saturated block is repeatable without any modification if and only if it is ready. For the necessity, if the unready degree is strictly below the maximum, use the preceding obstruction with a second copy. If an unready maximum exists, join it to its counterpart. Neither endpoint can supply the required prefix.

For a nonnegative integer d or infinity, let S_d be the additive monoid generated by the orders of connected ready saturated blocks of maximum degree at most d, including zero for the empty sum. For m in S_d let p_d(m) be the minimum total number of edges in such a packing, and let c_d be the infimum of their individual edge/vertex ratios. Thus c_infinity = c above. If there are no such blocks put c_d = infinity and use the convention c_d·0 = 0. Allow H to be empty with d(H) = infinity. The exact formula is
```
h(n,k) = min_H { e(H) + p_{d(H)}(n−|H|) : n−|H| in S_{d(H)} },       (3)
```
where the minimum ranges over the empty graph and individual exceptional connected saturated graphs of order at most n. This follows from the single exceptional component result and the compatibility test. All the predicates in (3) at a fixed order n can be checked by finite graph enumeration.

The packing contribution in (3) can be replaced by c_{d(H)}(n−|H|) with a uniform o(n) error in the formula. For each fixed d having blocks and any ε > 0, take one block of order b and density at most c_d + ε. For each residue modulo b attained in S_d, fix one packing in that residue. Every sufficiently large m in S_d can be filled with the fixed representative and copies of the b-block. Thus
```
c_d m ≤ p_d(m) ≤ (c_d + ε)m + O_{k,d,ε}(1)
```
on S_d, increasing the constant for any remaining small m. To make this uniform, take a single ready block of density at most c + ε, and choose D at least its maximum degree and q. For every d ≥ D the same block and the order q and q+1 padding blocks work for all sufficiently large m. The finitely many smaller m have bounded costs whenever feasible, since the graphs are simple. For d < D there are only finitely many bounds to combine. This yields the claimed uniform error. Each S_d is eventually periodic, as the same residue argument with any fixed block shows. For d ≥ q all sufficiently large integers are attainable.

In particular let a_m be the minimum density of an exceptional connected saturated graph of order m, or infinity if none exists. Then
```
liminf h(n,k)/n = min(c, liminf a_m).                                  (4)
```
Both upper bounds follow by packing ready blocks or using a single exceptional graph. For the lower bound, every ready component has density at least c. Every sufficiently large exceptional component has density at least the right hand side minus ε, and if the exceptional component is small only a bounded number of vertices are lost.

This gives the following precise criterion. If liminf a_m ≥ c the limit exists and equals c. Otherwise put α = liminf a_m < c. The limit exists if and only if for all sufficiently large n there are exceptional H_n with
```
|H_n| = n − o(n),    e(H_n)/|H_n| = α + o(1),    n − |H_n| in S_{d(H_n)}.
```
Necessity follows since every positive fraction of vertices outside H_n would cost at least c per vertex and force a gap above α by (4). Sufficiency follows from (3). In fact whenever the remainder is feasible, its cost is at most a constant times its order, uniformly in d. For d < q this follows by the degree bound, and for d ≥ q it follows from the two padding blocks and bounded exceptions.

## A finite case of the exceptional-component obstruction

Here is a further restriction for q ≥ 6. Any component of the cubic graph C consisting entirely of nondeficient peaks is already a whole cubic component of G. In fact it has no L_3 vertices, and no L_2 vertices by observation 1 at their neighbor. Any L_1 vertex v would lie in a triangle v,a,b as in observation 3, with a,b both in L_0. Let a',b' be the respective third cubic neighbors of a,b (outside the triangle).

* If a' ≠ b', the peaks a,b' are nonadjacent. A q-path to a avoiding b' must include v and b. In C with b' removed those vertices attach to the rest only at a, so the path has order at most five. A q-path to b' avoiding a must include b. It can only approach b through v or start there, again giving order at most five.
* If a' = b' = z, apply the same test to v,z. Avoiding z traps a path to v in the triangle after it first reaches the cubic level. A q-path to z avoiding v must include a and b, which now attach to the rest only via z. Both orders are at most five.

This excludes L_1 and proves the assertion. In particular every ready connected block with maximum degree at most three is cubic. We can use sufficiently many copies first to meet the hypothesis n > q of the structural lemmas, and a peak in a ready block is nondeficient since raising its label enables no new step into it. The diameter of a connected cubic component is at most q−1 since every path in it is increasing. Its order is therefore at most 1 + 3(2^{q−1}−1) by breadth-first counting. This gives a finite enumeration for S_3 and c_3, and S_2 = {0}.

More generally, for any fixed D, an exceptional connected saturated graph with d(H) ≤ 3 and maximum degree at most D has order bounded in terms of q,D. Choose an unready vertex x of degree at most three. Every peak of degree at least four must be adjacent to x. Otherwise the insertion test with that peak forces x to be ready, just as in the maximum-degree argument. To see this even when the peak is not global, the increased peak has no outgoing old step, and any old neighbor entering it had label at most its original label. Each vertex of degree at least four reaches one of these at most three peaks along a strictly increasing path of at most q−1 edges. Thus the number of high vertices is bounded by three balls of bounded radius and degree. There are then boundedly many cubic vertices in E, and at most four deficient cubic peaks. Every C-component must contain one of these two kinds, since otherwise it is an entire nondeficient cubic component of G and G would be ready by connectedness. Each C-component has the bounded order above. Finally every degree-two vertex is incident with at least one vertex of degree at least three, and there is at most one leaf. This proves the bound (orders at most q need no argument). In particular a growing exceptional family with minimum unready degree at most three must have maximum degree tending to infinity.

**How the criterion applies.** The [limit proof](../PROOF.md) gives $h(m,k)/m\to c$ without any restriction on the size of the exceptional component. Since $a_m\ge h(m,k)/m$ even when $a_m=+\infty$, we have $\liminf a_m\ge c$. Thus the second alternative after (4) cannot occur.
