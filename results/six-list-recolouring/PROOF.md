# A logarithmic bound for 6-list-recolouring of graphs with maximum average degree below 15/4

[Statement and verification](README.md) · [Formal theorem](../../lean/ColourLogAnswer.lean) · [Numerical checks](verify.py)

## 0. Results

All graphs are finite and simple. Write $\operatorname{mad}(G)\le d$ if every nonempty subgraph $H$ has $2|E(H)|\le d|V(H)|$. Thus the inequality holds vacuously for the graph without vertices. For a nonempty graph the maximum average degree is the largest of these average degrees. Each list is a finite set of colours. Two proper list-colourings are adjacent in $C_L(G)$ if they differ at just one vertex. A recolouring sequence is a walk in this graph.

**Theorem 1.** Let ε > 0, let mad(G) ≤ 15/4 − ε, let |L(v)| ≥ 6 for every vertex v, and let α, β be L-colourings of G. Some recolouring sequence from α to β recolours each vertex at most

$$k(\varepsilon)=4488\left(5+\left\lfloor5\log_{3/2}(1/\varepsilon)\right\rfloor_+\right)$$

times, where $\lfloor x\rfloor_+=\max(0,\lfloor x\rfloor)$. In particular $\operatorname{diam} C_L(G)\le k(\varepsilon)|V(G)|$, with $k(\varepsilon)=O(1+\log(1/\varepsilon))$ as $\varepsilon\downarrow0$.

The hypothesis is the non-strict mad(G) ≤ 15/4 − ε and there is no upper bound on ε. For ε ≥ 1 the bound is k = 22440 (and the hypothesis forces mad(G) ≤ 11/4, where much better constants are known). For ε > 15/4 only the graph without vertices satisfies the hypothesis.

**Corollary 2.** Suppose $n=|V(G)|\ge1$, $\operatorname{mad}(G)<15/4$ and $|L(v)|\ge6$ for all $v$. Between any two proper $L$-colourings there is a sequence recolouring each vertex at most $4488(5+\lfloor5\log_{3/2}(4n)\rfloor)$ times. Consequently $\operatorname{diam} C_L(G)=O(n\log n)$ as $n$ tends to infinity.

The strict inequality matters. Nothing is proved here for mad(G) = 15/4, and the bound of Theorem 1 tends to infinity as ε → 0.

*Remark.* It suffices to treat lists of size exactly 6: replace L(v) by a 6-subset containing α(v) and β(v).

**Proposition 3 (comparison with the published constants).** Let k_pub(ε) be the constant of [CWY]: 3 if ε ≥ 3/4 and 1000·4^{⌈1/ε⌉} if 0 < ε < 3/4. Then

 - k(ε) < k_pub(ε) if 0 < ε < 1/3 or 4/9 < ε < 1/2;
 - k_pub(ε) < k(ε) if 1/3 ≤ ε ≤ 4/9 or ε ≥ 1/2.

This compares just these two formulas on the strict domain of [CWY]. For example, [Cranston, Theorem 2](https://arxiv.org/pdf/2201.05133v2#page=2) gives 12 changes per vertex when mad(G) < 17/5. That result applies throughout the second interval of improvement, even under our non-strict hypothesis. The strict hypothesis of [CWY] matters at the boundary.

*Proof.* Write x = 1/ε and F = ⌊5·log_{3/2} x⌋₊, the largest integer m ≥ 0 with (3/2)^m ≤ max(1, x)⁵. F is non-decreasing in x and k = 4488(5 + F).
*ε ≥ 1/2.* k_pub ≤ 1000·4² = 16000 < 22440 = 4488·5 ≤ k.
*1/3 ≤ ε < 1/2.* Here 2 < x ≤ 3 and k_pub = 64000. Since (9/4)⁵ = (3/2)¹⁰, we have F ≥ 10 exactly when x ≥ 9/4, that is ε ≤ 4/9. If ε ≤ 4/9 then k ≥ 4488·15 = 67320 > 64000. If ε > 4/9 then F ≤ 9 and k ≤ 4488·14 = 62832 < 64000. (For the record, 3⁵ = 243 < (3/2)¹⁴ gives F ≤ 13, so k ≤ 80784 on this range.)
*ε < 1/3.* Let m = ⌈x⌉ ≥ 4, so k_pub = 1000·4^m. By induction m < (3/2)^m for m ≥ 4: (3/2)⁴ = 81/16 > 4, and (3/2)^{m+1} > 3m/2 ≥ m + 1. Hence x⁵ ≤ m⁵ < (3/2)^{5m}, so F ≤ 5m − 1 and k ≤ 4488(5m + 4). Finally 4488(5m + 4) < 1000·4^m for m ≥ 4: at m = 4 it reads 107712 < 256000, and raising m by 1 multiplies the left side by at most 29/24 and the right side by 4. ∎

**New ingredients.** The framework (extension by assisted moves and yields, attachments, support sets, the initial charges) is that of [CWY]. Two things are different. (A) *Disjoint time windows* (Lemmas 1 and 3): the cost of a reducible configuration becomes linear in its number of vertices instead of exponential in its radius (Lemma 4). (B) A *static discharging weighted by configuration size* (Lemma 11): configurations with O(log(1/ε)) vertices suffice.

**Conventions.** d(v) = d_G(v). A sequence is *k-good* if it recolours each vertex at most k times. A nonempty X ⊆ V(G) is *k-reducible* if, for every 6-assignment L, all L-colourings α, β and every k-good sequence σ' from α to β restricted to G − X, some k-good sequence from α to β restricts to σ' on G − X. Deleting vertices does not increase mad, so a counterexample with fewest vertices has no k-reducible set.

## 1. Extension lemmas

Throughout this section L is a 6-assignment of G, H is a nonempty connected induced subgraph with a fixed spanning tree rooted at r, c_v := 5 − d_G(v) ≥ 1 for v ∈ V(H), and σ' is a recolouring sequence of G − V(H). A **step** always means a step of σ'. An *event* of v ∈ V(H) is a step that recolours a neighbour of v; its *incoming colour* is the colour it assigns. E_v is the set of events of v and M_v = |E_v| is their actual number. Let p_v ≥ 0 be integers with p_r = 0, and let y_v be the sum of p_u over the children u of v.

**Lemma 1 (windowed extension).** For each v with p_v > 0 let J_v be an interval of steps with |E_v ∩ J_v| ≥ (c_v+1)p_v + c_v, and suppose J_v ∩ J_w = ∅ whenever v is a child of w and p_v, p_w > 0. Then, from any L-colouring of G that extends the first colouring of σ', there is a recolouring sequence of G whose restriction to G − V(H) is σ' and which recolours v ∈ V(H) at most

 - (M_v − p_v)/c_v + 1 + y_v times if p_v > 0,
 - ⌈M_v/c_v⌉ + y_v times if p_v = 0.

*Proof.* Execute σ'. Before a step x: a → b, the neighbours of x in H that currently have colour b make a *regular move*, one after another. They are pairwise non-adjacent. For such a v the pending step is an event of v, say its i-th. The regular move is *assisted* if the step lies in J_v and fewer than p_v assisted moves of v have been made; otherwise it is *ordinary*. Where fewer future events remain than named below, use those that remain.

 - *Ordinary move.* At least 6 − (d(v)+1) = c_v colours of L(v) are absent from N[v]. Take one that is not the incoming colour of events i+1, …, i+c_v−1 of v.
 - *Assisted move.* Let w be the parent of v. At least c_v+1 colours of L(v) differ from the colour of v and from the colours on N(v)∖{w}. Take one, say c, that is not the incoming colour of events i+1, …, i+c_v of v. If w has colour c, then w first *yields*; then v takes c.
 - *Yield of w.* Let h be the number of events of w already executed, counting the pending step if it is an event of w. Among the at least c_w colours of L(w) absent from N[w], w takes one that is not the incoming colour of events h+1, …, h+c_w−1 of w.

*Validity.* Every move keeps the colouring proper. No move uses b: a regular mover has colour b itself, and when w yields its child still has colour b. Afterwards no neighbour of x has colour b, so the step can be executed. A vertex that makes a regular move at a step does not yield at that step, since it and the child would both have had colour b.

*Gaps.* Fix v and write c, p, y, M for c_v, p_v, y_v, M_v. Let consecutive regular moves of v occur at its events i < j. Event j has as incoming colour the colour v has at that time. If v does not yield in between, then j − i ≥ c, and j − i ≥ c+1 if the move at i is assisted. If v yields in between, consider the last such yield, with its number h ≥ i and new colour c′. If the step pending at that yield is an event of v, its incoming colour is b ≠ c′, so j > h; by the choice of c′, j ≥ h + c ≥ i + c. So every gap is at least c, and a gap after an assisted move is at least c+1 unless v yields in it. Also v yields at most y times, once for each assisted move of a child.

*Claim: at most one assisted move of v is not followed by a gap of length at least c+1.* Suppose v makes an assisted move at a step s ∈ J_v and yields before its next regular move. The yield is made at some step t ≥ s for an assisted move of a child u, so t ∈ J_u and p_u > 0. Hence t ∉ J_v, so t ≠ s, and t > max J_v because J_v is an interval. The next regular move of v is at a step ≥ t, so the move at s is the last regular move of v in J_v. An assisted move that is followed by no regular move at all is also the last regular move of v in J_v. That is one move.

*Count.* Let n be the number of regular moves of v. They occur at distinct events among M. If p = 0, then c(n−1) ≤ M − 1, so n ≤ ⌈M/c⌉ (and n = 0 if M = 0). Let p > 0 and ℓ = |E_v ∩ J_v|.
 - If all p assisted moves occur, the claim gives c(n−1) + (p−1) ≤ M − 1, so n ≤ (M−p)/c + 1.
 - If fewer occur, every regular move of v in J_v is assisted, so at most p−1 lie in J_v. The b₁ events before J_v and the b₂ events after it, b₁ + b₂ = M − ℓ, carry at most ⌈b₁/c⌉ + ⌈b₂/c⌉ ≤ (M − ℓ + 2c − 2)/c regular moves. With ℓ ≥ (c+1)p + c this gives n ≤ (M−p)/c − 2/c.
Adding at most y yields proves the lemma. ∎

σ' itself is never altered, so no vertex outside H gains a recolouring.

**Lemma 2 (target correction).** Let H be an induced subgraph of G all of whose vertices have degree at most 4 in G, and let γ, β be L-colourings that agree outside H. Then γ can be changed to β by recolouring each v ∈ V(H) at most d_H(v)+1 times and no other vertex.

*Proof.* Process V(H) in any order. To process v whose colour is not β(v), first recolour every neighbour w of v that has colour β(v) with a colour of L(w) absent from N[w] (possible as |N[w]| ≤ 5), then give v the colour β(v). Such a w lies in H and has not been processed, because β is proper. So w moves at most once for each neighbour in H and once for itself. ∎

**Lemma 3 (windows).** Let F be a forest whose vertices v carry finite sets E_v of steps. There are intervals J_v of steps, disjoint for the two ends of each edge of F, with |E_v ∩ J_v| ≥ ⌊|E_v|/2^{deg_F(v)}⌋.

*Proof.* Start with every J_v equal to the set of all steps and treat the edges one at a time. For an edge vw let a, b be the current numbers of events of v in J_v and of w in J_w. If a = 0 make J_v empty, and likewise for b. Otherwise let t_v be the step of the ⌈a/2⌉-th of these events of v and t_w the step of the ⌈b/2⌉-th of those of w; say t_v ≤ t_w. Replace J_v by its part up to t_v; it keeps ⌈a/2⌉ events. Replace J_w by its part from t_w on if t_v < t_w (keeping ⌊b/2⌋+1 events) and from t_w + 1 on if t_v = t_w (keeping ⌊b/2⌋). The two intervals are now disjoint and remain so when shrunk later. Each edge at v costs one floored halving, and ⌊⌊m/2⌋/2⌋ = ⌊m/4⌋. ∎

**Lemma 4 (margin, linear in |H|).** Let H be a connected induced subgraph of G and r ∈ V(H). Put e_v := d_G(v) − d_H(v). Suppose d_G(v) ≤ 4 and e_v ≤ 5 − d_G(v) for all v ∈ V(H), with strict inequality at r. If k ≥ 1122·|H|, then every k-good sequence of G − V(H) from α to β (restricted) extends to a sequence from α to β that recolours each vertex of H at most k − 30 times.

*Proof.* Fix a spanning tree rooted at r. Call v *tight* if e_v = c_v = 5 − d_G(v). A tight vertex is not r and has (d_G(v), e_v) = (3,2), in which case it is a leaf of the tree with d_H(v) = 1, or (4,1), with d_H(v) = 3. From the leaves upward let Y_v be the sum of P_u over the children u of v, and let P_v := 66 if v is tight with d_G(v) = 3, P_v := Y_v + 35 if v is tight with d_G(v) = 4, and P_v := 0 otherwise. Then P_v is at most 66 times the number of vertices in the subtree at v, so P_v, Y_v ≤ P := 66(|H| − 1), and k ≥ 17P + 1122.

Call a tight vertex v *busy* if M_v ≥ c_v(k − P_v). Put p_v := P_v if v is busy and p_v := 0 otherwise, so y_v ≤ Y_v. Apply Lemma 3 to the forest of tree edges joining two busy vertices; the windows depend only on σ', H and the tree.
 - Busy, d_G(v) = 4: c_v = 1 and the forest degree is at most 3, so the window has at least ⌊(k − P_v)/8⌋ ≥ 2P_v + 1 = (c_v+1)p_v + c_v events, as k ≥ 17P_v + 8.
 - Busy, d_G(v) = 3: c_v = 2 and the forest degree is at most 1, so the window has at least ⌊M_v/2⌋ ≥ k − 66 ≥ 200 = 3·66 + 2 events.

So Lemma 1 applies; then apply Lemma 2, which adds at most d_H(v) + 1. Recall M_v ≤ k·e_v, as σ' is k-good.
 - Tight, d_G = 4, busy: at most (k − P_v) + 1 + Y_v + 4 = k − 30. Not busy: M_v ≤ k − P_v − 1, so at most (k − P_v − 1) + Y_v + 4 = k − 32.
 - Tight, d_G = 3 (so Y_v = 0), busy: at most (2k − 66)/2 + 1 + 2 = k − 30. Not busy: M_v ≤ 2(k − 66) − 1, so at most (k − 66) + 2.
 - e_v = 0: M_v = 0, so at most Y_v + 5 ≤ P + 5 ≤ k − 30.
 - Not tight, e_v > 0: then e_v ≤ c_v − 1, which forces d_G(v) ≤ 3, e_v/c_v ≤ 2/3 and d_H(v) ≤ 2. So at most 2k/3 + 1 + P + 3 ≤ k − 30, as k ≥ 3P + 102. ∎

## 2. The minimal counterexample

Put

  $$T=4+\lfloor5\log_{3/2}(1/\varepsilon)\rfloor_+\ge4,\qquad k=4488(T+1)=1122(4T+4).$$

Suppose Theorem 1 fails for 6-assignments and take a counterexample G, L, α, β with n = |V(G)| least. Then G has no k-reducible set. Lemma 4 is available for every H with at most 4T + 4 ≥ 20 vertices. The graph G has at least one vertex.

**Lemma 5.** (i) δ(G) ≥ 3. (ii) Each 3-vertex has at most one 3-neighbour. (iii) Each 4-vertex has at most three 3-neighbours. (iv) If a 4-vertex has exactly three 3-neighbours, none of them has a 3-neighbour.

*Proof.* Each time V(H) is k-reducible by Lemma 4. (i) H = {r} with d(r) ≤ 2: e_r ≤ 2 < 5 − d(r). (ii) H is induced by a 3-vertex r and two 3-neighbours: e_r ≤ 1 < 2, the others have e ≤ 2. (iii) H = G[N[r]] for a 4-vertex r with four 3-neighbours: e_r = 0, the others have e ≤ 2. (iv) Let v be the 4-vertex, r a 3-neighbour of v with a 3-neighbour x; H is induced by v, its three 3-neighbours and x: e_v ≤ 1, e_r ≤ 1 < 2, the other 3-vertices have e ≤ 2. ∎

A 3-vertex is *weak* if it has a 3-neighbour and *non-weak* otherwise. A 4-vertex is *very weak* if it has exactly three 3-neighbours; these are non-weak and its fourth neighbour has degree at least 4. An *attachment* is a *weak pair* (two adjacent 3-vertices) or a *star* (a very weak vertex, its *centre*, with its three 3-neighbours, its *leaves*).

**Lemma 6.** Distinct attachments are disjoint and no edge joins them. In particular the fourth neighbour of a very weak vertex is not very weak.

*Proof.* Two weak pairs: Lemma 5(ii). A star and a weak pair: leaves are non-weak, and every 3-neighbour of a centre is a leaf. Two stars with a common leaf r: apply Lemma 4 to their union (at most 7 vertices) with root r; e_r ≤ 1 < 2, centres have e ≤ 1, other leaves e ≤ 2. Two stars with adjacent centres: 8 vertices, root at one centre, which has e = 0. An edge from a centre to a leaf of another star makes that leaf common. An edge between two leaves contradicts non-weakness. ∎

**Lemma 7 (restoring an attachment).** Let X be an attachment whose vertices have the same degrees in G′ as in G, where G′ is an induced subgraph of G containing X. A k-good sequence of G′ − X extends to a k-good sequence of G′, unchanged on G′ − X, if (i) X is a weak pair vw and some neighbour of v outside X is recoloured at most k − 30 times, or (ii) X is a star and the neighbour of its centre outside X is recoloured at most k − 30 times.

*Proof.* Use Lemma 1 with H = G′[X] and then Lemma 2. A leaf u of the tree below has c_u = 2 and at most 2k events; give it p_u = 6 and J_u = all steps if M_u ≥ 20 = 3·6 + 2, and p_u = 0 otherwise. No disjointness is required since the root has p = 0. Such a leaf is recoloured at most (2k − 6)/2 + 1 + 2 = k times, or at most 10 + 2 times.
(i) Root v, leaf w: M_v ≤ 2k − 30, c_v = 2, y_v ≤ 6, so v is recoloured at most (k − 15) + 6 + 2 = k − 7 times.
(ii) Root the centre z, with c_z = 1, M_z ≤ k − 30, y_z ≤ 18: at most (k − 30) + 18 + 4 = k − 8 times. ∎

**Support sets.** Let Q be G minus all 3-vertices and all very weak 4-vertices. For v ∈ V(Q) let d_red(v) be the number of neighbours of v that are neither weak 3-vertices nor very weak 4-vertices, and d_Q(v) its degree in Q. Then d(v) ≥ d_red(v) ≥ d_Q(v), d(v) ≥ 4, and d_red(v) − d_Q(v) is the number of non-weak 3-neighbours of v. Put need(v) := d_red(v) + d_Q(v) − 5 and weight(v) := 1 + d_red(v) − d_Q(v).

**Lemma 8.** Q has no connected induced subgraph S with a vertex r such that d_red(v) ≤ 4 and d_S(v) ≥ need(v) for all v ∈ V(S), d_S(r) ≥ need(r) + 1, and Σ_{v∈S} weight(v) ≤ 4T + 4. In particular need(v) ≥ 0 whenever d_red(v) ≤ 4.

*Proof.* Let A be the union of all weak pairs that have an endpoint adjacent to S and of all stars whose centre is adjacent to S. (Attachments are disjoint from Q.) Let H be induced in G − A by S and all neighbours of S in G − A that have degree 3 in G. These are non-weak, so |H| ≤ Σ_{v∈S} weight(v) ≤ 4T + 4, and H is connected. We check Lemma 4 in G − A.
For v ∈ S all weak and very weak neighbours lie in A, so d_{G−A}(v) ≤ d_red(v) ≤ 4, and the neighbours of v in G − A outside H are exactly its neighbours in Q − S. So e_v = d_Q(v) − d_S(v) ≤ d_Q(v) − need(v) = 5 − d_red(v) ≤ 5 − d_{G−A}(v), strictly at r. For v ∈ H − S: d_{G−A}(v) ≤ 3 and v has a neighbour in S, so e_v ≤ d_{G−A}(v) − 1 ≤ 5 − d_{G−A}(v).
Hence a k-good sequence of G − (V(H) ∪ A) extends over H with at most k − 30 recolourings at each vertex of H. Restore the attachments in A one at a time by Lemma 7: the required outside neighbour lies in S, and by Lemma 6 no attachment has a neighbour in another, so degrees are as required. Thus V(H) ∪ A is k-reducible, a contradiction. If need(v) < 0, take S = {v}, of weight at most 5 ≤ 4T + 4. ∎

## 3. Charges

Give v the charge 4d(v) − 15; the total is 8|E(G)| − 15n ≤ −4εn. Each vertex of degree at least 4 sends 2 to each very weak neighbour, 3/2 to each weak 3-neighbour and 1 to each non-weak 3-neighbour. Let ch⁺(v) be the final charge.

**Lemma 9.** Σ_{v∈V(Q)} ch⁺(v) ≤ −4εn. For v ∈ V(Q): if d_red(v) ≤ 4 then ch⁺(v) ≥ need(v) − 2 + 2(d(v) − 4); if d_red(v) ≥ 5 then ch⁺(v) ≥ d_Q(v).

*Proof.* A 3-vertex starts at −3 and receives 2·(3/2) if weak and 3·1 if not. A very weak vertex starts at 1, sends 3 and receives 2 from its fourth neighbour, which lies in Q by Lemma 6. Both end at 0, so Q carries the total. A vertex of Q receives nothing, so ch⁺(v) ≥ 4d(v) − 15 − 2(d(v) − d_red(v)) − (d_red(v) − d_Q(v)) = 2d(v) + d_red(v) + d_Q(v) − 15. ∎

## 4. Costs of arcs

Each edge of Q gives two arcs. For an arc (x, w) write q = d_Q(x) and N = need(x). By Lemma 8, if d_red(x) ≤ 4 then (d_red(x), q) is one of

 - *base* (N ≤ 1): (4,1), (4,2), (3,2), (3,3), of weight at most 4;
 - *type 3*: (4,3), with N = 2 and weight 2; *type 4*: (4,4), with N = 3 and weight 1.

A *witness tree* for (x, w) is a finite rooted tree of arcs with that root label. At **every node** (z, t) require d_red(z) ≤ 4. A base node is a leaf. Each other node has need(z) − 1 children labelled (y, z), with distinct neighbours y of z in Q different from t. Sum the weights of the tails over all nodes, counting repeated occurrences separately. Define C(x, w) as the minimum of these sums, with empty minimum ∞. So C ≤ 4 if x is base. For type 3, C(x, w) is 2 plus the least cost of an arc (y, x) with y ≠ w. For type 4 it is 1 plus the sum of the two least costs among such arcs.

**Lemma 10.** If d_red(v) ≤ 4, at most need(v) arcs of cost at most T enter v.

*Proof.* Otherwise choose need(v) + 1 of them with witness trees of weight at most T, and let S be induced in Q by v and all vertices of these trees. S is connected, d_red ≤ 4 on S, and d_S(v) ≥ need(v) + 1. Every other x ∈ S occurs in a tree as the tail of an arc (x, w′) and has in S the neighbour w′ and, if need(x) ≥ 2, its need(x) − 1 chosen tails, all different from w′; so d_S(x) ≥ need(x). The weight of S is at most 1 + d_red(v) − q + (d_red(v) + q − 4)·T ≤ 4T + 4 in each of the six cases. This contradicts Lemma 8. ∎

## 5. Static discharging and the end of the proof

Let λ = 2/3, G(c) := λ^{max(c−4, 0)/5}, and g(c) := G(c) for c ≤ T, g(c) := 0 for c > T. For v ∈ V(Q) put

  Sur(v) := ch⁺(v) + Σ_{arcs a leaving v} g(C(a)) − Σ_{arcs a entering v} g(C(a)).

Each arc leaves one vertex of Q and enters one, so Σ_v Sur(v) = Σ_v ch⁺(v) ≤ −4εn.

**Lemma 11.** Sur(v) ≥ −4·G(T+1) for every v ∈ V(Q).

*Proof.* Note 0 ≤ g ≤ 1. Call an arc *active* if its cost is at most T. Write q = d_Q(v), N = need(v).

*d_red(v) ≥ 5.* Leaving arcs have g = 0, the entering terms total at most q, and ch⁺(v) ≥ q.

*Base.* Every leaving arc has cost at most 4 ≤ T, so g = 1. By Lemma 10 the entering sum is at most N, and ch⁺(v) ≥ N − 2. So Sur(v) ≥ q − 2 ≥ 0 if q ≥ 2. If q = 1, then (d_red, q) = (4,1), so v has three non-weak 3-neighbours; as v is not very weak, d(v) ≥ 5, ch⁺(v) ≥ 0 and Sur(v) ≥ 1.

*Truncation.* Costs are positive integers and G is non-increasing. In the other two cases suppose a leaving arc has cost at most c, where c is an integer computed from active entering arcs. If c ≤ T its g is at least G(c). If c > T then c ≥ T + 1, so G(c) ≤ G(T+1) and its g is at least 0 ≥ G(c) − G(T+1). So we may compute with G(c) in place of g and lose at most q·G(T+1) ≤ 4G(T+1). Nothing else below depends on T.

*Type 3* (ch⁺ ≥ 0, at most two active entering arcs, three leaving arcs). Let θ = λ^{2/5} > 0.85; then G(c+2) ≥ θ·G(c). With no active entering arc there is nothing to prove. With one, of value u = G(c₁), two leaving arcs have cost at most c₁ + 2 and contribute at least 2θu ≥ u. With two, of values u₁ ≥ u₂, the leaving arcs contribute at least 2θu₁ + θu₂, and (2θ − 1)u₁ − (1 − θ)u₂ ≥ (3θ − 2)u₂ ≥ 0.

*Type 4* (ch⁺ ≥ 1, at most three active entering arcs, four leaving arcs). With at most one active entering arc, Sur(v) ≥ 0 before truncation. For costs c, c′ we have max(c + c′ − 3, 0) ≤ max(c − 4, 0) + max(c′ − 4, 0) + 5, so G(1 + c + c′) ≥ λ·G(c)·G(c′). Let the active entering values be u₁ ≥ u₂ ≥ u₃ in [0, 1], with u₃ = 0 if only two are active. Two leaving arcs may use the entering arcs 1 and 2; with three active, one more uses 1 and 3 and one uses 2 and 3. So it suffices that

  f := 1 − u₁ − u₂ − u₃ + λ(2u₁u₂ + u₁u₃ + u₂u₃) ≥ 0.

f is affine in u₃ ∈ [0, u₂]. At u₃ = 0: f = 1 − u₁ − u₂ + (4/3)u₁u₂ ≥ (1 − u₁)(1 − u₂) ≥ 0. At u₃ = u₂ = b, with u₁ = a ∈ [b, 1]: f = 1 − a − 2b + λ(3ab + b²) is affine in a; at a = 1 it is (2/3)b² ≥ 0, and at a = b it is 1 − 3b + (8/3)b², whose discriminant 9 − 32/3 is negative. ∎

**Proof of Theorem 1.** Summing Lemma 11 over Q gives −4εn ≥ Σ_v ch⁺(v) = Σ_v Sur(v) ≥ −4n·G(T+1), and n ≥ 1, so G(T+1) ≥ ε. But T − 3 = 1 + ⌊5·log_{3/2}(1/ε)⌋₊ > 5·log_{3/2}(1/ε), also when the logarithm is negative, so G(T+1) = (2/3)^{(T−3)/5} < (2/3)^{log_{3/2}(1/ε)} = ε, a contradiction. Hence a k-good sequence exists with k = 4488(T + 1) = k(ε). The total-charge inequality is not strict; the contradiction comes from the strict G(T+1) < ε, which is why mad(G) ≤ 15/4 − ε suffices. ∎

**Proof of Corollary 2.** For a subgraph with n′ vertices and E′ edges, 8E′ < 15n′ gives 8E′ ≤ 15n′ − 1, so its average degree is at most 15/4 − 1/(4n′) ≤ 15/4 − 1/(4n). Apply Theorem 1 with ε = 1/(4n) ≤ 1/4, for which ⌊5·log_{3/2}(4n)⌋₊ = ⌊5·log_{3/2}(4n)⌋ ≤ 5·log_{3/2}(4n), and sum over the n vertices. ∎

## 6. Relation to earlier work

[CWY] [Cranston, Wang and Yu, Main Theorem 2, §4 and §5](https://arxiv.org/pdf/2612.08268v1#page=18) give a linear bound at every fixed positive gap and ask for polynomial dependence on its reciprocal. Proposition 3 compares their formula with the logarithmic bound. The move types, target correction, attachments, structural reductions and initial charges follow their method. Lemma 8 adapts the support argument of their Lemma 15 with a size constraint. The disjoint windows let us pay in proportion to size in Lemma 4. Weighting the witness trees by that same size makes the truncation error decay exponentially in the allowed cost in Lemma 11.

[Zheng and Lu](https://arxiv.org/abs/2609.32688) already give $O(n\log n)$ for ordinary six-colourings even at maximum average degree $15/4$, by taking $d=4$ and gap $1/4$ in their theorem. Their colour removal uses a common palette. Removing two specified colours from all lists need not decrease the number of later neighbours by two when those colours are absent from some lists. Corollary 2 concerns arbitrary lists.

Theorem 1 leaves the density endpoint for arbitrary lists open. A $(3,5)$-biregular graph has average degree $15/4$ and zero final charge at every vertex. The argument gives no matching lower bound as the gap decreases. The choice of $T$ is the least integer at least four satisfying the sufficient scalar test $G(T+1)<\varepsilon$ and makes no claim of optimality for the method.

## 7. Formal proof

[The main formal statement](../../lean/ColourLogAnswer.lean) proves Theorem 1 with a sequence length bound as well as the per-vertex bound. The formal argument uses a potential for three phases of a window, and the extension lemmas retain the exterior move counts and final colours. They suffice for the induction without an assertion about the full projected sequence. In the margin estimate the formal budget at a tight vertex is 66 times its subtree size. The formal proof establishes the local structural facts it needs and can restore all the relevant attachments together. The [verification notes](README.md#verification) distinguish the exact theorem from two specialized statements. The comparison of constants and the discussion of earlier work are written arguments.
