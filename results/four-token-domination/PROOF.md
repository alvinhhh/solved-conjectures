# The domination number of the four-token graph of K_{2,9} is 45

[Overview](README.md) · [Formal reduction](../../lean/NineTokenAnswer.lean) · [Reproduction program](verify.py)

**Theorem.** γ(F₄(K_{2,9})) = 45.

The upper bound is an explicit set. The lower bound is a hand reduction to two finite statements, each decided by an exhaustive C program in this package.

## 1. Definitions

K_{2,9} has parts {a,b} and [9] = {0,…,8}. The vertices of F₄ = F₄(K_{2,9}) are the C(11,4) = 330 four-element subsets of {a,b} ∪ [9]. Two are adjacent when their symmetric difference is an edge {x,i} of K_{2,9}, with x ∈ {a,b} and i ∈ [9]. A set D of vertices is *dominating* if each vertex is in D or adjacent to a member of D, and γ is the least size of a dominating set.

The letters Q, T, P always denote a 4-set, a triple and a pair of [9]. The vertices are

- Q (126 of them), adjacent to a+T and b+T for each T ⊂ Q;
- a+T and b+T (84 each), adjacent to each Q ⊃ T and to {a,b}+P for each P ⊂ T;
- {a,b}+P (36), adjacent to a+T and b+T for each T ⊃ P.

There are no other adjacencies. For a set D of vertices put

- D₀ = {Q : Q ∈ D}, and q = |D₀|;
- D_a = {T : a+T ∈ D}, D_b = {T : b+T ∈ D}, U = D_a ∪ D_b, and u = |U|;
- G = the graph on [9] whose edges are the pairs P with {a,b}+P ∈ D, and g = its number of edges.

A set of points is *G-independent* if it contains no edge of G. Put F₀(U) = {Q : Q contains no triple of U} and N = N(U) = |F₀(U)|.

## 2. Upper bound

`data/witness45.json` lists 45 vertices: 6 of type Q, 28 of type a+T or b+T, and 11 of type {a,b}+P. `code/verify_witness.py` builds all 330 vertices, uses the symmetric-difference definition of adjacency directly, and finds none undominated. Hence γ ≤ 45.

## 3. Reduction for the lower bound

Suppose D is dominating and |D| ≤ 44.

**Duplicate triples.** Suppose T ∈ D_a ∩ D_b. Choose a pair P ⊂ T, delete b+T from D, and add {a,b}+P (which may already be present). The result still dominates:

- b+T itself is adjacent to {a,b}+P;
- the other vertices that b+T dominated are the 4-sets Q ⊃ T and the vertices {a,b}+P′ with P′ ⊂ T, and all of these are adjacent to a+T, which remains.

The size does not increase, U is unchanged, and |D_a ∩ D_b| drops by one. Repeat until D_a ∩ D_b = ∅.

**Padding.** Now add 4-sets Q or vertices {a,b}+P not yet in D until |D| = 44. There are 162 such vertices, so this is possible. It preserves domination and creates no duplicate. Therefore

> (1) u + q + g = 44.

**Necessary conditions.** A vertex Q is dominated only if Q ∈ D₀ or Q contains a triple of U. So

> (2) F₀(U) ⊆ D₀, and in particular N ≤ q.

Let T be any triple. Since D_a ∩ D_b = ∅, at least one of a+T, b+T is not in D. That vertex must have a neighbour in D, so

> (3) every triple T contains an edge of G or lies in a member of D₀. Equivalently, D₀ covers every G-independent triple.

We ignore the condition for the vertices {a,b}+P. Dropping a necessary condition can only enlarge the set of candidates, which is safe for proving impossibility. It remains to show that no (U, D₀, G) satisfies (1)–(3). We split on the integer 5N + 12u.

## 4. Inner region: 5N + 12u ≤ 368

### 4.1 What is tested

By (2), D₀ consists of F₀(U) and q − N further 4-sets. Together with the g edges of G these are q − N + g = 44 − u − N items. By (3), these items must *hit* every triple that lies in no member of F₀(U). A pair hits the triples containing it (7 of them), and a 4-set hits the triples inside it (4 of them). So a solution requires

> (4) 44 − u − N ≥ 0, and the triples outside the shadow of F₀(U) can be hit by at most 44 − u − N items, each a pair or a 4-set.

Condition (4) depends only on U, up to isomorphism, and accounts for every choice of D₀ and G at once.

### 4.2 All relevant U are generated

For a family U of triples on n points let f_n = N + 2u. For a point v let U − v be the triples of U avoiding v, on the remaining n − 1 points, with parameters u_v and N_v. A 4-set avoiding v contains no triple of U − v exactly when it contains no triple of U. Counting incidences gives

> Σ_v u_v = (n−3)u,  Σ_v N_v = (n−4)N,  Σ_v (N_v + 2u_v) = (n−4)N + 2(n−3)u.

**Lemma.** Every U on 9 points with 5N + 12u ≤ 368 has a point deletion with f₈ ≤ 40. Every family with f₈ ≤ 40 has a deletion with f₇ ≤ 24. Every family with f₇ ≤ 24 has a deletion with f₆ ≤ 13.

*Proof.*
- n = 9: the sum is 5N + 12u ≤ 368 < 9·41.
- n = 8: the sum is 4N + 10u = 4f₈ + 2u, and u ≤ 20. If u ≤ 19 it is at most 198 < 8·25. If u = 20 then N = 0, so every N_v = 0 and every N_v + 2u_v is even. If all were at least 25 they would be at least 26, with sum at least 208, but the sum is 200.
- n = 7: the sum is 3N + 8u = 3f₇ + 2u ≤ 72 + 24 = 96 < 7·14, since u ≤ 12. ∎

So it is enough to list all 6-point families with f₆ ≤ 13, extend to all 7-point families with f₇ ≤ 24, then to all 8-point families with f₈ ≤ 40, and finally to all 9-point families with 5N + 12u ≤ 368. The lists are kept up to isomorphism, which loses nothing: an isomorphism from U − v to its listed representative carries U to an extension of that representative.

### 4.3 One extension step

Extending U by a new point z means choosing a *link* L, a set of pairs of old points, and adding the triples P + z for P ∈ L. The new 4-sets T + z contain no triple of the new family exactly when T ∉ U and T contains no pair of L. Hence

> (5) αN + βu grows by β|L| + α·#{T ∉ U : T contains no pair of L},

with (α,β) = (1,2) in the first two extension steps and (5,12) in the last.

### 4.4 Result

`code/inner.c`, run with argument 44, reports

| stage | count |
|---|---|
| 6 points, f₆ ≤ 13 | 33 classes |
| 7 points, f₇ ≤ 24 | 444 classes (1,595,925 labelled families) |
| 8 points, f₈ ≤ 40 | 5,010 classes (168,464,800 labelled families) |
| 9 points, 5N + 12u ≤ 368 | 8,212,715 extensions |
| extensions with 44 − u − N ≥ 0 | 8,198,425 |
| classes left after counting bounds, searched exactly for (4) | 273,925 |
| cover-search nodes | 20,240,605 |
| **solutions of (4)** | **0** |

So the inner region contains no solution. The 9-point extensions are not reduced up to isomorphism when they are counted, so the same class may occur several times among the 8,212,715.

## 5. Outer region: 5N + 12u ≥ 369

By (1), (2): 369 ≤ 5q + 12u = 5q + 12(44 − q − g) = 528 − 7q − 12g. Hence

> (6) q ≤ (159 − 12g)/7, so g ≤ 13.

Let τ(G) be the least number of 4-sets covering all G-independent triples. By (3), τ(G) ≤ q. `code/outer.c` runs through all graphs on 9 vertices with g ≤ 13 edges up to isomorphism, 22,376 in total, and decides whether τ(G) ≤ ⌊(159 − 12g)/7⌋. Exactly two graphs pass, and for both τ(G) equals the bound:

| G | g | forced q | u = 44 − q − g | G-independent triples | G-independent 4-sets |
|---|---|---|---|---|---|
| one edge | 1 | 21 | 22 | 77 | 126 − 21 = 105 |
| triangle plus three disjoint edges | 6 | 12 | 26 | 8 + 36 = 44 | 3·2·2·2 = 24 |

In both rows 5N ≥ 369 − 12u, which is 105 in the first and 57 in the second. So N ≥ 21 and N ≥ 12 respectively. Since N ≤ q, we get N = q, and (2) gives D₀ = F₀(U).

Now let T be a G-independent triple. By (3) it lies in a member of D₀ = F₀(U), so T ∉ U. Therefore a G-independent 4-set contains no triple of U, that is, it belongs to F₀(U). This gives 105 ≤ 21 in the first row and 24 ≤ 12 in the second, both false.

So the outer region contains no solution either. No dominating set has at most 44 vertices, and with Section 2 this proves γ = 45. ∎ *(computer-assisted)*

## 6. Why the programs are exhaustive

The proof relies on the following properties of the code, established by reading it. They are not formally verified.

**`inner.c`**

1. *Six points.* All 2²⁰ families are scanned. Skipping those with 2u > 13 is safe because N ≥ 0.
2. *Links (`ext`).* The search picks an undecided pair and branches on putting it in L or not. A triple T ∉ U is *live* while it contains no chosen pair and still contains an undecided one. It is charged α once all its pairs are rejected, and each chosen pair is charged β, so at a leaf the cost is exactly (5).
3. *Pruning in `ext`.* Every live triple will either be charged α or be hit by an undecided pair e that is chosen later. In the second case give it the share β/h(e), where h(e) is the number of live triples containing e. The shares taken from e total at most β. So the sum over live triples of min(α, min_e β/h(e)) is a valid lower bound on the remaining cost. The program multiplies by 840, which makes all these divisions exact since h(e) ≤ 6.
4. *Which extensions are kept (`emC`).* On 7 and 8 points an extension is kept only if the new point has the least value N_v + 2u_v. By the Lemma, a point with the least value has a deletion on the previous list, so every class is still produced from that deletion.
5. *Isomorphism (`canon`, `add`).* Points are ordered by an invariant hash, and the least image over all orders consistent with it is stored. The stored value is always an actual relabelling of the family, and table entries are compared in full. So only isomorphic families are ever merged: a hash collision could cost time but not lose a class. A table that fills up stops the program.
6. *Covering (`em9`, `cover`).* The search takes an unhit triple and tries every pair and 4-set that hits it. It prunes only when more triples remain than (budget) × (largest number hit by one item). There is no node limit.
7. *Word sizes.* Sets of 84 triples use 128-bit words. Sets of at most 28 pairs (links on up to 8 points) use 32-bit words, and the 36 pairs on 9 points use 64-bit words.

**`outer.c`**

1. *Graphs.* Graphs with g + 1 edges are obtained by adding every possible edge to every representative with g edges. The stored form is again an actual relabelling, so every class is reached. The counts for g = 0,…,13 are 1, 1, 2, 5, 11, 25, 63, 148, 345, 771, 1637, 3252, 5995, 10120.
2. *Pruning.* Let d(v,w) be the number of uncovered triples containing v and w. A 4-set covers at most two of them, so at least ⌈d(v,w)/2⌉ chosen 4-sets contain both points. Each chosen 4-set through v contains three other points, so at least ⌈Σ_w ⌈d(v,w)/2⌉ / 3⌉ pass through v. Each 4-set has four points, so at least ⌈¼ Σ_v ⌈Σ_w ⌈d(v,w)/2⌉ / 3⌉⌉ are needed. The remaining cases are searched by branching on all 4-sets that contain a chosen uncovered triple, with no node limit.

**Consistency checks**

- The 1,595,925 labelled 7-point families are obtained both from orbit sizes and from a direct labelled search that uses no isomorphism test.
- The number of incidences between 7-point and 8-point families is 971,714,520 counted from either side.
- `small.c` applies the same class lists and cover routine to 7 and 8 points. It finds solutions of (4) at totals 19 and 30, so the cover routine does report solutions when they exist. It finds none at 18 and 29. Its lists are cut off at f₇ ≤ 24 and f₈ ≤ 40, so those zeros are not lower-bound proofs.

## 7. The proposed saving of two

The [AFTD catalogue, OP-2774](https://rainwangphy.github.io/aftd-platform/problems/#OP-2774) asks whether, for every $m\ge7$,

$$
\gamma(F_4(K_{2,m}))\le T(m,4,3)+\lfloor(m-1)^2/4\rfloor-2.
$$

Here $T(m,4,3)$ is the smallest number of triples such that each four-set contains one of them. On nine points split the points into three groups of three in cyclic order. Take the three whole groups as triples and every triple made of two points of a group and one of its successor. There are $3+3\cdot3\cdot3=30$ triples. A four-set containing a full group is covered. With a $2+2$ split one of the occupied groups succeeds the other. With a $2+1+1$ split the successor of the doubled group is occupied. This proves $T(9,4,3)\le30$.

The proposed right side is therefore at most $30+16-2=44$, whereas the minimum is 45. This one counterexample rules out the universal statement. It makes no assertion for $m\ge10$.

[Benítez-Bobadilla, Contreras-Mendoza, Gómez-Galicia and Trujillo-Negrete, §3.2](https://arxiv.org/pdf/2611.15124v1#page=19) give an upper bound of 46 for $m=9$ and report computed minima through $m=8$. [Suvagiya, Theorem 1](https://arxiv.org/pdf/2612.00048v1#page=1) proves the bound without subtracting two for every $m\ge6$. The comparison of small cases following that theorem motivates the stronger question in the catalogue. Neither paper poses this strengthening, and both results remain intact.

## 8. Reproduction and scope

Run `python3 -IB verify.py --full` in this directory. The program checks input hashes and the explicit dominating set, builds the search programs in a temporary directory, runs both exhaustive searches and checks their output. Its short mode omits the inner search and therefore cannot establish the lower bound. The positive control follows a known solution at size 45. Four eligible deletions lead to three distinct parent classes.

The C programs use 64 bits for the 36 pairs on nine points. A 32-bit representation would lose four of the indices. The proof depends on the exhaustive computations, including their implementation and compilation. [The formal theorem](../../lean/NineTokenAnswer.lean) isolates the two required finite results as explicit hypotheses. The upper bound has its own unconditional formal proof.
