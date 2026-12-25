# Degree order does not improve the competitive ratio

## 1. Question and answer

[Joon Kim, §7, p. 18](https://arxiv.org/pdf/2612.19472v1#page=18) asks whether degree-ordered arrivals permit a better online ratio for fractional two-sided bipartite matching.

The answer is **no**. Even if there are just two different final degrees, and the algorithm knows the entire labeled degree list, the bipartition, and the order before any edge is revealed, the competitive ratio cannot improve.

The order is nonincreasing in final degree, with arbitrary ties. As in [Kim, §2 and Appendix A](https://arxiv.org/pdf/2612.19472v1#page=3), when a vertex arrives the algorithm learns its edges to earlier vertices and immediately fixes their nonnegative weights. Each vertex has capacity one. The value is the sum of the edge weights. A ratio $c\ge0$ means value at least $c$ times the maximum cardinality of an offline matching on every input.

**Transfer theorem.** Any ratio $c$ achievable on the degree-ordered instances just described is achievable in arbitrary order, without knowing the number of vertices or their bipartition. It suffices to assume the ordered guarantee on equal-sized sides. The conclusion holds even on general simple graphs with the same vertex capacities and integral benchmark.

A single positive degree would be different. On a $D$-regular bipartite graph, assigning $1/D$ to each edge saturates every vertex and is optimal. The same observation handles isolated vertices if zero is also permitted. The construction below uses two *positive* degrees and no isolated vertices.

The formal hypothesis `TwoLevels` permits *at most* two values. A rule for exactly two positive degrees extends to this setting. Its ratio is at most one, as seen on the disjoint union of one edge and $K_{2,2}$. On the extra cases, use the regular rule on the nonisolated vertices or return zero on an edgeless input. The initial degree list tells the rule which case applies.

## 2. Constructing the ordered instance

Fix an ordinary horizon $n\ge1$ and an integer $D>n$. Write $[m]=\{0,\ldots,m-1\}$. Let $g_{ij}$ denote adjacency in the input, indexed in arrival order. The reduction uses a bipartite graph with identical labels on the two sides.

On **each** side take

* $D-n$ initial vertices,
* $nD^2$ main vertices $(i,a,b)$ with $i\in[n]$ and $a,b\in[D]$,
* $n^2 D$ final vertices $[i,j,a]$ with $i,j\in[n]$ and $a\in[D]$.

The brackets distinguish the last two types. The only edges go between the sides.

1. Join each initial vertex to every opposite main vertex.
2. Join a left $(i,a,b)$ to a right $(j,a,b)$ exactly when $g_{ij}$ holds.
3. For every ordered pair $(i,j)$, use one of the following two rules.
   * If $g_{ij}$ holds, place all $D^2$ edges between the left and right groups $[i,j,*]$.
   * If it fails, join each $[i,j,a]$ on either side to all opposite $(i,a,b)$ as $b$ varies.

For the third rule the pair $(i,i)$ is included. This supplies a group for the missing diagonal of a simple graph.

The initial degree is $nD^2$. Each final degree is $D$ in either case. A main vertex $(i,a,b)$ has $D-n$ initial neighbors. For each $j$ it has exactly one more neighbor, either $(j,a,b)$ or $[i,j,a]$ on the other side. Its degree is therefore $D$. All degrees are independent of the input.

Present the initial vertices first. Then present the main vertices in blocks of increasing $i$, and put the final vertices last. Use any fixed ordering within these groups. This is a legal degree order since $nD^2>D$. The entire list of vertices, degrees and sides can be supplied before any arrivals.

When original vertex $i$ arrives, the edges needed to expose block $i$ are known. In particular, none of the decisions in this block uses an edge to a final vertex. Even if two input graphs have different completions, their ordered instances coincide up to the end of each common prefix of blocks. This is why the construction puts the adjustable edges at the end.

## 3. Transferring weights

Write $X$ for the ordered algorithm's weights, with the left endpoint first. Put

$$
B_{ij}=\sum_{a,b\in[D]}X_{(i,a,b),(j,a,b)},\qquad
x_{ij}=\frac{B_{ij}+B_{ji}}{2D^2}.
$$

The simulation outputs $x_{ij}$ at the end of the block of the later endpoint. Both summands have become irrevocable by then. They vanish for nonedges, and the two orientations need not have received equal weights. The row sum of $B$ at $i$ is at most $D^2$ by the left capacities. The column sum is at most $D^2$ by the right capacities. Thus $x$ respects every unit capacity.

For a matrix $Y$ let $m(Y)=\sum_{i,j}Y_{ij}$. For the bipartite matrix $X$ this counts weight once. For a symmetric matrix on the original graph it counts each undirected edge twice.

Let $z$ be the symmetric indicator matrix of any matching in the input. Copy it at each $(a,b)$ between the two main sides. Its row and column bounds give a matching with $D^2 m(z)$ edges. Thus $cD^2m(z)\le m(X)$. All edges outside the main copies have an initial or final endpoint. Charging them to these endpoints gives

$$
m(X) \le m(B)+2(D-n+n^2D)
        =D^2m(x)+2(D-n+n^2D).
$$

The charge may include a final-to-final edge twice, which is harmless. Consequently

$$
c\,m(z) \le m(x)+\frac{2(D-n+n^2D)}{D^2}.
$$

For fixed $n$ the loss is at most $2(1+n^2)/D$. One choice of $D$ works simultaneously for every input on $n$ vertices, every comparator and every history.

## 4. One strategy for all horizons

Use the preceding construction at horizon $N$ with loss at most $1/N$. On any fixed input of size $n\le N$ append isolated vertices to reach $N$. Here padding takes place **before** applying the construction. The ordinary input may be padded freely because the reduction enforces degree order only on the larger bipartite instance. The padded response is zero on all new pairs. The comparator extends by zero, so the projected response on the first $n$ vertices has the same guarantee.

Take a common subsequence of horizons on which every edge weight of every finite input converges. Such a subsequence exists by diagonal extraction, since there are countably many labeled finite graphs and all weights lie in $[0,1]$. Discard the finitely many horizons too small for each coordinate. Equivalently, as in the formal proof, use a single ultrafilter extending the cofinite filter on the positive integers.

The limits satisfy the support, nonnegativity, symmetry and capacity constraints. For each fixed matching the loss tends to zero. For two inputs sharing a prefix, even of different lengths, all sufficiently long padded runs agree on that prefix. Their limiting outputs agree there as well. Thus the weight of each edge is a function of exactly the history available at the later endpoint, independent of the eventual length of the stream. This proves the transfer theorem.

This compactness argument concerns the existence of a strategy. There is also a finite way to apply the reduction to a strict improvement. For a fixed gap, [Tang's finite adversary, §§4–5](https://arxiv.org/pdf/2602.18049v1#page=10) has a common finite upper bound on its number of vertices. With $s$ steps starting with $N_0$ vertices it uses at most $2^sN_0$, since a step adds at most the current number of vertices. Append isolates to that common horizon. Choose the loss smaller than the gap. On the nonempty matching instances the additive loss cannot absorb the proposed improvement.

## 5. The existing benchmark and related work

The converse for ordinary bipartite matching needs no construction. An unrestricted algorithm can ignore the extra information. The common optimum is therefore the one achieved by [Wang and Wong](https://arxiv.org/abs/1305.1694) and proved optimal by [Tang, Theorem 1.1](https://arxiv.org/pdf/2602.18049v1#page=2), approximately $0.5261048$. For randomized fractional rules evaluated in expectation on each fixed input, the expected edge weights form a deterministic feasible rule with the same guarantee. Their dependence on the revealed prefix follows by using common random choices until two inputs diverge.

For the constant, [Kim, Appendix A.2](https://arxiv.org/pdf/2612.19472v1#page=21) writes the ratio as $1/(1+P(\kappa))$, where

$$
P(u)=\left(\frac{u+1}{2}\right)^{(u+1)/(2u)}
     \left(\frac{u-1}{2}\right)^{(u-1)/(2u)},\qquad \coth\kappa=\kappa.
$$

Tang maximizes $1/(1+P(u))$ over $u\ge1$, with the continuous endpoint value at one. Indeed $(\log P)'(u)=(2u-\log((u+1)/(u-1)))/(2u^2)$ for $u>1$. Its numerator is strictly increasing from $-\infty$ to $+\infty$ with its only zero at $\kappa$.

[Aamand, Chen and Indyk, Appendix E](https://arxiv.org/pdf/2110.11439v3#page=19) use multiple hard instances and a shared group of extra vertices to equalize offline degrees in one-sided matching. In our two-sided setting the extra vertices themselves must also arrive in degree order. The initial vertices make the main degree large enough for the final groups to fit at the end. Switching each final group between a complete bipartite block and edges to main vertices fixes the degrees on both sides without disclosing future incidences.

The result addresses the first question in Kim's §7. The separate question about the matching number of the dynamic sparse support remains outside its scope. A bounded search located no earlier resolution of the degree-order question. Priority remains unconfirmed.
