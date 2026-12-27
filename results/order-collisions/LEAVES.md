# Which collisions survive every choice of leaves?

The [bounded test](PROOF.md) decides [Question 8.4](https://arxiv.org/pdf/2612.39302v1#page=12) on a given graph. Here is a structural obstruction that also characterizes when one can make the test pass by attaching leaves.

In a connected component consider a partition into two sides $X,Y$ in which the edges between the sides form a complete bipartite graph $P\times Q$ for some $P\subseteq X$, $Q\subseteq Y$. We call it a **split** when both sides have at least two vertices. The obstruction is a split satisfying both conditions

* some two distinct vertices of $P$ are joined by a path inside $X$,
* some two distinct vertices of $Q$ are joined by a path inside $Y$.

**Theorem.** It is possible to attach finitely many private leaves to the vertices of $G$, allowing zero at any vertex, so that the resulting graph gives exactly $N(G)$ distinct polynomials if and only if there is no such obstruction. The number of new vertices needed is bounded in terms of the cycle rank $r$ alone. One can find a suitable attachment, or certify impossibility, in $2^{O(r^2\log(r+1))}$ times polynomial work in the size of $G$.

Adding leaves creates no simple cycles, hence changes neither the circulation classes nor $N$. It may change which polynomials coincide.

## Necessity

Choose the two paths in an obstructing split. Put $X$ before $Y$ and order each path increasingly in its chosen direction. Reverse the order within $Y$. Joining the paths into a simple cycle by two crossing edges gives circulations $p+q$ and $p-q$, where $p,q$ are the two positive path lengths. Thus the absolute profiles differ.

The polynomials agree. In a supported permutation, reverse each cycle internal to $Y$. In each mixed cycle reverse every maximal run of vertices in $Y$, keeping its two adjacent vertices of $X$ in place. The two ends of each run lie in $Q$ and the two adjacent vertices in $P$, so the replacement is valid. This involution preserves cycle counts and fixed points. Every internal comparison along a reversed run is preserved in the new order and the crossing comparisons are unchanged. This works with any attached leaves by placing each on the side of its parent, and with all other components unchanged. The same obstruction even survives the attachment of arbitrary rooted trees.

## Principal minors determine the absolute profile in the absence of the obstruction

Suppose there is no obstruction. We first show that if two orders give the same polynomials on **every induced subgraph**, with the orders restricted, then they are similar.

On each connected component take the matrix $A$ over $\mathbb Q(t)$ with ones on the diagonal. On an edge write $A_{uv}=t$ if $u<v$ and $1$ otherwise. Nonedges have entry zero. Use the other order to define $B$. For each vertex subset $S$,
$$
 \det A[S]=(-1)^{|S|}E_{G[S],<}(-1,1,t)
$$
by the sign of a permutation. Therefore all corresponding principal minors agree. Both matrices are irreducible by connectivity and bidirectional support.

We use [Chatterjee, Ghosh, Gurjar and Raj, Theorem 1.1](https://www.cse.iitb.ac.in/~rgurjar/papers/PMESTOC25.pdf#page=2) on principal minor equivalence. It applies to irreducible matrices over any field. Up to diagonal conjugation and possible transposition, $B$ can be obtained from $A$ by a sequence of operations of the following form, with both sides of size at least two and the off-diagonal blocks of rank one:
$$
 \begin{pmatrix}M&p q^{\mathsf T}\\u v^{\mathsf T}&N\end{pmatrix}
 \ \longmapsto\
 \begin{pmatrix}M&p u^{\mathsf T}\\q v^{\mathsf T}&N^{\mathsf T}\end{pmatrix}.
$$
Here each displayed lower-case letter is a column vector. With symmetric support, $p,v$ have identical support $P$ on the first side, and $q,u$ identical support $Q$ on the second. The support is thus preserved, and each operation corresponds to a split of the original graph.

For every simple cycle the unordered pair of products of entries around it in the two directions is invariant. This is immediate for a cycle internal to a side. On a crossing cycle, assume first that no two vertices of $Q$ can be joined inside the second side. Each visit there uses a single vertex $y$. The product along $x,y,x'$ is $p_x q_y u_y v_{x'}$, unchanged by the swap of $q,u$. If instead the first side has no such path, every visit to it uses a single vertex $x$. The new product along $y,x,y'$ is $q_y v_x p_x u_{y'}$, the old product in the reverse direction. The second side has been transposed, so the product on the whole traversal is the old reverse product in this case. At least one case applies by assumption.

Diagonal conjugation telescopes around cycles and transposition swaps directions, so the pair is invariant throughout. In the original and final matrices these products are the powers of $t$ recording the two ascent counts. The absolute circulations therefore agree. This proves the assertion by [Theorem 6.3 and its proof](https://arxiv.org/pdf/2612.39302v1#page=9).

## Marking at most $5r$ vertices

Discard bridges and isolated vertices temporarily. Mark each vertex of degree at least three. In each maximal path of degree-two interiors mark one interior vertex if there is one. Include paths that return to their initial vertex, and mark one vertex on each pure cycle component. Let $W$ be the marked set. In a component of rank $s$ with branch vertices, the degree sum after suppressing degree-two interiors bounds the number of branch vertices by $2s-2$ and the number of paths by $3s-3$. A pure cycle has rank one. Thus $|W|\le5r$.

Let $U$ range over vertex supports of disjoint unions of long cycles, including the empty union. A path interior is taken in full or missed entirely, so
$$
 U'\cap W\subseteq U\cap W\quad\Longrightarrow\quad U'\subseteq U.
$$

For a given order let $D_U(x,t)$ count oriented unions of long cycles with support exactly $U$, marking cycles by $x$ and ascents by $t$. For any deleted set $S$ the polynomial on $G-S$ is
$$
 E_{G-S}=\sum_{U\cap S=\varnothing}D_U(x,t)
 \sum_j m_j(G-S-U)(xt)^j(xy)^{n-|S|-|U|-2j}. \tag{1}
$$
For two nonsimilar orders some $D_U$ must differ, by the induced-subgraph assertion. Choose an inclusion-minimal such $U$. For $S=W\setminus U$ the only surviving supports are contained in $U$, and all proper subsets give equal terms in (1). Hence $E_{G-S}$ differs, since the matching factor is nonzero.

## One attachment works for all pairs

For $i\in W$ attach $L_i$ private leaves, with $d=\sum L_i$. For a fixed original order, any extension gives the same polynomial, which divided by $(xy)^d$ equals
$$
 \sum_{S\subseteq W}\left(\prod_{i\in S}L_i\right)(t/y)^{|S|}E_{G-S}(x,y,t). \tag{2}
$$
Indeed a leaf is either fixed or transposed with its parent. There can be just one such transposition at each selected parent. Formula (2) remains valid when some counts are zero.

Use the box of the [bounded test](PROOF.md), with radius $H$. There are at most $K=(2H+1)^{2r}$ ordered pairs of vectors to test. Take representatives for the nonsimilar feasible pairs, determined before adding leaves. For each pair the difference in (2) is a nonzero multiaffine polynomial in the $L_i$ over $\mathbb Q(x,y,t)$, by the preceding deletion argument. Set one $L_i$ at a time in $\{0,1,\dots,K\}$. For each still-nonzero difference at most one value makes it identically zero in the remaining variables. Thus some choice preserves all differences, and the final graph has at most $5rK$ new leaves.

Every new order restricts to one on $G$. The original fundamental cycles and the conditions of the box test are unchanged when the spanning forest is extended by the new edges. The bounded test applied to the enlarged graph now excludes **all** collisions between nonsimilar orders.

All choices are effective. Enumerate the at most $2^{5r}$ deletions in (2) and compute their order polynomials by the directed flow and matching enumeration in the test, restricting each chosen order. At each substitution try the $K+1$ candidates and compare integer coefficients after clearing the common power of $y$. Polynomial degrees in $x,y,t$ before clearing are bounded by the original size and the number of marked vertices. The products of substituted counts need $O(1+r\log(K+1))$ bits. This gives the claimed complexity. Without knowing if an obstruction exists, report impossibility if any initial difference is identically zero. By the preceding proof this implies an obstructing split, and the corresponding pair together with its zero coefficient table is a verifiable certificate.
