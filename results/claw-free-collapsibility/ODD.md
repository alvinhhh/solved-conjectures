# The odd-degree analogue already fails on line graphs

For every $n\ge8$ there is a claw-free graph $G_n$ of maximum degree three with
$$
  C(I_n(G_n))=2n-1>2(n-1).
$$
Here $I_n$ and elementary collapses have the conventions of [the companion proof](PROOF.md). This rules out extending the even-degree answer in the paragraph before [Kim and Lew, Problem 8.2](https://arxiv.org/pdf/1912.12605v1#page=32) by using the coefficient $\lceil(\Delta+1)/2\rceil$ at every odd degree. It gives neither a rainbow counterexample nor an exact value of their extremal function for all subcubic graphs. Their Proposition 7.2 uses the dodecahedron, which has induced claws, and at $n=8$ gives the larger lower bound 16 without the claw-free restriction.

## Construction

Start with $K_4$. Replace each edge $e$ by an internally disjoint path of length $2r_e+1$ with $r_e\ge1$ and $\sum_e r_e=n-2$. For example, choose five $r_e=1$ and the last $r_e=n-7$. The resulting graph $H$ has $2n$ vertices and $2n+2$ edges. Set $G_n=L(H)$, with two distinct edges adjacent when they meet. Each neighborhood is covered by the cliques of edges at the two endpoints. No edge joins two degree-three vertices and some edge has endpoints of degrees three and two. Hence $G_n$ is claw-free with maximum degree exactly three.

An independent $n$-set of $G_n$ is a perfect matching of $H$. On the path for $e$ such a matching uses either the odd-position edges, matching both original endpoints, or the even-position edges, matching neither. Indeed the $2r_e$ internal vertices must all be matched, so the number of matched endpoints on this path is even, and each choice forces a unique alternation. Thus the three perfect matchings of $K_4$ index exactly three independent $n$-sets.

Write $P_i$ for all odd-position edges and $Q_i$ for all even-position edges on the two paths corresponding to matching $i$ of $K_4$, $i=0,1,2$. These six nonempty sets partition $V=V(G_n)$, since the three matchings partition $E(K_4)$. The three forbidden sets are exactly
$$
 M_i=P_i\cup\bigcup_{j\ne i} Q_j.
$$

## Upper bound

Let $N=|V|=2n+2$. A face of $X=I_n(G_n)$ is the complement of a set meeting every $M_i$. No singleton meets all three. The pairs meeting all three are precisely pairs from two different $Q$ groups and pairs from $Q_i,P_i$. Each such pair gives a facet of size $N-2$.

For a pair from $Q_i,Q_j$ select any vertex of $P_k$ for the third index $k$. For a pair from $Q_i,P_i$ select any vertex of $P_j$ with $j\ne i$. In each case among the three vertices just specified only the original pair meets every $M_i$. Their complement is a free $(N-3)$-element face with the original facet as greatest coface. Remove this interval for each pair. Each interval is still available when reached, since the free face has only one containing facet in the original complex. All remaining faces have size at most $N-3$ and can now be removed one maximal face at a time.

## Lower bound by parity

The following argument works for an arbitrary family of three forbidden sets as displayed above. It requires no topological collapse theorem. Use values in $\mathbb F_2$. Assign each vertex a color $i$ with $v\in M_i$. In particular, $P_i$ has color $i$, and $Q_i$ may be given color $i+1$ modulo three. Fix $p_i\in P_i$. The complement of any two of the three marked vertices is a nonface, since it contains the remaining $M_i$.

For the current complex $K$, initially $X$, maintain a symmetric function $c$ on triples of distinct vertices with the following properties.

1. It vanishes unless the complement of the triple belongs to $K$.
2. Its four values on the triples of any four distinct vertices sum to zero.
3. Its value on $\{p_0,p_1,p_2\}$ is one.

Initially take the indicator that the three colors are distinct. Every such triple meets all three forbidden sets. Four vertices with three represented colors give exactly two triples of distinct colors, and all other quadruples give none. Extend $c$ by zero on repeated arguments. The four-term equation then also holds on tuples with repetitions, by cancellation.

Suppose a collapse with free face $s$, $|s|\le N-4$, and greatest coface $t$ is performed. If no triple of value one has complement containing $s$, the function still works. Otherwise $t$ contains a face of size $N-3$, so choose $w\in t\setminus s$. Define
$$
 b(x,y)=
 \begin{cases}
 c(w,x,y) & x,y\notin s,\\
 0 & \text{otherwise},
 \end{cases}
 \qquad
 c'(x,y,z)=c(x,y,z)+b(x,y)+b(x,z)+b(y,z).
$$
Whenever $b(x,y)=1$, the face $V\setminus\{w,x,y\}$ contains $s$ and therefore lies in $t$. As $w\in t$, the complement of $\{x,y\}$ is also in the current complex. Thus every new nonzero triple still has complement in $K$, by downward closure, and no marked pair has nonzero $b$, since the current complex is a subfamily of $X$. Any triple whose complement contains $s$ has new value zero by the four-term equation on $w,x,y,z$. Finally the four-term equation is preserved because each pair occurs twice, and the marked value remains one.

These properties cannot hold in the void complex. Hence no sequence with costs at most $N-4$ suffices. Together with the explicit collapses this gives $C(X)=N-3=2n-1$.
