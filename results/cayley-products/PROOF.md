# Induced abelian Cayley hosts of Cartesian products

## Two questions

For a finite nonempty simple graph $G$, write $\eta(G)$ for the least order of a finite abelian group $A$ for which there is an injection $f:V(G)\to A$ and a symmetric set $S=-S\subseteq A\setminus\{0\}$ with
$$
xy\in E(G)\quad\Longleftrightarrow\quad f(x)-f(y)\in S.
$$
This is equivalent to disjointness of the ordered differences of edges and those of nonedges. Coordinates in a Cartesian product are adjacent exactly when one coordinate changes and that change follows an edge.

[Fokam Souop and Bitjoka, Problem 3](https://arxiv.org/pdf/2609.01486v3#page=20) ask how much smaller $\eta(G\square H)$ can be than the upper bound $\eta(G)\eta(H)$ of their Theorem 18, and whether equality characterizes any natural class. We prove the following.

1. For arbitrarily large $n$ there is a connected $n$-vertex graph $G$ with $\eta(G\square G)/\eta(G)^2\le (4+o(1))/n$. A single labeling works for every choice of two factors of order $n$, with a connection set depending on the edges.
2. Among connected graphs of maximum degree at most two, equality holds exactly when at least one factor is regular. More generally $\eta(P_a\square X)=(a+1)|X|$ for every connected abelian Cayley graph $X$ of valency $r$ and $a\ge\max(4,r+1)$.

## A shared quadratic coordinate

The parabola is a classical Sidon labeling, recalled in [§4 of the follow-up](https://arxiv.org/abs/2611.38607). The idea of separating collisions with a secondary label also appears in [the transfer theorem, Theorem 7.1](https://arxiv.org/abs/2611.38617). Here one extra field coordinate serves all Cartesian directions at once.

Choose an odd prime $p\ge n$. Identify the vertices of each of $k$ graphs of order at most $n$ with distinct elements of $\mathbb F_p$ within that factor. Use the injection
$$
(x_1,\ldots,x_k)\longmapsto (x_1,\ldots,x_k,\sum_i x_i^2)
\quad\text{in }\mathbb F_p^{k+1}.
$$
The support of the first $k$ components of a difference specifies which coordinates changed. If it consists of the single index $i$, the difference gives both $d=x_i-y_i\ne0$ and $e=x_i^2-y_i^2$. Thus $e/d=x_i+y_i$, and division by two recovers the ordered pair. This determines adjacency. No difference with any other support can represent an edge. Taking the actual edge differences as $S$ proves the upper bound $p^{k+1}$.

For completeness, at each order $m$ there are at most $m$ abelian group types by the classification theorem and the elementary bound on the number of partitions of a prime exponent $e$ by $2^e$. There are at most $m^n$ injections of $n$ labeled vertices and at most $2^{m-1}$ connection sets per group. For $m\le n^2/2-4n\log_2 n$, summing through $M=\lfloor n^2/2-4n\log_2 n\rfloor$ bounds the number of realizable labeled graphs by $M^{n+2}2^M=o(2^{\binom n2})$ as in the source's Proposition 24. Almost every graph is connected, since the probability of a component of size at most $n/2$ is bounded by $\sum_{j=1}^{\lfloor n/2\rfloor}\binom nj2^{-j(n-j)}=o(1)$. For almost every labeled $G$, using the least odd prime at least $n$, which is $(1+o(1))n$ by the prime number theorem, we obtain for every fixed $k\ge2$
$$
\frac{\eta(G^{\square k})}{\eta(G)^k}\le (2^k+o(1))n^{1-k}.
$$
For a sufficiently large fixed $n$ and any such $G$ with $\eta(G)>p$, the ratio also tends to zero exponentially as $k$ grows.

### A limitation of sums of independent labels

A labeling is separable if it is a sum of functions of the individual coordinates. The above order of growth is best possible within this family, even if the functions may depend on the graph. In fact, for almost every $G$ on $n$ vertices a separable realization of $G^{\square k}$ requires order at least $(1/4-o(1))n^{k+1}$ for fixed $k\ge2$.

To see this, it suffices to consider groups of order $m\le n^{k+1}$. For an injective first-coordinate labeling $b$, partition the $\binom n2$ unordered pairs into $q$ classes by their differences up to sign. A necessary condition is that each class has uniform adjacency. For any fixed $b$ its probability is $2^{q-\binom n2}$. The union bound over orders, group types and injections above shows that, with probability $1-o(1)$, every admissible $b$ loses at most $(k+3)n\log_2 n$ classes relative to $\binom n2$. The exceptional probability is at most $n^{(k+1)(n+2)}2^{-(k+3)n\log_2 n}=o(1)$. The edge count is $(1/4+o(1))n^2$ with probability tending to one, by Chebyshev. Hence the set $D$ of ordered edge differences of $b$ has size at least $(1/4-o(1))n^2$.

Write a product label as $b(x)+c(y)$, where $y$ is the tuple of remaining coordinates. The map $(d,y)\mapsto d+c(y)$ on $D\times V(G)^{k-1}$ is injective. Otherwise $d+c(y)-c(y')=d'$ with $y\ne y'$ would make a difference with at least two changed coordinates equal to an edge difference. This proves the claim. We make no assertion of this lower bound for general product labelings.

## When equality holds

The product upper bound follows by taking the product group and permitting a connection in exactly one factor. A graph attaining its order as $\eta$ must be regular, since it fills the entire Cayley graph. Thus $\eta(P_a)=a+1$ for $a\ge3$, by deleting one vertex from a cycle. The other connected graphs of maximum degree at most two are $K_1,K_2$ and cycles, all abelian Cayley graphs. Two such regular factors give equality by order.

For $a,b\ge3$, put $L=(a+1)(b+1)-1$ and map the grid to $i+(a+1)j\bmod L$ for $0\le i<a$, $0\le j<b$, with generators $\pm1,\pm(a+1)$. Every raw difference has absolute value at most $L-a-2$, so equality to zero or a generator modulo $L$ must already hold over the integers. Since $|\Delta i|\le a-1$, these cases are exactly equality of vertices and the grid edges. Hence two irregular factors give strict inequality. This uses the elementary cyclic grid construction, also appearing in the square case in [the follow-up](https://arxiv.org/abs/2611.38607), Proposition 4.4. [Badalov, Theorem 1](https://doi.org/10.6084/m9.figshare.35185552) proves that this very labeling is optimal and classifies the optimal hosts when both sides are at least four. The [square-grid solution](https://the-omega-institute.github.io/trureturing-mdbook/Problems/fokam-souop-bitjoka-2026-square-grid-abelian-cayley.html) gives the stronger exact square value.

### Long paths and regular layers

Let $X$ be a connected abelian Cayley graph of order $b$ and degree $r$. Suppose $P_a\square X$, $a\ge3$, is induced in a Cayley graph on $A$ of degree $d\ge r+2$, with $h=|A|-ab$ missing vertices. Count edges to those vertices by degree deficit to get
$$
dh\ge ab(d-r-2)+2b.
$$
For $d\ge r+3$ and $a\ge r+1$, this implies $h\ge b$, since $(a-1)(d-r-2)\ge r$. Assume henceforth $d=r+2$. Every interior vertex is saturated, meaning that all its host neighbors are in the product.

We use the commuting-square idea of [Fokam Souop and Bitjoka, Proposition 4.8](https://arxiv.org/abs/2611.38617) and the interior-step argument in [Badalov, §2](https://doi.org/10.6084/m9.figshare.35185552). For two vertices $u,v$ their common host neighbors are permuted by $y\mapsto u+v-y$. If one of $u,v$ is saturated, all these common neighbors occur in the product. Consequently, if there is exactly one such neighbor $x$, then $u+v=2x$. If there are exactly two and $u+v\ne 2x$, the other is $u+v-x$.

Suppose $a\ge4$, numbering path layers from zero. At a vertex $x$ in layer one, its two path neighbors have just $x$ in common and the one in layer two is saturated. Write these neighbors as $x-s_x$ in layer zero and $x+s_x$ in layer two. For a layer-one edge $x,x+t$, the pair $x-s_x,x+t$ has precisely two common neighbors, $x$ and the layer-zero copy of $x+t$. The latter endpoint of the pair is saturated, and $t\ne s_x$. Reflection identifies that copy as $x+t-s_x$. Thus $s_{x+t}=s_x$. Connectivity of $X$ gives a constant $s$ throughout layer one.

At $x-s$ the actual product neighbors are $x$ and the vertices $x+t-s$ as $x+t$ ranges over the layer-one neighbors in $X$. None equals $x-2s$ since $s\ne-s$ and $t\ne-s$. But $x-2s$ is a host neighbor. These $b$ missing vertices are distinct by translation. This proves the general assertion.

### Short paths

For $X=K_1$ the path alone gives equality. For $K_2$, the cut bound gives $dh\ge2a(d-3)+4>d$ for $d\ge3$, so $h\ge2$. Only $a=3$, $X=C_b$, remains. We need consider only $d=4$. For $b\ne4$ the two cycle neighbors of each middle vertex $x$ are saturated and have only $x$ in common. By reflection consecutive cycle differences are constant. Their step has order $b$, so $b$ divides $|A|$. Nonregularity gives $|A|>3b$, as required.

For $b=4$, suppose $|A|<16$. The cut bound gives at least two holes, so $|A|=14$ or $15$. The group has at most one nonzero involution, since two would generate a subgroup of order four. The symmetric set $S$ of size four therefore contains no involution, by parity.

First, the two cycle neighbors of a middle vertex $x$ cannot be $x\pm s$. If they were, their two common neighbors would be $x$ and the opposite middle vertex $z$. Reflection fixes $x$ and hence $z$, so $\delta=z-x$ has order two. Now $S$ contains $\pm s,\pm(s+\delta)$. These four are distinct, since $s+\delta=-s$ would imply $s$ has order four. It follows that $S+\delta=S$, making $x,z$ have identical neighborhoods, contrary to their different path neighbors.

Translate one middle vertex to zero and write its cycle neighbors as $s,t$. Thus $S=\{\pm s,\pm t\}$, and the opposite corner is $s+t$ by reflection. At each middle vertex $w$ write its two cycle neighbors as $w+u,w+v$. Its two path neighbors $w-u,w-v$ have just $w$ as a common neighbor in the product. In the host they have another, $w-u-v$, since $u+v\ne0$. These missing vertices range over
$$
-s-t+\{0,3s,3t,3s+3t\}.
$$
At order 14, multiplication by three is injective, giving four distinct holes. At order 15 there are only three holes, so one is used twice and is adjacent to four different outer vertices. It is isolated among the holes. Yet the holes have total degree 12 and send eight edges to the product, so they span two edges on three vertices, impossible with an isolate. This excludes both orders and completes the classification.
