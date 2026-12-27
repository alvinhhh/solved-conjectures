# Sharp coefficients at every fixed pair of weights

Use $q,B,O$ from the [variance formula](PROOF.md) and put
$$
 R(G)=\frac{B-9O}{q-O}\qquad(q>O).
$$

**Theorem.** Fix $x,y>0$. Among three-colorable graphs the infimum of $R$ is 18. Among $k$-colorable graphs for every $k\ge4$ it is 12. The infima are unchanged if the graphs must be connected and have girth six in the first case or girth four in the second. Under those restrictions the best ratios on exactly $n$ vertices tend to the stated infima as $n\to\infty$.

The lower bounds follow from the [two inequalities](PROOF.md). The complete graph $K_4$ already gives 12 if triangles are allowed. To impose girth we arrange many cycles of a common even length $\ell$ such that **every** order has a large sum of squared circulations on them. Then we realize their contribution to the supported-permutation law by attaching leaves.

## A random cycle tested against a fixed order

Use three classes of $N$ vertices for $\ell=6$, and four classes of $N$ vertices for $\ell=4$. Fix any order of all these vertices. We will sample a block, meaning a cyclic sequence of $\ell$ vertices. Write $D$ for the sum of the cyclic comparison signs in this sequence. In the two constructions we have
$$
 \mathbb E D^2\ge\mu,\qquad
 (\ell,\mu)=(6,2)\ \text{or}\ (4,4/3).
$$

For length six, take six independent samples, each uniform on its assigned class, in order $A_1 B_1 C_1 A_2 B_2 C_2$. At this stage the two draws from a class can coincide. Let $T$ be the comparison sum for the triangle $A_1 B_1 C_1$. Each edge type occurs twice. Nonadjacent comparisons in the six positions depend on disjoint independent samples. The six unordered pairs of adjacent comparisons have the laws of the three pairs for the triangle, each twice, since each pair uses three consecutive independent samples. Thus
$$
 \mathbb E D=2\mathbb E T,\qquad \operatorname{Var}D=2\operatorname{Var}T.
$$
Since $T=\pm1$, we get $\mathbb E D^2=2+2(\mathbb E T)^2\ge2$.

For length four, take one independent uniform vertex from each class and choose one of the three unoriented four-cycles on this set uniformly. Exactly one follows the given circular order up to reversal and has $D^2=4$. The others have $D^2=0$.

## One sparse family for all orders

Use $M=\lceil N(\log N)^2\rceil$ independent blocks. There are at most $(4N)!$ orders. For each fixed $\epsilon>0$, [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830) for $0\le D^2\le\ell^2$ bounds the probability that some order has sample mean below $\mu-\epsilon$ by
$$
 (4N)!\exp(-2M\epsilon^2/\ell^4)=o(1).
$$

Delete all blocks with a repeated vertex. In the bipartite incidence graph between the original blocks and the vertices they contain, also delete every block on a simple cycle of length $2j$ for $2\le j\le\ell$. A block contains a prescribed pair of distinct vertices with probability at most $\ell^2/N^2$, by choosing their positions. Distinct blocks are independent. The expected number deleted is at most
$$
 3M/N+\sum_{j=2}^{\ell} j M^j(4N)^j(\ell^2/N^2)^j
 =O((\log N)^{2\ell})=o(\sqrt M).
$$
Indeed, for each incidence cycle the choices are an ordered list of distinct blocks and a list of distinct transition vertices. Each block must contain both prescribed transition vertices.

By Markov's inequality we may simultaneously achieve the order bound and at most $\sqrt M$ deletions. For $0<2\epsilon<\mu$ and sufficiently large $N$ the retained $h$ blocks therefore have
$$
 S:=\min_\prec\sum_{i=1}^h D_i(\prec)^2
 \ \ge\ (\mu-\epsilon)M-\ell^2\sqrt M\ \ge\ (\mu-2\epsilon)h.
$$

Use only the cyclic edges of the retained blocks to form the core graph. The class coloring is proper. Two blocks sharing two vertices would give an incidence four-cycle, so each edge belongs to a unique block. Every simple cycle of length at most $\ell$ is a retained block. Otherwise compress maximal cyclic runs of edges of the same block. The resulting block labels alternate with the transition vertices to form a closed trail of length at most $2\ell$ in the incidence graph. Its edges are distinct because the transition vertices are distinct and the two blocks at each transition differ. This gives a forbidden simple incidence cycle. Within one block only its entire cycle is possible.

Both $S$ and $h$ add over components, since separate orders can be concatenated. Choose a connected component $H$ with $h_0>0$ blocks and minimum squared sum $S_0$ satisfying $S_0/h_0\ge S/h$. In particular $H$ has girth $\ell$.

## From blocks to the required probability law

Fix this core $H$ of order $n_0$. To reach a target size $t\ge n_0$, write $t-n_0=rn_0+s$, $0\le s<n_0$. Attach $r+1$ private leaves at each of $s$ vertices and $r$ elsewhere. They preserve connectedness, girth and colorability.

Erase the leaves from a supported permutation, projecting each parent–leaf transposition to a fixed parent. A moved parent forces all its leaves fixed. At a fixed parent with $b$ leaves the possible extension weights sum to
$$
 (xy)^{b+1}+bx(xy)^{b-1}.
$$
Factoring out $(xy)^b$ per parent leaves a fixed weight $xy+b/y$, while nontrivial cycles of $H$ still receive $x$ per cycle. This projection preserves every cycle of length at least three, and every order on $H$ extends to the larger graph.

Set $F=xy+r/y$ and let $Z$ denote the sum of projected weights after factoring. A permutation moving $j$ core vertices has a fixed-vertex factor $F^{n_0-j}(1+O_{H,x,y}(1/r))$ uniformly over the remainder $s$. The first contributing terms to $B-9O$ and $q-O$ move exactly $\ell$ core vertices. These terms are one retained block in either direction and all remaining core vertices fixed. Every other contributing term loses at least one power of $F$. Uniformly over core orders before taking the minimum, this gives
$$
 \frac{Z(B-9O)}{2xF^{n_0-\ell}}=\ell^2 h_0+O_{H,x,y}(1/r),
 \qquad
 \frac{Z(q-O)}{2xF^{n_0-\ell}}=S_0+O_{H,x,y}(1/r).
$$
Here odd cycles, when present, have length greater than $\ell$. The denominator of $R$ is positive for large $r$. As $t$ tends to infinity the ratio tends to $\ell^2 h_0/S_0\le\ell^2/(\mu-2\epsilon)$. Letting $\epsilon$ decrease to zero proves both sharp coefficients. The first family eventually needs all three colors since $q>0$ precludes bipartiteness. For the four-cycle construction take $0<\epsilon<2/9$. Then $16/(4/3-2\epsilon)<18$, so sufficiently large graphs in the second family need all four colors by the three-color bound.
