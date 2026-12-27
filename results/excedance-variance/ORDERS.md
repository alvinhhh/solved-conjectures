# Edge moments and complete multipartite orders

Here we derive a coloring test from the edge moments in [Yaqubi and Mirzavaziri, Theorem 5.1](https://arxiv.org/pdf/2612.39302v1#page=6) and give direct order descriptions for several graph families. See the [general algorithm](ALGORITHM.md) for arbitrary graphs.

## Common setup

Let $G$ be a finite simple graph on $n\ge1$ vertices. Choose a permutation $\sigma$ taking each vertex to itself or a neighbor, with probability proportional to $x^{\#\mathrm{cycles}}y^{\#\mathrm{fixed}}$ for fixed $x,y>0$, including singletons in the cycle count. Write $F$ for the number of fixed points. For an order $<$, let $X_{<}$ count vertices $u$ with $u<\sigma(u)$. Write

$$
H_{uv}=\mathbf{1}_{\sigma(u)=v}-\mathbf{1}_{\sigma(v)=u},
\quad K_{uv,ab}=\mathbb E[H_{uv}H_{ab}],
\quad Q_{<} =\mathbb E\left(\sum_{u<v} H_{uv}\right)^2.
$$

We allow all ordered pairs, so reversing either edge negates $K$, and a missing edge gives zero. Each row sum of $H$ is zero. Inversion preserves the probability and $F$, and negates $H$. Since $2X_{<}=n-F+\sum_{u<v} H_{uv}$,

$$
q:=\min_{<} Q_{<} =4\min_{<}\operatorname{Var}X_{<}-\operatorname{Var}F.
$$

Let $L=\sum_{\{u,v\}}\mathbb E H_{uv}^2$, with each unordered pair counted once. This is the expected number of vertices on cycles of length at least three. These are the $K_G,q(G),\operatorname{tr}K_G$ of §5, written without fixing reference edge directions.

We will use one averaging fact. For any deterministic skew array $h$ with zero row sums and a uniformly random order of its indices,

$$
\mathbb E_{<}\left(\sum_{u<v} h_{uv}\right)^2
=\tfrac13\sum_{\{u,v\}} h_{uv}^2.
$$

Indeed, fix reference directions and represent the sum by signed entries. Signs on disjoint edges have zero correlation. For two edges directed out of the same vertex the correlation is $1/3$, since that vertex is middle in two of six orders. In the square, the cross contribution at $u$ is therefore $((\sum_v h_{uv})^2-\sum_v h_{uv}^2)/3$. Summing gives the assertion.

## A lower bound on the chromatic number

For each unordered nonedge $p=\{a,b\}$ define the following costs, using disjoint nonedges $r=\{c,d\}$ in the last two expressions.

$$
W_p=-\sum_v K_{av,bv},\qquad
J_{pr}=K_{ac,bd}+K_{ad,bc},\qquad
c_p=2W_p-\sum_{r:\,r\cap p=\varnothing}\max(0,J_{pr}).
$$

Here $J_{pr}=J_{rp}$ and neither endpoint ordering matters. Let $c_1\le\cdots\le c_m$ be all the costs in increasing order, including negative ones. Put

$$
D=L-3q,\qquad
M=\max\{j:0\le j\le m,\ \sum_{i=1}^j c_i\le D\}.
$$

The empty sum qualifies by the averaging fact applied to $H$. For $1\le k\le n$, put $n=ku+v$ with $0\le v<k$ and let $r_k=k\binom u2+vu$. Then

$$
\boxed{\displaystyle \chi(G)\ \ge\ \min\{1\le k\le n:r_k\le M\}.}
$$

**Proof.** In any proper coloring, order the color classes uniformly at random, with arbitrary internal orders. Aggregate $H$ to the skew array $h_{ij}=\sum_{a\in i,b\in j} H_{ab}$ on classes. It has zero row sums. The signed sum for the vertex order is the corresponding sum for $h$, since every class is independent. Denote by $P$ the set of unordered pairs of distinct vertices of the same color. Averaging and expanding gives

$$
3q\ \le\ \mathbb E\sum_{\{i,j\}}h_{ij}^2
= L-2\sum_{p\in P}W_p+
2\sum_{\substack{\{p,r\}\subseteq P\\p\cap r=\varnothing}}J_{pr}.
$$

Indeed, the diagonal terms give $L$. Two distinct edges between the same classes sharing one endpoint give the $W$ term. For four distinct endpoints, the two possible matchings across those classes give $J$. If all four vertices are in one class, both terms vanish. Replacing each $J$ by its positive part and allowing all nonedge partners of every $p\in P$ gives $\sum_{p\in P} c_p\le D$. Thus $|P|\le M$, even if some costs are negative. A $k$-coloring has at least $r_k$ monochromatic pairs, since moving a vertex from a class of size at least two more than another to the smaller size decreases the sum of the binomial coefficients. This numerical minimization need not preserve properness. The bound follows. $\square$

**Strict gain.** Theorem 5.2 gives $q\le(1-2/k)^2\,\mathbb E\sum_{|C|\ge3}|C|^2$ for chromatic number $k\ge2$, with $C$ a cycle of $\sigma$. But $q\le L/3\le\mathbb E\sum_{|C|\ge3}|C|^2/9$, so its displayed inequality can never rule out $k=3$. Take the larger of the two lower bounds to retain the previous guarantee.

For $G=K_n-E(C_5)$, delete the edges of a single five-cycle and take $x=y=1$. Rotation of that cycle gives the five nonedges a common cost $c$. The table uses **unnormalized** values, multiplying expectations and $q$ by the number $Z$ of allowed permutations. The [exact computations](verify.py) use the full signed edge second-moment matrix.

| $n$ | $Z$ | $ZL$ | $Zq$ | $Zc$ | $ZD$ | $M$ | New bound |
|---:|---:|---:|---:|---:|---:|---:|---:|
|6|108|290|74|24|68|2|4|
|7|986|4110|1090|312|840|2|5|
|8|9708|52608|14424|3264|9336|2|6|

An independent check for $n=6$, with the five deleted edges numbered $i,i+1$ modulo 5, gives $ZW_{\{0,1\}}=22$ and both disjoint partners have $ZJ=10$. Thus $Zc=44-20=24$. Putting the universal vertex first and counting the square of the ascent-minus-descent sum directly gives $ZQ_{<}=74,122,202$ on respectively $80,30,10$ orders.

Here $M=2$ and $r_{n-3}=3$, $r_{n-2}=2$. The five special vertices induce another five-cycle, which needs three colors by oddness and has clique number two. All other vertices are universal. Thus $\chi=n-2$, while the clique number is $n-3$. The mere number of nonedges permits $r_{n-3}\le5$. The bound uses the actual minimum and edge moments. It makes no assertion about the complexity of computing them.

## Minimum orders for every complete multipartite graph

Let the parts be indexed by $1,\ldots,k$. Read each order cyclically by joining its last vertex back to its first. Call a four-element set $S$ relevant if its part multiplicities are $2+2$ or $2+1+1$. For each such $S$ write $u,u'$ for the two vertices of one repeated part $A$, and $v,w$ for the others, from parts $B,C$ respectively. Here $A$ is distinct from both $B,C$, but $B=C$ is allowed. The set has a unique undirected four-cycle, traversed as $u,v,u',w,u$. Let $I_S$ indicate that $u,u'$ separate $v,w$ around the circular order, with one of $v,w$ strictly on each arc. For multiplicities $2+2$ the choice of repeated part makes no difference.

**Decomposition.** There is a constant $b_0$ independent of the order such that

$$
Q_{<}= b_0+4\sum_{S\ \mathrm{relevant}} b_S I_S,\qquad
b_S=K_{uv,u'w}>0.
$$

**Step 1. Disjoint edges.** Consider two ordered edges on four distinct vertices. If they lie in different permutation cycles, reversing the cycle of the first cancels the contribution to $K$. Transpositions contribute zero. When they lie in the same cycle, reversing it pairs the two simultaneous choices of direction. For $K_{uv,u'w}$ this leaves twice the difference of the weights of cycles containing $u\to v$ and, respectively, $u'\to w$ or $w\to u'$, with all remaining vertices permuted subject to the graph. The factor $x$ of the marked cycle and the normalizing denominator are common.

Use commuting variables $z_i$ for internal vertices of color $i$ on connecting paths. Write $R$ for the matrix whose off-diagonal entries are 1 and whose diagonal is zero, and $Z_0=\mathrm{diag}(z_i)$. The ordinary series for a path between specified endpoints of colors $i,j$ is

$$
T_{ij}=[(I-R Z_0)^{-1}R]_{ij}
=\frac{r_i r_j}{h}-\mathbf{1}_{i=j}r_i,\qquad
r_i=\frac1{1+z_i},\quad h=1-\sum_i z_i r_i.
$$

The geometric series counts successive internal colors, including the path with no internal vertex when the endpoints have different colors. The formula follows by multiplying by $I-RZ_0$. Colors may repeat but each position will receive a distinct actual vertex. If the four endpoint colors in the edge order are $A,B,D,C$, the two paths supply the signed series

$$
T_{BD}T_{CA}-T_{BC}T_{DA}.
$$

For example, the positive term joins $v$ to the tail of the second arc and its head to $u$. For the negative term the second arc is reversed. For each monomial $\prod_i z_i^{a_i}$, multiply its coefficient by $\prod_i (N_i)_{\underline{a_i}}$, where $N_i$ is the number of unmarked available vertices of color $i$ and the falling factorial counts injections into the ordered positions of both paths. Discard infeasible monomials. Multiply further by the total weight of permutations on the remaining vertex counts. This weight depends only on the counts, is common to both terms, and is positive by the identity permutation. Thus coefficientwise signs suffice. The distinguished first arc removes any cyclic rotation ambiguity.

For four distinct colors the difference vanishes. Otherwise orient and name the two edges so that $D=A$. Put

$$
\Delta=h\prod_i(1+z_i)=1-\sum_{J\subseteq[k],\,|J|\ge2}(|J|-1)\prod_{i\in J}z_i .
$$

Direct substitution gives

$$
T_{BA}T_{CA}-T_{BC}T_{AA}=
\begin{cases}
\displaystyle \frac{\prod_{i\notin\{A,B,C\}}(1+z_i)}{\Delta}, & B\ne C,\\[5pt]
\displaystyle \frac{\prod_{i\notin\{A,B\}}(1+z_i)
  \left(1+\sum_{j\notin\{A,B\}}\frac{z_j}{1+z_j}\right)}{\Delta}, & B=C.
\end{cases}
$$

The numerators are nonnegative polynomials after cancellation. The reciprocal of $\Delta$ has nonnegative coefficients by geometric expansion. Both constant terms are 1, so the strict positivity follows, including when only the marked four vertices are available. Interchanging $u,u'$ preserves the weights, so the two opposite-edge pairings of that four-cycle have the same covariance when both edges point out of $A$.

**Step 2. The residual matrix.** For an oriented cycle $C$ write $f_C$ for its signed edge array, with 1 along it, $-1$ backwards and zero elsewhere. Subtract $b_S f_C f_C^{\mathsf T}$ from $K$ for each relevant four-set and its cycle. The resulting symmetric array $B'$ vanishes on disjoint edges by Step 1. It retains skewness in each edge and the identities $\sum_z B'_{uv,wz}=0$. For distinct $u,v,w$ this gives $B'_{uv,wu}=B'_{uv,vw}$, since other terms vanish. Thus two incident edges can contribute only in a triangle. Around a consistently directed triangle all three off-diagonal entries are equal by symmetry and the same identity. Subtract that common entry times $f_C f_C^{\mathsf T}$ for each triangle. Only the diagonal in undirected edge coordinates remains, and it is zero by the row-sum identities. The triangle coefficients need no sign restriction.

In $Q_{<}$ an outer product $f_C f_C^{\mathsf T}$ contributes the square of the number of forward edges minus the number of backward edges. This is 1 for a triangle. It is 4 for a four-cycle exactly when the order restricted to its vertices follows the cycle up to cyclic rotation and reversal, and is 0 otherwise. This is exactly the indicator test $I_S$ above with multiplier 4. The decomposition follows.

**Minimum and all ties.** Grouping each part into one circular interval makes every $I_S$ zero. Conversely, if a part has at least two circular runs, choose $u,u'$ from separate runs and an outsider on each of the two arcs. Their four-set is relevant and has $I_S=1$. Strict positivity proves the characterization. It covers singleton parts and the edgeless one-part graph.

**An exact family for the chromatic inequality.** Color the vertices by their parts. All nonedges are monochromatic, and the color orders have the minimum score. For two disjoint nonedges in different parts, $J_{pr}$ is the sum of the two positive opposite-edge covariances just computed. For two in one part it is zero. Consequently the entire inequality chain is tight, $D=\sum_p c_p$ and $M=m$. For $k\ge2$ equal parts of size $s$ we have $m=k\binom{s}{2}=r_k<r_{k-1}$, so the new bound gives $k$ for arbitrarily large $k$. In this family the nonedge count alone already gives the same result. The five-cycle deletion examples demonstrate the extra information from the variance.

**Extension to blocks.** The same minimum characterization applies block by block whenever each block of $G$ is complete multipartite. Here a block is a maximal connected subgraph without a cut vertex, as in §3 of the paper. To see the required decomposition directly, split any connected graph at a cut vertex into the induced graphs on that vertex together with each component after its removal. Repeat until no cut vertex remains. Every edge and simple cycle lies in just one final piece. Each connected subgraph without a cut vertex must at each split be confined to one piece, so the final pieces are precisely the blocks. Isolated vertices cause no constraint.

Write the signed sum for $H$ as the sum of the contributions from the blocks. Products from distinct blocks have expectation zero, by reversing all nontrivial permutation cycles in the first block. To compute the expected square for one block, condition on the exact list of permutation cycles of length at least two lying outside it, meaning those using edges of other blocks. Delete from the block any vertices used by this list. The conditional permutation on the remaining vertices in the block follows the same weighted law on its induced graph, since every other unused vertex is forced to be fixed. The induced graph is still complete multipartite. A grouped circular order remains grouped after restriction, so it achieves every conditional minimum. If the order on a block fails the grouping condition, it is strictly suboptimal already for the positive-probability empty list outside that block. Finally, prescribed linear orders on the blocks can be realized together. Reverse each cut-vertex split by concatenating the lists before the shared vertex, then that vertex once, then the lists after it. Components may be concatenated freely. This proves necessity and sufficiency for every tie.

## Maximum orders for balanced complete multipartite graphs

Assume there are $s\ge1$ vertices in each part. In the decomposition, symmetry under permutations of parts and of their members makes $b_S$ constant within each multiplicity type. We prove that the periodic order, repeating a permutation of the parts $s$ times, simultaneously maximizes the two counts of separating four-sets. The two-part count alone forces periodicity whenever $s,k\ge2$.

**Two parts.** More generally take the two-letter restriction to $r$ copies of $A$ and $s$ copies of $B$. Write $x_{i,d}$ for the number of $B$'s strictly between $A_i$ and $A_{i+d}$ in forward circular order, indexing $A$'s cyclically, $1\le d<r$. For fixed $d$, $\sum_i x_{i,d}=ds$, since each gap is used $d$ times. The separating count for $AABB$ is

$$
\tfrac12\sum_{d=1}^{r-1}\sum_i x_{i,d}(s-x_{i,d}).
$$

For every $d$ its inner sum is maximized precisely by values differing by at most 1, by strict concavity on integers. These requirements are simultaneous, since one can put $\lfloor(i+1)s/r\rfloor-\lfloor is/r\rfloor$ copies of $B$ in gap $i$, $0\le i<r$. This also characterizes all maximum orders for any complete bipartite graph, by the decomposition. The same criterion works for a complete split graph consisting of an independent set of size $r$ joined to a clique of size $s$. In this case use $A$ for the independent set and $B$ for the clique. Only a repeated pair from the independent set and two clique vertices give relevant four-sets, and they all have equal weights by symmetry. Returning to equal-sized parts, the two letters must alternate, using $d=1$ when $r>1$. If every pair of equal-sized parts alternates, each gap between successive copies of any given part contains exactly one of every other part. Successive occurrences of the same part are then exactly $k$ positions apart, forcing periodicity.

**Three parts.** Restrict now to any three distinct letters $A,B,C$, each repeated $s$ times. Count the separating four-sets with multiplicities $2+1+1$ on this alphabet, summing over which letter is repeated. We show that the periodic word maximizes their total.

Start the linear reading anywhere. Number occurrences of each letter from $0$ to $s-1$. For distinct $a,b$ put

$$
z_{ab}(i)=\#\{b\text{ before }a_i\}-i,\qquad
m_{ab}=\frac1s\sum_i z_{ab}(i).
$$

Here $m_{ab}+m_{ba}=1$, by counting all $s^2$ pairs. Let $b,c$ stand for the other two letters when $a$ is specified. For $i<j$, put $d=j-i$, $u=z_{ab}(j)-z_{ab}(i)$ and $v=z_{ac}(j)-z_{ac}(i)$. The number of choices of one $b$ and one $c$ separated by $a_i,a_j$ is

$$
(d+u)(s-d-v)+(d+v)(s-d-u)
=2d(s-d)+(s-2d)(u+v)-2uv.
$$

The linear terms total zero for each fixed $a$. Indeed, for an arbitrary sequence $t_i$, the coefficient of $t_j$ in $\sum_{i<j}(s-2(j-i))(t_j-t_i)$, with the sum over all ordered indices $i<j$, is $j(s-j-1)-(s-j-1)j=0$. Also $\sum_{i<j}(t_j-t_i)(r_j-r_i)=s\sum_i(t_i-\bar t)(r_i-\bar r)$ by expansion. Thus the periodic count minus the actual count is $2sU$, where

$$
U=\sum_a\sum_i(z_{ab}(i)-m_{ab})(z_{ac}(i)-m_{ac}).
$$

In a periodic word the $z_{ab}$ are constant, so the stated comparison uses the right baseline.

To prove $U\ge0$, first observe

$$
4\sum_{a,i}z_{ab}(i)z_{ac}(i)-\sum_{a\ne b,i}z_{ab}(i)^2=s.
$$

For an adjacent interchange $a_i b_j\mapsto b_j a_i$, the only changes are $z_{ab}(i):j-i\mapsto j-i+1$ and $z_{ba}(j):i+1-j\mapsto i-j$. The sum of products changes by $z_{ac}(i)-z_{bc}(j)=j-i$ and the sum of squares by $4(j-i)$. Adjacent interchanges connect all words of the given content. On $A^sB^sC^s$ the expression is $\sum_{i=0}^{s-1}(6i^2-6si+s^2)=s$.

Write $S=m_{AB}+m_{BC}+m_{CA}$ and $V=\sum_{a\ne b,i}(z_{ab}(i)-m_{ab})^2$. Centering the identity and using $m_{ab}+m_{ba}=1$ gives

$$
4U=V+s\left(1+\sum_{a\ne b}m_{ab}^2-4\sum_a m_{ab}m_{ac}\right)
=V+2s(S-1)(S-2).
$$

Set $g(t)=\{t\}(1-\{t\})$ with $\{t\}$ the fractional part. For integers of mean $t$ the average squared deviation is at least $g(t)$, by averaging $(z-\lfloor t\rfloor)(z-\lfloor t\rfloor-1)\ge0$. Also $g(x)+g(y)\ge g(x+y)$, since the difference is twice the product of the two fractional parts when their sum is at most 1, or twice the product of their complements otherwise. Hence

$$
V\ge 2s\big(g(m_{AB})+g(m_{BC})+g(m_{CA})\big)\ge 2s g(S).
$$

For $1\le S\le2$ this cancels the negative term in $4U$. Otherwise $4U\ge0$ immediately. This proves the three-letter claim. Summing over pairs and triples of parts proves the maximum theorem, including necessity from the positive two-part weight. When $k=1$ or $s=1$ all orders satisfy the stated condition.
