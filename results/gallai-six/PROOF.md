# The weakened Gallai–Ramsey number of a six-clique

## Statement

A Gallai colouring of a complete graph has no rainbow triangle. Call it admissible if every six vertices span at least three colours. The palette may contain unused colours. Write
$$
 B(2a)=5^a,\qquad B(2a+1)=2\cdot5^a\quad(a\ge0).
$$
For a colouring $G$, let $D(G)$ denote the set of colours of its monochromatic triangles.

**Theorem.** Fix a palette of $t\ge2$ colours and a subset $S$ of that palette. The maximum order of an admissible Gallai colouring with $D(G)\subseteq S$ is
$$
 \begin{cases}
 B(t),&t\text{ even},\\
 B(t)+\min\{|S|,t-2\},&t\text{ odd}.
 \end{cases}                                                     \tag{1}
$$
In particular, taking $S$ to be the entire palette and adding one gives Wang and Zhang's Conjecture 1.5 as reported by [Aggarwal et al.](https://arxiv.org/pdf/2611.40188v1#page=2),
$$
 \operatorname{gr}^{2}_{t}(K_6)=
 \begin{cases}
  5^{t/2}+1,&t\text{ even},\\
  2\cdot5^{(t-1)/2}+t-1,&t\text{ odd}.
 \end{cases}
$$
The attribution and prior results are recorded in [the source notes](README.md). The proof below uses only the Gallai partition theorem as an external structural result.

The main issue in the induction is a colour that occurs both between and within blocks. We control its vertex cover by summing over its connected components. When all the other colours occur within the opposite block, a replacement argument gives a loss of at most one vertex. The set $D(G)$ then controls the total excess in five-block partitions.

## 1. Preliminaries

Write $w_L(X)$ for the maximum order of a clique in a nonempty vertex set $X$ using only colours of $L$. Write $w_{rc}$ for $L=\{r,c\}$ and $w_c$ for $L=\{c\}$. A singleton counts as one. If $X,Y$ are disjoint and every edge from $X$ to $Y$ has colour $r$, then
$$
 w_{rc}(X)+w_{rc}(Y)=w_{rc}(X\cup Y).
$$
In particular the sum is at most five in an admissible colouring.

The [Gallai partition theorem](https://arxiv.org/pdf/2011.01592#page=5) gives, for every Gallai colouring on at least two vertices, a partition into at least two nonempty blocks with each pair of blocks joined monochromatically and at most two colours used between blocks. Choose such a partition with the fewest blocks. For more than two blocks there is no monochromatic cut in the reduced graph, since the two sides would give a smaller partition. If one base colour were disconnected, the cut separating one of its components would be monochromatic in the other colour. Thus both colour graphs are connected and every block sees both colours. Three blocks are impossible, since each of the two connected graphs would need at least two edges. On four blocks both colours form spanning paths, since both are connected with three edges and neither can be a star. In an admissible graph at most five blocks are possible, by taking one vertex from each. If the two base colours are $r,s$, then
$$
 \sum_i w_{rs}(X_i)\le5.                                          \tag{2}
$$

**Lemma 1 (local colour counts).** If a Gallai colouring $H$ on at most $n$ colours has no monochromatic triangle and $d(v)$ counts the different colours incident to $v$, then
$$
 \sum_{v\in H} B(n-d(v))\le B(n).                               \tag{3}
$$
Consequently $|H|\le B(n)$, with every vertex seeing every colour if equality holds.

*Proof.* The singleton case is immediate. In a minimum partition each vertex sees all $q$ base colours outside its block, where $q=1$ for two blocks and $q=2$ otherwise. None occurs inside that block, since an internal edge would complete a monochromatic triangle. Apply induction in the blocks with $n-q$ available colours. The sum is at most $2B(n-1)\le B(n)$ or $5B(n-2)=B(n)$. There are at most five blocks here as well, since a two-colouring of six vertices has a monochromatic triangle by considering three equal-coloured edges from one vertex. Every summand in (3) is at least one, with equality only if $d(v)=n$. $\square$

For later use there are admissible Gallai colourings with no monochromatic triangle on $B(n)$ vertices for every $n\ge0$. Start with a singleton or one edge for $n=0,1$. Substitute five copies of the preceding construction on $n-2$ colours into a two-coloured $K_5$ whose two colour classes are complementary five-cycles, using two fresh base colours. A clique using only base colours takes at most one vertex per block. A clique that meets multiple blocks and uses just one base colour together with an internal colour meets at most two blocks and takes at most two vertices in each. A triangle meeting more than one block cannot be rainbow, and no monochromatic triangle is created.

Define $Q(0)=1,\ Q(1)=2$, and for $m\ge2$ let $Q(m)$ be the right hand side of (1) with the entire palette allowed. Set $P(m)=Q(m)$ except $P(1)=3$. The values at one colour are auxiliary bounds only. A monochromatic graph under the sole admissibility condition could have order five.

We record the numerical estimates used below. Both sequences are increasing, and
$$
 B(m)\le Q(m)\le \tfrac{11}{10}B(m),\qquad
 2Q(m-1)\le B(m)\quad(m\ge1).                                  \tag{4}
$$
Indeed $m-2\le B(m)/10$ for odd $m\ge3$ by induction in steps of two. For odd $m$ the second estimate is equality, and for even $m$ use $B(m-1)=2B(m)/5$. Thus, for $x+y\le m$,
$$
 Q(x)+Q(y)\le Q(m)+1,
$$
since two positive indices are both at most $m-1$. Also $P(k-1)\le B(k)$ for $k\ge1$, and for $k\ge4$
$$
 P(k-1)+P(k-2)\le\tfrac34B(k).                                \tag{5}
$$
For (5) use (4) and $B(k-2)=B(k)/5$. If $k$ is odd the first term is $B(k)/2$ and the second at most $11B(k)/50$. For even $k$ they are at most $11B(k)/25$ and $B(k)/5$.

## 2. A colour with all pair bounds at most three

For a colour $r$, an $r$-component is a connected component of the graph of its edges. A vertex outside such a component sees the whole component in one colour other than $r$, by following an $r$-path and excluding a rainbow triangle at each step. In particular two distinct components are joined monochromatically. Let $\tau_r(A)$ be the least number of vertices one must delete in $A$ to remove all $r$-edges.

**Lemma 2.** Let $A$ be a Gallai colouring with an $r$-edge and $n\ge1$ other colours available, with $w_{rc}(A)\le3$ for every $c\ne r$. There is a unique nontrivial $r$-component $C$. Either $A=C$ is a monochromatic $r$-triangle or $C$ has an $r$-cut $X,Y$ with neither side containing $r$. In the latter case the sides have disjoint colour sets of sizes $p,q$, respectively, and contain no monochromatic triangle. No colour used inside the sides joins $C$ to the rest of $A$. In particular
$$
 |X|\le B(p),\quad |Y|\le B(q),\quad
 \tau_r(A)\le B(\lfloor(p+q)/2\rfloor).                         \tag{6}
$$

*Proof.* Two nontrivial components would give a four-clique from two $r$-edges and their joining colour. In a minimum Gallai partition of $C$, the colour $r$ must occur between blocks by connectedness. Four or more blocks would give a forbidden two-colour four-clique involving $r$. Thus there is an $r$-cut. If a side contains an $r$-edge, the other side has $w_{rc}\le1$ for every $c\ne r$ and is a singleton. The first side has $w_{rc}\le2$ for every such $c$, so it consists of the two endpoints of the edge. Indeed any third vertex with the edge forms a triangle in $r$ and at most one further colour. The resulting $r$-triangle allows no outside vertex in $A$.

Otherwise the sum of the two $c$-clique numbers is at most three for every $c$. This proves disjointness of the palettes and excludes monochromatic triangles within either side. Each colour $c$ used on a side gives $w_{rc}(C)\ge3$, so no edge joining $C$ to the outside can have that colour. Lemma 1 and deletion of the smaller side yield (6). $\square$

**Replacement consequence.** Suppose $A$ is an admissible Gallai colouring on the palette consisting of $r$ and $n\ge2$ other colours, and that the unrestricted upper bound $Q(n)$ for $n$ colours is known. If $w_{rc}(A)\le3$ for every $c\ne r$, then
$$
 |A|\le Q(n)+1.                                                 \tag{7}
$$
Equality requires an $r$-edge, and all $r$-edges can then be removed by deleting a single vertex.

Indeed if $r$ is absent or $A$ is the exceptional triangle there is strict inequality. Otherwise replace $C$ by the construction of order $B(p+q)$ in Section 1, on precisely the union of the two side palettes. Retain its uniform adjacencies to the rest of $A$. This is Gallai. In any two-coloured clique meeting both the replacement and the outside, at least one allowed colour is external to the replacement palette. At most two replacement vertices can occur, and if two occur their edge colour already occurred in $C$. Replacing them by an old edge of that colour, or a single vertex by any old vertex, preserves the clique. Thus the new graph is admissible and uses no $r$. Since $B(p)+B(q)\le B(p+q)+1$, with the stronger bound $B(p+q)$ if both $p,q$ are positive, (7) follows. Equality forces one side to be a singleton, which meets every $r$-edge.

## 3. A bound for one side of a monochromatic cut

**Lemma 3.** Assume the unrestricted admissible upper bounds $Q(i)$ for $2\le i\le n$, where $n\ge2$. Consider disjoint nonempty sets $A,Z$ in an admissible Gallai colouring with palette $r$ and $n$ other colours. All edges between the sets are $r$, and $Z$ has no $r$-edge. Let $J$ be the set of colours used in $Z$, and $b=|J|$. Then
$$
 \begin{aligned}
 b<n&\implies \tau_r(A)+|Z|\le Q(n)+1,\\
 b=n&\implies \tau_r(A)+|Z|\le Q(n)+B(\lfloor n/2\rfloor)
              \quad\text{and}\quad |A|\le Q(n)+1.
 \end{aligned}                                                  \tag{8}
$$

*Proof.* For $r$ absent in $A$, the claims follow at once from the assumed bounds. Otherwise every monochromatic clique in $Z$ has order at most three, by adjoining a fixed $r$-edge in $A$. Thus $|Z|\le P(b)$. We have
$$
 w_{rc}(A)\le4\quad(c\ne r),\qquad w_{rj}(A)\le3\quad(j\in J).   \tag{9}
$$
For $b=n$ apply Lemma 2 and (7), noting that the exceptional triangle has vertex cover two, at most $B(\lfloor n/2\rfloor)$.

We prove the following estimates for the remaining cases.
$$
 \begin{array}{c|c}
 b & \text{upper bound for }\tau_r(A)\\ \hline
 0 & B(n)\\
 1\le b\le n-2 & 3B(n)/4\\
 n-1 & Q(n-1)+1
 \end{array}                                                     \tag{10}
$$
These suffice. In the first row $|Z|=1$. In the middle row $P(n-2)\le B(n)/4+1$, directly for $n=3$ and by (4) for $n\ge4$. In the last row use $2Q(n-1)\le B(n)$ for $n\ge3$, and $P(1)+Q(1)+1=6$ for $n=2$.

**The components.** Form a reduced graph $H$ on just the nontrivial $r$-components in $A$ with their uniform joining colours. It is Gallai, as seen by selecting a representative from each component. Isolated vertices in the graph of $r$-edges need no cover and are omitted from $H$. Every joining colour lies outside $J$, since two $r$-edges joined in $j\in J$ violate (9). There is no monochromatic triangle in $H$, since three such components would supply six vertices in two colours. If $c$ joins $C$ to another nontrivial component, then $w_{rc}(C)\le2$ by (9) and an $r$-edge in the other component. In particular $c$ is absent from $C$. Indeed any $c$-edge there has an endpoint incident with an $r$-edge, giving an $r,c$-triangle by the Gallai condition. For each $C$ put $k_C=n-d_H(C)$ where $d_H(C)$ counts incident colours in $H$. There are $k_C$ available non-$r$ colours inside $C$, including all of $J$. By Lemma 1,
$$
 \sum_C B(k_C)\le B(n),\qquad \tau_r(A)=\sum_C\tau_r(C).         \tag{11}
$$

In a minimum partition of $C$, connectedness forces $r$ to be a base colour. By (9) there are only two possibilities, an $r$-cut or four blocks with base paths in $r,s$. In the four-block case every block omits $r,s$ by $w_{rs}(C)\le4$, and $s\notin J$.

**Components containing an $r$-triangle.** Such a component is the only vertex of $H$, since a joining colour would force $w_{rc}(C)\le2$. The four-block case cannot give this triangle. Thus $C$ has an $r$-cut $U,V$ with an $r$-edge in $U$. If both sides have $r$-edges, each has $w_{rc}\le2$ for every other colour $c$, hence both are single edges. This gives an all-$r$ four-clique, possible only for $b=0$, with cover size three. The same conclusion holds if $U$ itself is an all-$r$ triangle, since then $V$ must be a singleton.

Otherwise $V$ has no $r$-edge. The edge in $U$ implies that $V$ has no monochromatic triangle and omits $J$. If $V$ uses all $n$ colours, then every $w_{rc}(U)\le2$ and it suffices to remove the two vertices of $U$. In all other cases $V$ uses at most $\min(n-b,n-1)$ colours. Apply Lemma 2 to $U$, where every $w_{rc}(U)\le3$. For $j\in J$ we even have $w_{rj}(U)\le2$. Thus $j$ is absent from its nontrivial $r$-component by the incident-edge argument above. Delete $V$ and cover the $r$-edges of $U$ using (6). The cost is at most
$$
 B(\min(n-b,n-1))+B(\lfloor(n-b)/2\rfloor).
$$
For $b=n-1$ this is three. For $n\ge3$ it is at most $B(n-1)+B(n-2)\le7B(n)/10$, and for $n=2,\ b=0$ it is four. This proves (10) in this case.

**Components without an $r$-triangle.** Put $k=k_C$ and call colour $r$ red. In an $r$-cut $U,V$ both sides omit $r$. In the four-block case the two classes of the bipartition of the $r$-path, expanded to whole blocks, also have no internal $r$. Deleting the smaller class costs at most half the order of the component. In particular if the sum of the orders of the endpoint blocks on every red path edge is at most $L$, the cover costs at most $L$, by the two disjoint end edges of the path. Across every red edge of blocks $U,V$ we have
$$
 w_c(U)+w_c(V)\le4\quad(c\ne r),\qquad
 w_j(U)+w_j(V)\le3\quad(j\in J).                                \tag{12}
$$
In particular the blocks each have monochromatic cliques of order at most three. A block with at most $a$ available colours therefore has order at most $P(a)$.

*First row, $b=0$.* For a two-block cut, if both sides use all $k$ available colours, (12) excludes monochromatic triangles on both sides, so either has size at most $B(k)$. Otherwise one side has size at most $P(k-1)\le B(k)$. This includes the possibility $k=0$ in the first case. For a four-block path $k\ge1$. If $k=1$ all four blocks are singletons. If $k=2$ the sum on each red edge is at most four by (12), since there is just one available internal colour. For $k\ge3$ each block has order at most $Q(k-1)$, and (4) bounds the cost by $B(k)$. Summing by (11) proves the first row.

*Middle row, $1\le b\le n-2$.* Fix $j\in J$. On each red edge at least one of its blocks omits $j$, by (12). For a cut this bounds the cost by $P(k-1)\le3B(k)/4$, using (4) for $k\ge3$ and the values $1,3$ for $k=1,2$. On a four-block path the two blocks of a red edge have at most $k-1,k-2$ internal colours in some order. For $k\ge4$, (5) suffices. The case $k=1$ cannot occur because $j\ne s$. For $k=2$ only $j$ is available internally, so the sum on a red edge is at most three. For $k=3$ the two available colours are $j,h$. The block omitting $j$ has order at most three. If it has order three it is all $h$, and the opposite block omits $h$ by (12) and has order at most two. Otherwise the sum is at most $2+5=7$. In either case it is at most $3B(3)/4$. Use (11) to sum the bounds.

*Last row, $b=n-1$.* Only one colour outside $J$ can join nontrivial components. Hence $H$ has at most two vertices. If it has two, each component has only $J$ available besides $r$, so it must be an $r$-cut. Its two sides have disjoint palettes by (12), and each is free of monochromatic triangles. Thus the total cover cost is at most $2B(\lfloor(n-1)/2\rfloor)\le B(n-1)$, using $2B(m-1)\le B(m)$ for $m=n-1\ge1$.

If $H$ has one vertex, a two-block cut has one side missing a fixed $j\in J$, costing at most $P(n-1)\le Q(n-1)+1$. On a four-block path $s$ is the unique colour outside $J$ other than $r$. On each red edge the two blocks use disjoint subsets of $J$ and have no monochromatic triangle. Their orders sum to at most $B(n-1)+1$ because two positive palette sizes summing to at most $n-1$ are each at most $n-2$, and an empty palette permits only a singleton. This proves the last row, completing the proof of (8). $\square$

## 4. Upper bound

We prove (1) by strong induction, in the equivalent upper-bound form with $S=D(G)$. For two colours the bound of five is immediate. Suppose $t\ge3$. If $D(G)=\varnothing$, Lemma 1 applies. Thus in the odd case we may assume at least one triangle colour. Consider a minimum Gallai partition of the nontrivial graph $G$.

### Two blocks

Write $n=t-1$, and let $r$ join the blocks. If one block $Z$ has no $r$-edge, write $A$ for the other. When $b<n$ in Lemma 3, the graph left in $A$ after deleting an $r$-cover has order at most $Q(n)$, so (8) gives $|G|\le2Q(n)+1$. For $b=n$ use $|A|\le Q(n)+1,\ |Z|\le Q(n)$ to obtain the same bound.

If both blocks have an $r$-edge, then every $w_{rc}$ on either block is at most three. Apply (7) twice to obtain $|G|\le2Q(n)+2$. For even $t\ge4$ this is strictly below $B(t)$, since $B(n)=2B(t)/5$, $Q(n)\le11B(n)/10$ and $B(t)\ge25$.

For odd $t$, $2Q(n)=B(t)$, so we need only address equality at $B(t)+2$ with both blocks using $r$. If $t\ge5$ and $|D(G)|\ge2$ the inequality already suffices. If $|D(G)|=1$, that colour must be $r$, since an internal $r$-edge extends across the cut. Equality in (7) on each side gives a vertex meeting all $r$-edges there. Deleting it leaves a monochromatic-triangle-free graph of order $B(n)$, so by Lemma 1 each remaining vertex sees all $n$ other colours. In particular a retained endpoint of an old $r$-edge sees each colour $c$. The incident $r$-edge and $c$-edge give an $r,c$-triangle by the Gallai property. This gives $w_{rc}\ge3$ on both sides, contrary to their sum being at most five.

For $t=3$, even allowing several triangle colours, equality at twelve would require two blocks of order six with internal $r$-edges. For one of the two other colours $c$, some block must have $w_{rc}\le2$. Fix an $r$-edge there. Neither endpoint can see $c$, by the Gallai property. Write $h$ for the third colour. Since $w_{rh}\le3$ in that block, every pair among the other four vertices must be $c$, or it makes an $r,h$ four-clique with the fixed edge. This contradicts $w_{rc}\le2$.

### Four blocks

Let $r,s$ be the base colours, and put $n=t-2$. By (2) we can designate one block $E$ with $w_{rs}(E)\le2$ so that all three other blocks omit $r,s$. The vertices in $E$ incident with internal $r$-edges and those incident with internal $s$-edges form disjoint sets $A_r,A_s$. Indeed touching edges in those two colours would give an $r,s$-triangle. In particular $A_r$ uses no $s$, and $A_s$ uses no $r$.

For $n\ge2$, choose distinct blocks $Z_r,Z_s$ joined to $E$ in $r,s$, respectively, possible because $E$ sees both colours. Apply Lemma 3 to $A_r,Z_r$ on the palette omitting $s$, and likewise to $A_s,Z_s$ omitting $r$. If $A_i$ is empty use zero cost and $|Z_i|\le Q(n)$. In either case
$$
 |Z_i|+\tau_i(A_i)\le Q(n)+B(\lfloor n/2\rfloor)\quad(i=r,s).
$$
After the two covers are removed, the remainder of $E$ and the one unused ordinary block each have order at most $Q(n)$. Hence
$$
 |G|\le 4Q(n)+2B(\lfloor n/2\rfloor)<5B(n)=B(t).
$$
For $n=2,3$ the left bound is $24,48$, respectively. For $n\ge4$, (4) and $\lfloor n/2\rfloor\le n-2$ bound the left side by $(4.4+0.4)B(n)$.

If $t=3$, the ordinary blocks are monochromatic in the third colour $h$, with any two orders summing to at most five, hence total order at most seven. If $E$ omits a base colour it has order at most four, by using a neighbour in the other base colour. Otherwise $w_{rh}(E),w_{sh}(E)$ are each at least three, by taking an edge of one base colour and an endpoint of the other. Thus every ordinary block has order at most two. Also both those clique numbers are at most four, by the two types of neighbours of $E$. Write $a=|A_r|,\ b=|A_s|$, and $z=|E|-a-b$. All edges between these sets, or touching the remaining $z$ vertices, are $h$. Consequently $a+z+1\le4$ and $b+z+1\le4$. If $|E|\ge6$ then $a=b=3,\ z=0$. The three vertices of $A_s$ cannot form an $s$-triangle by $w_{rs}(E)\le2$, so an $h$-edge there together with $A_r$ contradicts $w_{rh}(E)\le4$. This gives $|G|\le5+3\cdot2=11$.

### Five blocks

By (2) all five blocks omit both base colours. For $t=3$ their orders are monochromatic clique sizes in the last colour. Any two sum to at most five. If the largest has size at most two the total is at most ten, and otherwise the total is at most $a+4(5-a)\le11$ where $a\ge3$ is the largest size.

For $t\ge4$ use induction with $n=t-2$. For even $t$ this gives $5B(n)=B(t)$. For odd $t$ the sets $D(X_i)$ are pairwise disjoint. Two triangles in the same colour in different blocks would unite to a two-coloured six-clique. These sets all lie in the $n$ remaining colours and in $D(G)$. Therefore
$$
 |G|\le\sum_{i=1}^{5}(B(n)+|D(X_i)|)
       \le B(t)+\min\{t-2,|D(G)|\}.
$$
This closes the induction.

## 5. Matching colourings

For even $t$ use the construction after Lemma 1. For odd $t\ge3$, let $T$ be any specified subset of at most $t-2$ colours. We construct an admissible colouring on $B(t)+|T|$ vertices with precisely $T$ as its triangle colours, each having monochromatic clique number three, and all other colours having monochromatic clique number at most two.

For $t=3$ and $T=\varnothing$ use Lemma 1's construction. For $T=\{r\}$ join two complementary-cycle colourings of $K_5$ on the other two colours and one singleton by colour $r$ on all interblock edges. A clique using $r$ and one further colour takes at most $2+2+1=5$ vertices. A clique using only the two cycle colours stays in one block. The monochromatic claims follow directly.

For odd $t\ge5$, choose two base colours outside $T$. Split $T$ into five disjoint, possibly empty groups of size at most $t-4$, possible since $5(t-4)\ge t-2$. In the five blocks of the complementary-cycle construction use the inductive colourings on the $t-2$ remaining colours, specifying those five groups. Consider a clique meeting several blocks and using at most two colours in total. If both base colours occur, the clique uses at most one vertex per block because neither base colour occurs within a block. Thus it has at most five vertices. Otherwise only one base colour occurs between the blocks it meets, so those blocks form a monochromatic clique in the base colouring and there are at most two of them. With no further colour the clique has order at most two. If one further colour occurs, each block contributes at most three vertices, and at most one block contributes three since the specified triangle-colour sets are disjoint. Its order is at most $3+2=5$. The substitution preserves the Gallai property and introduces no monochromatic triangle in a base colour. The order is $5B(t-2)+|T|$, as required. Taking $T\subseteq S$ of size $\min\{|S|,t-2\}$ proves (1). $\square$

## 6. Structure at the unrestricted maximum

The strict inequalities also determine the possible top partitions. The following characterization concerns the unrestricted maximum $Q(t)$.

**Corollary.** For every $t\ge4$, every minimum Gallai partition of an admissible colouring of order $Q(t)$ has five blocks, with complementary five-cycles as its base. Write $n=t-2$. All blocks omit the base colours and use all $n$ remaining colours. Each block is admissible, has no monochromatic four-clique, and its triangle colours are disjoint from those of every other block. In addition,

- for even $t$, each block has order $B(n)$,
- for odd $t$, each block $X_i$ has order $B(n)+|D(X_i)|$, and the five sets $D(X_i)$ partition the remaining $n$ colours.

Conversely, every substitution of Gallai-coloured blocks satisfying these conditions into the indicated base is admissible and extremal.

*Proof.* For even $t$ the two- and four-block bounds in Section 4 are strictly less than $B(t)$. For odd $t\ge5$ they are at most $B(t)+2<Q(t)$. Hence there are five blocks, and equality in the five-block estimates gives the order and disjointness assertions. In the odd case equality forces the union of the triangle-colour sets to have size $n$.

Each block has order at least $B(n)$. For $n\ge3$ a missing colour would give order at most $Q(n-1)<B(n)$. For $n=2$ a monochromatic block of order five would extend with any outside vertex to a forbidden six-clique. Thus all blocks use the full remaining palette. A monochromatic triangle of blocks would now allow one edge of a common internal colour in each block, giving a forbidden six-clique. In a two-colouring of $K_5$ with no monochromatic triangle, no vertex has three neighbours in a single colour, since the three would form a triangle in the other colour. Both colours are therefore 2-regular and form complementary five-cycles. A monochromatic four-clique inside any block could be joined to an edge of the same colour in another block, so none is possible. Conversely, the clique check of Section 5 works verbatim under these conditions, and summing the orders gives $Q(t)$. $\square$

Consequently the possible triangle-colour sets in an unrestricted extremal colouring are exactly the sets of size $t-2$ for odd $t\ge5$, and exactly the sets of size at most $t-2$ for even $t\ge4$. Necessity follows from the corollary, since no base colour gives a monochromatic triangle. Section 5 gives sufficiency for odd $t$. For $t=4$ choose the two base colours outside the desired set. In separate blocks realize each desired colour by colouring a disjoint $K_3$ and $K_2$ in that colour and all edges between them in the other internal colour. This creates triangles only in the desired colour and no monochromatic four-clique. Use complementary cycles for the other blocks. For even $t\ge6$ distribute the desired set among five blocks as in Section 5 and use induction on the even palette size. These substitutions satisfy the converse above.
