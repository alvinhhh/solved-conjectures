# When do stable groups lose welfare?

[Question and sources](README.md) · [Lean arithmetic](../../lean/HedonicTypes.lean) · [Exact examples](verify.py)

## 1. The game

Let $G$ be a finite simple undirected graph on $n$ vertices with at least one edge. Each vertex is a player and an edge denotes mutual friendship. A coalition structure is a partition. In a coalition $U$, player $i$ gets $|N(i)\cap U|/|U|$. Its members together get $2e(U)/|U|$, where $e(U)$ counts induced edges. Welfare is the sum over all coalitions.

A partition is Nash stable if no one gains **strictly** by moving to another group or forming a singleton. Such moves require no consent. Write $\mathrm{OPT}$ for the maximum welfare, $\mathrm{NS}$ for the maximum among stable partitions and $\mathrm{PoS}=\mathrm{OPT}/\mathrm{NS}$. The grand coalition is stable, with welfare $g=2|E|/n>0$.

We use two elementary properties from [Hanaka, Ikeyama and Ono, Observation 2.5 and Lemma 2.6](https://arxiv.org/pdf/2612.33066v2). Every nonisolated player gets positive utility in a stable partition, since otherwise they can join a friend. **True twins** (vertices with equal closed neighborhoods) stay together. Indeed, if they are apart and one gets $p/u$ in a group of size $u$, the other can join it for $(p+1)/(u+1)>p/u$. Applying this both ways contradicts stability.

One may work componentwise for upper bounds. Splitting a coalition among its connected components never reduces welfare. Stable partitions of the components combine to a stable partition, since moving between components gives zero.

## 2. Three neighborhood types suffice for a factor of two

Neighborhood diversity is the minimum number of types in a partition of the vertices where each type is a clique or an independent set, and two types are completely joined or anticomplete. A singleton can be treated either way.

**Theorem 1.** With at most three types, $\mathrm{PoS}\le2$.

Consider a connected graph. If all types are pairwise joined, the grand coalition is optimal. In a group of size $u$, let $l$ count members of clique types and $t_i$ the occupancies of the independent types. Its size minus its welfare is

$$
(l+\sum_i t_i^2)/u .
$$

Summing over groups, use $u\le n$ for the first term and Cauchy–Schwarz for each other term. The loss is at least the grand coalition's loss.

The only other connected quotient is a path $A$–$B$–$C$. Let the sizes be $a,b,c$, where $a\le c$. Adding all $A$–$C$ edges raises grand welfare by $2ac/n$ and cannot lower the optimum, so

$$
\mathrm{OPT}\le g+2ac/n .
$$

Thus $g\ge\mathrm{OPT}/2$ when $b\ge a$, since $2|E|\ge2b(a+c)$. This also holds if both endpoints are cliques, since $a(a-1)+c(c-1)+2b(a+c)\ge2ac$. Two independent endpoints merge into one type.

It remains to consider $b<a$ with exactly one clique endpoint. All edges other than those in that clique meet $B$. They contribute at most $2b$ to welfare, since in each group they number at most the group size times its $B$ count. A clique of size $a$ contributes at most $a-1$, by adding the bounds $t-1$ for its nonempty pieces of size $t$.

If $C$ is the clique, $\mathrm{OPT}\le c-1+2b$, and

$$
2ng-n(c-1+2b)\ge(c-a-b)(c-1)+2b(a+c-b)\ge0.
$$

The last inequality uses $c-a-b\ge-b$ and $a>b$.

**The remaining orientation.** Let $A$ be the clique, $C$ independent, so $\mathrm{OPT}\le a-1+2b$. If $B$ is a clique or $c\ge ab$, take the partition $A,\ B\cup C$. A member of $A$ gets at least $1/2$ and could get only $b/(b+c+1)<1/2$. Members of $C$ have no friends in $A$. A member of $B$ could get $a/(a+1)$ in $A$, and gets at least this now. For clique $B$ use $b+c\ge a+1$, and for independent $B$ use $c/(b+c)\ge a/(a+1)$. Welfare is at least $a-1+b$.

Now $B$ is independent and $a\le c<ab$, so $b\ge2$. The two independent types can **both** be split. Set

$$
s=a+c,\qquad b_1=\lceil ab/s\rceil,\qquad b_2=b-b_1,\qquad
x=\lfloor b_1(s+1)/b\rfloor,\qquad y=s-x.
$$

The first group has all of $A$, $b_1$ players from $B$ and $x-a$ from $C$. The second has the remaining $b_2$ and $y$ players. Here $1\le b_1\le\lceil b/2\rceil\le a/2$, $b_2\ge1$ and $b_1\le2b_2$. Also $x\ge a$ since $b_1 s\ge ab$, while $y+1\ge b_2(s+1)/b>2b_2$ gives $y\ge2b_2\ge b_1$. Finally $x\le2a$. If $b_1=1$, then $s<a(b+1)$ and $x\le a(1+1/b)$. Otherwise $b_1<2ab/s$ and $x<2a+1$.

Put $D=b_2x-b_1y=bx-b_1s$. The floor defining $x$ gives $-b_2<D\le b_1$. These are exactly the comparisons needed up to slack.

| Move | Current utility | Utility after moving | No gain if |
|---|---|---|---|
| $C$, first to second | $b_1/(x+b_1)$ | $b_2/(y+b_2+1)$ | $D\le b_1$ |
| $C$, second to first | $b_2/(y+b_2)$ | $b_1/(x+b_1+1)$ | $D\ge-b_2$ |
| $B$, first to second | $x/(x+b_1)$ | $y/(y+b_2+1)$ | $D\ge-x$ |
| $B$, second to first | $y/(y+b_2)$ | $x/(x+b_1+1)$ | $D\le y$ |

The last two follow from $x\ge a>b_2$ and $y\ge b_1$. The first row also handles $A$, whose members have extra friends in the first group. The second group contributes $2b_2y/(b_2+y)\ge b_2$. The first contributes at least $(a-1)/2+b_1$ because

$$
\frac{a(a-1)+2b_1x}{x+b_1}-\frac{a-1}{2}-b_1
=\frac{(2a-x)(a-1)/2+b_1(x-b_1-(a-1)/2)}{x+b_1}\ge0 .
$$

This proves Theorem 1. For example, merely splitting $B$ evenly between the intact ends need not work. At $(a,b,c)=(3,2,6)$ with $B$ independent, a member of $C$ could improve from $1/7$ to $1/5$. The earlier case $c=ab$ gives the stable partition $A,\ B\cup C$ here.

## 3. Four types permit unbounded loss

**Theorem 2.** For every integer $m\ge5$ there is a connected graph of neighborhood diversity exactly four with $n\le2m^5$ and $\mathrm{PoS}>m/4$.

Take a path of types $W$–$X$–$A$–$Y$. The first two types are cliques and the last two are independent. Lowercase letters denote sizes. Set

$$
k=m^2,\quad y=m,\quad x=(k+2)m,\quad s=x+y,\quad
a=k(s+1)+1,\quad w=m^4.
$$

The four types are distinct since no two vertices from different types have identical neighborhoods after excluding one another. The following inequalities follow by substitution, using $m\ge5$.

$$
a+s<(y+1)(w+1),\qquad (k+2)y<s,\qquad
a+w+1\le(k+3)w,\qquad n=w+s+a\le2m^5.
\tag{1}
$$

For example the first reduces to $4m^3+m^2+2m<m^4$.

Let $C$ be the coalition containing $X$ in a stable partition. Each clique is intact by the true-twin property. Suppose first that $W$ is outside $C$. Put $r=|Y\cap C|$, $u=|A\cap C|$, $Q=y-r$, $O=a-u$. In each other coalition write $p,b$ for its $Y,A$ counts. No $A$-member wants to join $C$, and no $Y$-member does either. Thus

$$
(x+r)b\le p(u+1),\qquad pu\le(x+r+1)b .
\tag{2}
$$

Indeed these are the cross-multiplied tests with any $W$-vertices dropped from the current denominators, which can only help the incumbents. The corresponding inequality is automatic when the tested type is absent. Sum over all exterior groups and cancel $QO$ to obtain

$$
Qa\le (s+1)O,\qquad sO\le Q(a+1).
$$

If $Q>0$ then

$$
kQ<O\le kQ+\frac{Q(k+2)}s<kQ+1.
$$

There is no such integer $O$. So $Q=O=0$, leaving $W$ by itself. Each $X$-member now gets $1-(y+1)/(a+s)$ but could join $W$ for $1-1/(w+1)$, a strict improvement by (1). Hence $W$ and $X$ share $C$.

Write $r,u$ for the inside counts again. A member of $A$ outside $C$ could join for $(x+r)/(x+r+u+w+1)$. Summing its no-gain test over outside coalitions gives

$$
x(a-u)\le (y-r)(w+u+1)\le y(w+u+1).
$$

As $x=(k+2)y$ this implies $(k+3)(a-u)\le a+w+1\le(k+3)w$. Therefore $w+u\ge a$ and $|C|>a$.

Every edge except those within $W$ meets $X\cup Y$. The stable welfare is consequently at most

$$
\frac{w(w-1)}{|C|}+2s<3m^3+6m.
$$

Taking $W$ and $X$ as separate cliques, with the rest singletons, gives $w+x-2>m^4$. Since $4m^4>m(3m^3+6m)$ this proves the claimed ratio. In particular, the loss can grow at least as a constant times $n^{1/5}$ with four types.

## 4. Twin cover one and two

A twin cover is a set of vertices such that every edge missing the set joins true twins. Outside the cover the components are cliques, with uniform adjacency to each cover vertex.

**Theorem 3.** For twin cover number at most one, the price is strictly less than two with supremum two. Twin cover number two permits unbounded price, at least of order $\sqrt n$.

**One cover vertex.** Let it be $a$. Write $B=\sum_i(k_i-1)$ over the cliques of sizes $k_i$ left on deleting $a$. Their internal edges contribute at most $B$ to any partition, and edges at $a$ contribute less than two. Cliques with no neighbor at $a$ can stay intact. Assume $a$ is nonisolated, since otherwise the clique partition is optimal and stable.

Let $s$ count the leaves at $a$, and $m$ be the largest size of an adjacent clique of size at least two, if any. Put the leaves with $a$. If $m$ does not exist or $s\ge m$, leave all other cliques intact and separate. The center gets $s/(s+1)$, at least what it could obtain in any other group. Clique members get at least $1/2$ and would have at most one neighbor in the center's group. This is stable with welfare at least $B+1$.

If $s<m$, add a largest adjacent clique to the center's group. Again $a$ cannot gain elsewhere, its companions have all their friends with them and the other cliques are content. That group contributes

$$
\frac{m^2+m+2s}{m+1+s}\ \ge\
\frac m2+\frac32-\frac1m
$$

since the expression on the left is nonincreasing in $s$ and we can take $s=m-1$. Adding $B-(m-1)$ gives more than $(B+2)/2$. For sharpness take just one such clique and $m-1$ leaves. The leaves must follow $a$, who strictly prefers the clique to staying with only the leaves. Thus only the grand coalition is stable. Keeping the clique separate gives $m-1+2(m-1)/m$, and the ratio tends to two. This is a block split example of the kind used for the lower bound in [Bilò et al., Theorem 6](https://jair.org/index.php/jair/article/view/11211).

**Two cover vertices.** Join $a$ and $b$. Attach $L=m^2$ private leaves to $a$, add an independent set of $L$ common neighbors of $a,b$ and add a clique $K$ of size $m\ge2$ whose only outside neighbor is $b$. This gives $n=2m^2+m+2$. The pair is a twin cover. At least two are needed, as a private leaf edge and an edge from $b$ to $K$ are disjoint edges between vertices that are not true twins.

Every stable partition keeps $K$ together, the leaves with $a$ and each common neighbor with one of the two centers. If $K$ stands alone, the centers cannot be together, since $b$ would prefer $m/(m+1)$ to $1/2$. Suppose they are apart, with $x,y$ common neighbors respectively, $x+y=L$. Agent $a$ can join the group of $b$. Preventing that requires $L+x\ge y+1$, so $x>0$. A common neighbor with $a$ can also join the other group, requiring $L+x\le y+1$. Equality would imply $2x=1$.

Consequently $K$ must be with a center. Its coalition has size at least $L+1$ if with $a$, or if all common neighbors are with $b$ and it is with $b$. In the remaining case a common neighbor with $a$ gets at most $1/(L+2)$. The option to join $b$ forces the same lower bound $L+1$ on that coalition's size. Hence

$$
\mathrm{NS}<4+\frac{m(m-1)}{L+1}<5.
$$

The first term covers edges incident to $a$ or $b$. Taking $K$ alone, $a$ with the private leaves and $b$ with all common neighbors gives $m-1+4L/(L+1)\ge m+2$. Thus $\mathrm{PoS}>(m+2)/5$.

## 5. Deleting one vertex to obtain a forest

**Theorem 4.** For every even $N\ge2$ there is a graph on $n=5N+4$ vertices with feedback vertex number one and $\mathrm{PoS}>(n+16)/50$.

Put $m=2N+2$. Join two vertices $z,c$. Give them $m-1$ common neighbors $L$, give $c$ another $m-1$ private leaves $S$, and join $z$ to every vertex of a path $P$ on $N$ vertices. There are no more edges. Removing $z$ leaves a star and a path, and the original graph contains a triangle. The graph even has pathwidth two, as witnessed by successive bags consisting of $z$ and a path edge, then $z,c$ and each member of $L$, then $c$ and each member of $S$.

Let $Z,C$ be the coalitions of $z,c$ in any stable partition. All of $S$ is in $C$, and $L\subseteq Z\cup C$.

If $Z=C$, then $|Z|\ge2m$. If it misses all of $P$, then $z$ gets $1/2$ and can join any group in $P$ for at least $2/3$ since no such group can be a singleton. Hence $Z$ meets $P$.

If $Z\ne C$, we have $|C|\ge m$ and $|Z|\ge m$. For the latter, either all of $L$ follows $z$, or a member with $c$ gets $1/|C|$ and can obtain $1/(|Z|+1)$ by switching, with $|C|\ge m+1$. If $Z$ misses the path, it must be exactly $\{z\}\cup L$. Then $c$ gets at most $(m-1)/m$ and can obtain $m/(m+1)$ by joining $Z$. Again $Z$ meets $P$.

Now if any path vertex is outside $Z\cup C$, some path edge crosses from $Z\cup C$ to a group $D$ wholly within $P$. The endpoint on the large side has at most two friends in its own group, namely at most one path neighbor and possibly $z$. It gets at most $2/m=1/(N+1)$. Since $P$ meets $Z$, we have $|D|\le N-1$, and switching gives at least $1/N$. Impossible.

There are therefore at most two coalitions. When there is one, its welfare is $(16N+6)/(5N+4)<4$. Otherwise $C$ induces a forest, contributing less than two, and $Z$ has at most $|Z|-1$ edges at $z$ plus at most $N-1$ path edges, contributing less than $2+2N/m<3$. Thus $\mathrm{NS}<5$. Pair off the path edges in a perfect matching and pair $z$ with one common neighbor and $c$ with one private leaf. The welfare $N/2+2$ proves the result.

Forests themselves have price one. For completeness Section 7 includes this case in a wider class.


## 6. Maximum degree three

**Theorem 5.** Every graph of maximum degree at most three has a Nash stable welfare optimum, with groups of at most five vertices. The welfare conclusion fails at maximum degree four.

Write $S_j$ for a star on $j$ vertices. A **paw** is a triangle $pqr$ together with a pendant vertex $p'$ at $p$. A **diamond** is $K_4$ minus one edge.

**Reducing the possible coalitions.** Some optimum consists entirely of the following induced graphs.

| Type | $K_1$ | $K_2$ | $S_3$ | $S_4$ | triangle | paw | diamond | $K_4$ | $K_{2,3}$ |
|---|---|---|---|---|---|---|---|---|---|
| Welfare | $0$ | $1$ | $4/3$ | $3/2$ | $2$ | $2$ | $5/2$ | $3$ | $12/5$ |

Indeed, consider a connected group on $s$ vertices with $e$ edges. Its welfare is $2e/s\le3$. Whenever $s\ge2$, an inclusion-minimal edge cover gives a spanning collection of disjoint nontrivial stars, since each chosen edge must have an endpoint of degree one in the cover. Each star has at most four vertices. Extra induced edges only help.

* At most four vertices. The only connected graphs missing from the list are the four-vertex path and cycle. Two disjoint pairs suffice.
* Five vertices. A spanning tree has maximum degree at most three, so we can split off a pair leaving a connected triple. This suffices if $e\le5$. For $e=7$ the complement consists of a three-vertex path and a pair, and the original has a triangle disjoint from a pair. For $e=6$ the triangle-free case is $K_{2,3}$, since a five-cycle with a chord contains a triangle and a bipartition needs sizes two and three. Given a triangle, use it with the remaining pair if adjacent. Otherwise three edges join those two vertices to the triangle, so one is adjacent to two of its members. These four vertices give a diamond worth $5/2>12/5$.
* Six or seven vertices. A matching of size three gives three pairs, with the remaining vertex if present attached to a neighbor's pair. Otherwise the Tutte–Berge formula gives a nonempty set $A$ leaving at least $|A|+s-4$ odd components. A single deleted vertex leaves at most three components, forcing $s=6$ and sizes $1,1,3$, hence $e\le6$. For $|A|=2$ the remaining vertices are singletons, again $e\le6$. Larger $A$ are impossible. Thus $2e/s\le2$ in the absence of the matching, and a spanning collection of stars suffices.
* At least eight vertices. Each star contributes at least $3/8$ per vertex on average, so the collection gives at least three.

**The tie rule.** Among optima on the listed types choose one with the most paws. Suppose a player $v$ in $C$ gains by moving to $D$, with $d$ friends in $C$ and $k$ in $D$. A new singleton never helps. Thus

$$
k\ge1,\qquad d+k\le3,\qquad d(|D|+1)<k|C|.
$$

For $d=2$, only a degree-two vertex of $K_{2,3}$ moving to a singleton can improve. For $d\le1$ the table below lists all possible origins. Loss is measured in units of $1/30$ on removing $v$, allowing repartition of the remainder.

| Origin | $K_1$ | $K_2$ | $S_3$ leaf | $S_4$ leaf | paw pendant | $K_{2,3}$ degree two |
|---|---|---|---|---|---|---|
| $d$ | 0 | 1 | 1 | 1 | 1 | 2 |
| Loss | 0 | 30 | 10 | 5 | 0 | 12 |

In the last case the remainder is a four-cycle, worth two as two pairs. The next table gives guaranteed increases in the same units from adding $v$ to the destination and repartitioning. A dash means impossible. No outside player can have a friend in a $K_4$.

| Destination | $k=1$ | $k=2$ | $k=3$ |
|---|---|---|---|
| $K_1$ | 30 | — | — |
| $K_2$ | 10 | 30 | — |
| $S_3$ | 5 | 20 | 35 |
| $S_4$ | 25 | 25 | 25 |
| Triangle | 0 | 15 | 30 |
| Paw | 10 | 30 | 30 |
| Diamond | 15 | 15 | — |
| $K_{2,3}$ | 18 | 18 | 18 |

Here are the realizations of the bounds.

* For a singleton, pair or triangle keep the enlarged group. For $S_3$, one friend gives at least the welfare of $S_4$, two friends give a paw or a four-cycle and three give a diamond.
* For $S_4$, the diamond or $K_{2,3}$, pair $v$ with a friend. It must be a vertex of degree below three. The remainder is respectively $S_3$, a triangle or a four-cycle.
* For a paw, $p$ is saturated. If $v$ sees $p'$, use that pair and the triangle. With just one friend $q$ or $r$, take that pair and the remaining connected triple. If it sees both $q,r$, take the triangle on those two and $v$ with the pair $p,p'$.

For each allowed strict move the increase exceeds the loss except in two ties. This follows directly by comparing the two tables under the displayed inequalities and is also checked in Lean. In a strict welfare improvement the new groups need not belong to the list.

In the first tie a singleton joins a triangle with one friend, making a paw. In the second, a member of a pair wants to join another pair containing two friends. Group all four together. They induce a paw or have extra edges, in which case welfare increases strictly. Both ties therefore increase the paw count without destroying any paw. This contradicts the choice of optimum. The tie rule has a purpose even on the paw itself, where two disjoint pairs are optimal but unstable.

**A boundary example.** Take a $K_4$ on $a,b,c,d$, a vertex $x$ joined to $a,b,c$ and a leaf at $x$. The true twins $a,b,c$ stay together and $d$ follows them. The leaf follows $x$. If separate, $x$ can improve from $1/2$ to $3/5$. Thus only the grand coalition is stable, worth $10/3$. The four-clique and the remaining pair give four, optimal since each group contributes at most its size minus one. The price is $6/5$.

## 7. Triangles and common neighbors

**Theorem 6.** If $G$ has no triangle and no $K_{2,3}$ subgraph, then $\mathrm{PoS}=1$. Equivalently, in addition to excluding triangles we require that any two vertices have at most two common neighbors.

This allows four-cycles in the girth-at-least-five theorem of [Kaklamanis et al., Theorem 9](https://repository.essex.ac.uk/29051/1/Hedonic%20games.pdf#page=14). We give the matching argument and include the short stability argument for this case.

**Repartitioning.** We can replace each coalition by stars and singletons without reducing welfare. First remove any isolated vertices in the induced graph as singletons. If vertices remain, take a maximum matching of size $m$, leaving $\ell$ unmatched vertices. They are independent. In each matched pair only one endpoint can have unmatched neighbors, since two such neighbors would give an augmenting path or a triangle. Assign each unmatched vertex to any adjacent pair. This gives $m$ stars worth at least $m$ together. When $m=1$ the original group itself is a star.

For two matched pairs let $c$ count edges between them and $u$ count unmatched vertices touching both. We claim $c+u\le2$. Triangle-freeness gives $c\le2$. When $u>0$, name the pairs $pp',qq'$ with $p,q$ the endpoints adjacent to the common unmatched neighbors. Then $p,q$ are nonadjacent. Each of $pq',qp'$ if present adds a common neighbor, so there are at most $2-u$ such edges. An edge $p'q'$ rules out both of them by triangle-freeness. It also rules out $u=2$, since distinct common unmatched neighbors $v,w$ would give the augmenting path $v,p,p',q',q,w$. This proves the claim.

An unmatched vertex $v$ of degree $d_v$ touches $d_v$ pairs. Summing the claim over pairs of matching edges gives the following bound for the total edge count of the coalition.

$$
e\le m+2\binom m2+\sum_v\left(d_v-\binom{d_v}2\right)\le m^2+\ell .
$$

For $m\ge2$ this gives $2e/(2m+\ell)\le m$, as required.

**Stability.** Take an optimal partition into stars and singletons. A star of size $a$ has welfare $W(a)=2-2/a$, also valid for a singleton. No nonisolated vertex can be a singleton. It could join a neighboring star at its center or a pair or another singleton for a welfare increase, or pair with a leaf from a star of size $b\ge3$ at cost $2/[b(b-1)]<1$.

An outsider seeing a star's center sees no leaf of that star. Without seeing the center it sees at most two leaves, which are common neighbors with the center. Thus joining any other group pays at most $1/2$, so no center or member of a pair gains. If a leaf from a star of size $a\ge3$ wants to move to a group of size $b$ by joining a center or pair, it needs $a>b+1$. Moving it raises welfare by

$$
\frac{2}{b(b+1)}-\frac{2}{a(a-1)}>0 .
$$

If it sees a leaf of a star of size $b\ge3$, pairing the two leaves already increases welfare by at least $1-1/3-1/3$. All possibilities contradict optimality.

## 8. Deleting one edge to obtain a forest

**Theorem 7.** For graphs with feedback edge number at most one, the maximum price is $36/35$. It is attained on eight vertices.

By Section 1 we can work with a connected graph. If there is no triangle, Section 7 applies, since a $K_{2,3}$ would require at least two edge deletions. Suppose then that the unique cycle is a triangle $T$, and let $H=G-T$. Each component of this forest is attached to $T$ by a single edge. Call its endpoint in $H$ a root. Write $w(F)$ for optimal welfare on a forest $F$, with $w(\varnothing)=0$.

A connected group containing $T$ has welfare two. Every other connected group is a tree. If a tree group is not a star, cut a middle edge of a four-vertex path in it. The resulting two trees each have size at least two and welfare at least one, a strict improvement. We may therefore take an optimum consisting of connected groups, all stars except possibly one containing $T$.

**When no optimum keeps the triangle together.** All groups are stars. There are no singletons by the same welfare argument as in Section 7, where extra edges can only help. A move with only one friend in the destination cannot be profitable, by the star-size comparison there. A player with at least two friends in another connected group must be a triangle member with the other two there, since the graph has just one cycle. Thus the move offers $2/(b+1)$ for a destination of size $b\ge2$.

A star center of utility at least $2/3$ cannot gain. A pair member could gain in this way only for $b=2$, but merging the pairs would then preserve welfare and keep the triangle together. For a leaf in a star of size $a\ge3$, a profitable move needs $b\le2a-2$. The destination would gain $2/b$ while the origin loses only $2/[a(a-1)]$, a strict welfare improvement. Thus this optimum is stable.

**When some optimum keeps the triangle together.** Then $\mathrm{OPT}=2+w(H)$. Indeed we can take $T$ alone, and removing extra members from its group leaves its welfare at two and frees these players for the forest. Take an optimal partition of $H$ into stars and singletons. It is stable by Section 7. For each root put

$$
L(r)=w(H)-w(H-r)\ge0 .
$$

In this case two distinct roots satisfy

$$
L(r)+L(r')\ge1/3 .
$$

They lie in different forest components, so their removal costs add. The triangle with these two roots admits a star on three vertices and a disjoint pair. If the roots touch the same triangle member, use both with that member. Otherwise pair one root with its neighbor and use the remaining three together. This gives $7/3$ in place of two, proving the bound.

Take $T$ as one group with the chosen forest partition. Unless some root $v$ is a singleton or a leaf of a star of size $k\ge5$, this is stable. Each root can earn just $1/4$ at $T$, and each triangle member sees at most one vertex of each outside star.

If there is such a $v$, it satisfies $L(v)\le1/10$, since the cost of removing it from its group is zero or $2/[k(k-1)]$. Make $T\cup\{v\}$ one group and take any optimal star partition of $H-v$. This is stable, as follows.

* For every forest neighbor $z$ of $v$ in a new star of size $b$, appending $v$ produces a tree even when $b=1$. Its welfare gain is $2/[b(b+1)]$, so $2/[b(b+1)]\le L(v)\le1/10$. Thus $b\ge4$ and $v$ would get at most $1/5$ there, less than its current $1/4$. Also $z$ cannot be a leaf, since pairing $z$ with $v$ would gain $1-2/[b(b-1)]>1/10$ over $w(H-v)$. Hence $z$ will not join the new triangle group.
* Every other root $r$ satisfies $L(r)\ge1/3-1/10>1/6$. Its component is unchanged and its new star partition is optimal on that component. So $r$ is neither a singleton nor a leaf of a star of size at least four, since removing it would then cost at most $1/6$. It gets at least $1/3$ and could get only $1/5$ in the triangle group.
* There are no singletons left. An isolated vertex of $H-v$ would be a neighbor of $v$ or another singleton root, both excluded. Each triangle member gets at least $1/2$ and could get at most $1/3$ outside. All moves within $H-v$ are covered by Section 7.

A singleton root costs nothing. In the other case $\mathrm{OPT}\ge2+W(5)=18/5$, and the welfare loss is at most $1/10$. Consequently $\mathrm{PoS}\le (18/5)/(18/5-1/10)=36/35$.

**Attainment.** Take a triangle $abc$, a path $a,v,x$ and three leaves at $x$, with no other edges. The triangle and five-vertex star give $18/5$. In any stable partition the leaves stay with $x$ and the twins $b,c$ stay together. If $v$ stays with $x$ while $a$ is elsewhere, then $a$ must be with $b,c$. Now $v$ improves from $1/5$ to $1/4$ by joining the triangle. If $a,v,x$ are together without $b,c$, then $a$ prefers their pair. Thus with $v$ at $x$ only the grand coalition is possible, worth two.

If $v$ is away from $x$, it must be with $a$. The remaining pair $b,c$ can join $a,v$, join the group of $x$, or stand alone. The respective welfare totals are $7/2,7/3,7/2$. The second is unstable because $b$ would improve from $1/6$ to $1/3$, and the third is unstable because $a$ would improve from $1/2$ to $2/3$. The first is stable since the only edge between groups is $vx$, with the two players receiving $1/4$ and $3/4$ against an option of $1/5$ each. Hence $\mathrm{NS}=7/2$, and the ratio is at least $(18/5)/(7/2)=36/35$. The upper bound proves equality.
