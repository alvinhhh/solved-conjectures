# When every peripheral deletion is a cut

[Overview and references](README.md) · [Main theorem in Lean](../../lean/OuterAnswer.lean) · [Examples](verify.py)

Let $P$ be the set of vertices whose eccentricity equals the diameter of a finite connected simple graph $G$. In [Conjecture 3, p. 4](https://math.ecnu.edu.cn/zhan/papers/Hu_Zhan_Zhang_2024.pdf#page=4), Hu, Zhan and Zhang ask whether $k$-connectivity and $|P|\ge k\ge2$ guarantee a $k$-set in $P$ whose deletion leaves a connected graph. Distances defining $P$ are measured before deletion.

**Theorem.** For every $k\ge6$ there is a graph on $13k$ vertices of connectivity $k$ and diameter four in which $P$ consists of exactly $k$ vertices and $G-P$ has two components.

## 1. The two sides

Make an independent set of $k$ terminals and give them the six labels $+1,+2,+3,-1,-2,-3$, using each at least once. For instance, use one of each and give the remaining terminals label $+1$.

On each of two sides, make three groups indexed by $i=1,2,3$. A group has $k$ core vertices and $k$ leaf vertices. Put in precisely the following edges.

* On a given side the $3k$ cores form a clique. Each leaf is adjacent to all cores in its own group.
* A terminal labelled $+j$ meets every vertex of group $i$ on both sides for $i\ne j$.
* A terminal labelled $-j$ meets the leaves of group $j$ on both sides.

Here “leaf” names a class of vertices. Its members have several neighbors. Call all vertices on the two sides internal. There are $12k$ internal vertices.

## 2. Connectivity

Deleting fewer than $k$ vertices leaves a core and a leaf in each group on each side. Each surviving side is connected by its core clique. At least one terminal survives, and **every** surviving terminal has a neighbor on both sides. Thus the remaining graph is connected. Removing all $k$ terminals separates the sides, proving that the connectivity is exactly $k$.

## 3. The distances

Any two internal vertices use at most two group indices. A positive terminal of a third index is a common neighbor, even when the vertices lie on opposite sides. Thus the distance between internal vertices is at most two. Every terminal has an internal neighbor, so an internal vertex is within three steps of every terminal and the diameter is at most four.

Fix terminals labelled $+i$ and $-i$. Their neighborhoods are disjoint. The latter neighborhood consists of leaves of index $i$. Those leaves have no internal neighbors of another index, so there is no edge between the two neighborhoods either. The terminals are at distance four. Every terminal has an opposite label present, and every internal vertex has eccentricity at most three. This proves that the terminals are exactly $P$. The only eligible deletion is therefore the disconnecting one in §2. $\square$

## 4. More peripheral vertices than required

The conclusion can also fail when there are many choices of the set to remove. This second construction is a written extension.

**Proposition.** For every integer $h\ge1$ there is a graph with connectivity $k=3h+6$, diameter three and exactly $k+h$ peripheral vertices in which **every** set of $k$ peripheral vertices is a cut.

Put $q=2h+3$, so $2q=k+h$. Take a set $P$ consisting of a positive clique and a negative clique, each indexed by $1,\ldots,q$, with no edges between the cliques. For every $k$-subset $T$ of $P$ make a separate clique $H_T$. For each $-j\in T$ give this clique $k$ vertices of type $j$. Each such vertex has neighborhood in $P$ equal to
$$
\{-j\}\ \cup\ \{+i\in T:i\ne j\}.
$$
There are no edges between distinct added cliques.

Since $T$ misses only $h$ vertices, it contains at least $h+3$ of either sign. Each new vertex has a neighbor of each sign and at least $h+2$ positive neighbors. It is within distance two of all of $P$. Any two new vertices share a positive neighbor since $2(h+2)>q$. If $i\ne j$, take a $T$ containing $+i$ and $-j$. A type-$j$ vertex joins them in two steps. The pair $+j,-j$ has no common neighbor and is at distance three by going first to some $+i$ with $i\ne j$. This establishes the diameter and identifies $P$ as the periphery.

The external neighborhood of $H_T$ is exactly $T$. Every negative in $T$ sees its own type, and every positive in $T$ sees a different index. After fewer than $k$ deletions, each type remains represented in each clique. Any two surviving vertices of $P$ occur together in some $T$, hence are connected through what remains of $H_T$. Every $T$ still has a surviving member, so all added cliques attach to that component. But deleting any $k$-set $T$ of $P$ separates $H_T$ from the $h$ surviving vertices of $P$. This proves the proposition. $\square$
