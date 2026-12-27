# Regular colorings

[Main proof](PROOF.md) · [Finite construction](regular.py)

Fix $k\ge\ell+1$ and $\ell\ge4$. Set $h=k+\ell-1$. Suppose each vertex in a two-coloring of $K_{2h+1}$ has degree $h$ in each color. Then **each prescribed vertex is a center in each prescribed color** for $C_{2\ell}^k$. The regular case for the Ramsey upper bound is already covered by [the December 5 manuscript, Theorem 1.4](https://github.com/shubhamphal/arxiv-2612-03131/blob/06787c0e3da4341cdd635bdbe00142d85d8fd697/paper/arxiv_2612_03131.tex). We give a construction with the color fixed in advance.

Fix the vertex $v$ and call the chosen color red. Partition the remaining vertices into $A=N_R(v)$ and $B=N_B(v)$, both of order $h$. Let $G$ be the red graph on $B$, and put $D(x)=N_R(x)\cap A$ for $x\in B$.

We have $|D(x)|=h-d_G(x)\ge1$. Each vertex of $A$ is red to $v$, so has at most $h-1$ red neighbors in $B$. Counting across the cut gives
$$
 h^2-2e(G)=\sum_{x\in B}|D(x)|\le h(h-1).
$$
Hence $e(G)\ge h/2\ge2$. This count holds separately for either color.

Set $m=2\ell-3$. We seek a red path of order $m$ with ends in $B$, at most $\ell-3$ internal vertices from $A$, and distinct fresh red neighbors in $A$ for its two ends. Appending these two neighbors and closing at $v$ gives a $2\ell$-cycle using at most $\ell-1$ vertices of $A$, leaving at least $k$ for the pendant edges.

## Endpoint estimates

Choose a longest path $P_1$ in $G$, delete its vertices, choose a longest path $P_2$ in what remains, and continue until $B$ is exhausted. Allow one-vertex paths. Write $G_i$ for the residual graph in which $P_i$ was chosen, $p_i$ for its order and $x_i$ for its final vertex. Orient each path arbitrarily. Since there are at least two edges, either $p_1\ge3$ or $G$ is a matching with at least two edges, so $p_1=p_2=2$.

A vertex remaining after removal of $P_j$ has at most $\lfloor(p_j-1)/2\rfloor$ neighbors on $P_j$. It can meet neither an endpoint nor two consecutive vertices, since either would lengthen the path.

If $z$ remains after removal of $P_i$, then
$$
 d_{G_i}(x_i)+d_{G_i}(z)\le |V(G_i)|-2.
$$
Indeed, write $P_i=u_1\ldots u_p$, with $x_i=u_p$. Every neighbor $u_j$ of $x_i$ in $G_i$ lies on the path. Its successor $u_{j+1}$ cannot meet $z$, since we could follow the path through $u_j$, jump to $u_p$, traverse the segment back to $u_{j+1}$ and append $z$. These forbidden successors are distinct and omit $u_1$, another nonneighbor of $z$. Excluding $z$ itself gives the claimed estimate, including $p=1$.

Restoring the earlier paths therefore gives
$$
 d_G(x_i)+d_G(z)\le h-2-\sum_{j<i}\big(p_j-2\lfloor(p_j-1)/2\rfloor\big)
 \le h-i-1.
$$
Every vertex $z$ on a later path consequently satisfies
$$
 |D(x_i)\cap D(z)|\ge h-d_G(x_i)-d_G(z)\ge i+1. \tag{1}
$$
For $t\ge2$ the last endpoint alone satisfies
$$
 |D(x_t)|\ge 1+\sum_{j<t}\big(p_j-\lfloor(p_j-1)/2\rfloor\big)\ge t+1. \tag{2}
$$
Here $d_{G_t}(x_t)\le |V(G_t)|-1$, and the first summand is at least two because $p_1\ge2$.

## Exact length and distinct connectors

If $p_1\ge m$ and $G$ is not complete, we may start a longest path at a nonuniversal vertex. Indeed, if the initial endpoint is universal, the path spans $B$ and closes to a cycle, which we can reopen at such a vertex. Use the first $m$ vertices. The first endpoint has at least two choices in $A$ and the last has at least one. In the complete case every $D(x)$ is a singleton. They cannot all coincide because their common vertex would have red degree at least $h+1$, counting $v$. Prescribe two ends with distinct neighbors and use any $m-2$ other vertices of $B$ between them.

Suppose $p_1<m$. Let $S_i=p_1+\cdots+p_i+i-1$ and let $t$ be the first index with $S_t\ge m$. Such an index exists because $h\ge m$. In fact $2\le t\le\ell-2$. If $t>\ell-2$, the first $\ell-2\ge2$ paths contain at least two edges between them, hence at least $\ell$ vertices. This gives $S_{\ell-2}\ge2\ell-3=m$, a contradiction.

* If $S_{t-1}\le m-2$, take the first $t-1$ paths whole and the final $m-S_{t-1}-1$ vertices of $P_t$. This length lies between one and $p_t$.
* If $S_{t-1}=m-1$, omit the first vertex of $P_1$, keep $P_2$ through $P_{t-1}$ whole and use just $x_t$ from $P_t$. This is possible because $p_1\ge2$.

Every segment is nonempty and still ends at $x_i$. The segments with one connector between each consecutive pair use exactly $m$ vertices, with $t-1\le\ell-3$ connectors.

Reserve one vertex of $D(w)$ for the start $w$ of the first segment. For $i=1,\ldots,t-1$ join $x_i$ to the first vertex $z$ of the next segment through a fresh vertex of $D(x_i)\cap D(z)$. At most $i$ choices are occupied so (1) suffices. Finally at most $t$ choices are occupied, so (2) gives a fresh neighbor of $x_t$. This proves the regular case.

Only local path extensions are needed. Start a path with a remaining edge whenever possible. Repeatedly extend an end, insert an outside vertex between consecutive vertices or use the reversal in the endpoint estimate, restarting after every success. At termination all bounds above apply. A path of two vertices surviving these tests has endpoints isolated from the rest, so a second edge, when needed, survives in the residual graph. When the first path has order at least $m$, the endpoint test also suffices for the universal-vertex argument. Each success increases path length by one. Testing all positions and outside vertices takes $O(h^2)$ time with an adjacency matrix, giving $O(h^3)$ time for the construction at a fixed center and color.
