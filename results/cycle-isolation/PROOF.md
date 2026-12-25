# Total isolation of cycles in squares of cycles

[Overview and verification](README.md)

A set $D$ is **total** if every vertex of $D$ has a neighbor in $D$. Let $\iota_t(G,C_m)$ be its minimum size subject to $G-N[D]$ containing no copy of $C_m$. Here $N[D]$ includes $D$ itself. A copy may have chords.

[AFTD OP-4375](https://rainwangphy.github.io/aftd-platform/problems/#OP-4375) proposes $\iota_t(G,C_m)\le 2n/(m+2)$ for connected simple graphs on $n$ vertices and $m\ge4$, excluding $C_m$ and the connected graphs of order $m+1$ containing $C_m$. The list also asks about equality. The motivating [paper by Zhang, Wang and Xu](https://arxiv.org/abs/2612.37290) concerns cliques. For the distinction between cycles and cliques in ordinary isolation see also [Borg](https://arxiv.org/abs/2303.13709).

The literal exceptions already miss $C_m$ with a chord. Its order is $m$ and its minimum is two, exceeding $2m/(m+2)$. We give counterexamples independent of this small-order issue.

## Cycle squares

Write $G=C_{m+9}^2$, joining two residues modulo $m+9$ if they differ by $\pm1$ or $\pm2$. For every $m\ge5$,

$$
\iota_t(G,C_m)=4 .
$$

Any $m$ consecutive vertices contain a cycle of length $m$. Number them from $1$ through $m$, visit the odd indices in increasing order and then the even indices in decreasing order, and return to $1$. Every step has size one or two.

A nonempty total set of size at most three has a vertex adjacent to every other vertex in the set. Relative to this center all its vertices have representatives in $[-2,2]$, so the closed neighborhood lies in $[-4,4]$. The remaining $m$ consecutive vertices contain the required cycle. The empty set also leaves one. Conversely, $\{0,1,3,5\}$ is total and its neighborhood covers $-2,-1,\ldots,7$. Only $m-1$ vertices survive.

The graph is connected and outside the exceptions by order. For $m=6$ the surviving cycle relative to the center is $5,7,9,10,8,6,5$, and

$$
4>\frac{2\cdot15}{6+2} .
$$

More generally $4>2(m+9)/(m+2)$ exactly when $m>5$. At $m=5$ equality holds. Yet the graph has order $14$, not $7$, and no bridge because it contains a spanning cycle. Every corona described in the question has a bridge at each attachment. Thus the proposed equality characterization also fails.

## Unbounded excess

Fix $m\ge8$. Take a connected graph on $q$ vertices $u_i$. At each $u_i$ attach a fresh copy $F_i$ of $C_{m+9}^2$ by a path $u_i,x_i,p_i$ with a new internal vertex $x_i$ and $p_i\in V(F_i)$. The resulting order is $q(m+11)$.

A total isolating set $D$ must take at least four vertices from each unit $\{u_i,x_i\}\cup V(F_i)$. Suppose it takes at most three, and put $S=D\cap V(F_i)$.

* If $x_i\notin D$, then $S$ is total inside $F_i$ and no external vertex of $D$ deletes a vertex there. The preceding proof leaves an $m$-cycle.
* If $x_i\in D$ and $u_i\notin D$, then $p_i\in S$ by totality. There is room for at most one more member of $S$, necessarily adjacent to $p_i$. All deletions in $F_i$ lie within four cyclic positions of $p_i$.
* If both $x_i,u_i\in D$, then $S$ is empty or consists only of $p_i$. The deletions lie within two positions of $p_i$.

Again at least $m$ consecutive vertices survive in each of the last two cases, a contradiction. Thus the minimum is at least $4q$, exceeding the proposed bound by at least

$$
4q-\frac{2q(m+11)}{m+2}=\frac{2q(m-7)}{m+2}.
$$

This grows linearly with $q$ even for a fixed cycle length. The argument uses totality to control the locations of the selected vertices. It gives no such lower bound for ordinary isolation.
