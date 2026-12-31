# How many centers can a radial Moore graph have?

For a connected simple $d$-regular graph of order $d^2+1$, radius two and diameter three, write $C$ for its set of centers (vertices of eccentricity two), $B$ for the other vertices, and $b=|B|$. Let $C(d,2)$ be the largest possible $|C|$.

[Ceresuela and López, Problem 4.2](https://repositori.udl.cat/bitstreams/e1ecb3eb-af3b-486c-8bd9-f6053c9ed9f8/download#page=10) ask for improved bounds, especially at radius two. The bound there is $b\ge6$ and the authors suggest $C(7,2)=28$. The [preprint, page 18](https://arxiv.org/pdf/2411.19587#page=18) contains the same problem. The question on maximal total status just above it is different.

**Theorem.** For $d=4$ we have $b\ge8$. For every $d\ge5$ we have
$$
                       b\ge 2d+1,\qquad C(d,2)\le d^2-2d .
$$
For $4d-3$ nonsquare, a [spectral argument](SPECTRUM.md) strengthens this asymptotically to $b\ge (2^{-2/3}-o(1))d^{5/3}$. A [separate count](SEVEN.md) gives $28\le C(7,2)\le32$. These improve the upper bound at radius two without determining it in general.

**Stronger bounds.** The arguments below supply the finite estimates and the notation for the [full sequence of proofs](README.md#proofs). In particular, [the two thresholds](LEVELS.md) and [the remainder estimate](ERROR.md) give $b\ge (15/64)d\log_2 d-O(d\log\log d)$ for all sufficiently large degrees. For nonsquare $4d-3$, [projection](PROJECTION.md) gives $b\ge(4\sqrt3/5-o(1))d^{7/4}$. In degree seven the [last two exclusions](NINETEEN.md) improve the upper bound to 30.

## Walk defects and sets of neighbors

Let $A$ be the adjacency matrix, $J$ the all-ones matrix and
$$
                         D=A^2+A-(d-1)I-J .
$$
The diagonal vanishes. Off the diagonal this counts the paths of length one or two between two vertices, minus one. The matrix is symmetric, has zero row sums and commutes with $A$. A row vanishes exactly at a center, since the $d^2$ available paths must cover all $d^2$ other vertices. At a noncenter some pair of paths to the same endpoint forms a triangle or a quadrangle. Conversely all vertices of a triangle or a quadrangle are noncentral. Thus every path contributing to a positive entry lies in $H$, the graph induced by $B$, and every vertex of $H$ has degree at least two there.

For $x\in B$ write
$$
 k_x=\deg_H(x),\quad q_x=\sum_{a\sim_H x}(k_a-1),\quad
 s_x=\sum_{y:D_{xy}>0}D_{xy}=|\{y:D_{xy}=-1\}|.
$$
In particular $k_x\le q_x$ and $s_x\le q_x$, the latter because each unit of excess uses a two-step path in $H$.

For a center $c$, call $N(c)\cap B$ a block. Its rows of $D$ sum to zero by $AD=DA$, hence a nonempty block has at least two members. Distinct members are nonadjacent and have no common neighbor other than $c$, since $c$ lies on no short cycle of length three or four. Through each $x\in B$ there are $d-k_x$ blocks. The other members are all distinct, with total number
$$
                      b-1-k_x-q_x .                                      \tag{1}
$$
Indeed the sum over $y\in B\setminus\{x\}$ of $1+D_{xy}$ equals $b-1$. Of these paths, $k_x+q_x$ stay in $H$ and all others go through a center. In particular
$$
 q_x\le b-d-1,\qquad
 \#\{\text{two-member blocks through }x\}\ \ge\ 2d+1-b+q_x-k_x.            \tag{2}
$$
The second inequality follows by counting at least two other members for each larger block. Two members of a size-two block have opposite rows.

If $D_{xy}=\mu>0$, each block containing $y$ must also contain at least $\mu$ of the negative entries of row $x$. These sets of entries are disjoint, so
$$
                     s_x\ge\mu(d-k_y).                                   \tag{3}
$$
The same bound with $\mu=1$ holds when $D_{xy}=-1$, by finding a positive entry in each block.

Call a row simple if every positive entry is one. A row with an opposite is simple, since negative entries can only be $-1$. For a simple row let $t_x$ be the number of edges at $x$ lying in triangles. These edges occur in disjoint pairs, since an edge in two triangles would give a multiple entry. Each adjacent positive partner uses one two-step path, and each nonadjacent positive partner uses two. Thus
$$
                  2s_x\le q_x+t_x,\qquad t_x\le k_x,\quad t_x\text{ even}. \tag{4}
$$

## A uniform bound

For $d=4$, (2) gives $b\ge7$. Equality forces $q_x=k_x=2$ and $H$ is a disjoint union of triangles and quadrangles, since every vertex lies on such a cycle. A quadrangle would give $s_x=1$ contrary to (3), and seven is not divisible by three.

Assume $d\ge5$ and $b\le2d$. By (2) every row in $B$ is simple and $q_x\le d-1$. A vertex $x$ of degree two in a triangle $xau$ has $s_x=2$, since $a,u$ cannot have a second common neighbor. Thus $k_a,k_u\ge d-2$ by (3), forcing $q_x\ge2d-6$. This is impossible for $d\ge6$. For $d=5$ both degrees must be three and the third neighbor $v$ of $a$ besides $x,u$ has degree two by $q_a\le4$. The vertex $v$ cannot be in a triangle because $au$ and $ax$ already belong to one. A quadrangle through $v$ would have an opposite vertex adjacent to $a$ of degree at least four by (3), also impossible. Here we used that a degree-two vertex outside triangles has exactly one positive partner, the opposite vertex of its quadrangle, because its two neighbors have at most two common neighbors.

A degree-two vertex now forces a positive partner $y$ of degree at least $d-1$. Since $q_y\le d-1$, all neighbors of $y$ have degree two and $y$ lies on no triangle. Equations (3) and (4) imply $2(d-2)\le2s_y\le d-1$, a contradiction.

Write $m,M$ for the minimum and maximum degree in $H$. We have $m\ge3$ and $m(m-1)\le M(m-1)\le d-1$. Choose $x$ of degree $m$ and a positive partner $y$. By (3) and (4),
$$
        2(d-m)\le2s_y\le d-1+\frac{d-1}{m-1},
        \qquad (m-2)d\le 2m^2-3m .
$$
For $m\ge4$ this contradicts $d\ge m(m-1)+1$ (the difference is $m(m-2)(m-3)-2>0$). For $m=3$ only $7\le d\le9$ remain.

For $d=7,8$ the graph $H$ is cubic and $q_x=6$. Thus $d-3\le s_x\le4$, excluding eight. At seven, (2) requires $b=14$ and (4) requires $t_x=2$ throughout, partitioning 14 vertices into triangles. For $d=9$ we have $M\le4$. At a degree-three vertex (3) and (4) force $s_x=5$ and $t_x=2$. Both neighbors in its triangle have degree four by (3). But every four has only degree-three neighbors since $q\le8$. This concludes the proof.
