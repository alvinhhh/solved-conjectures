# The degree-seven case

We prove
$$
                           28\le C(7,2)\le32.
$$
The lower bound checks the edge-switch example suggested in the original question. The upper bound refines [BOUND](PROOF.md), whose notation and numbered inequalities we use throughout.

Suppose to the contrary that there are $b\le17$ noncenters. We already know $b\ge15$. Then $q_x\le b-8\le9$, and the number of two-member blocks through $x$ is at least $q_x-k_x-2$.

## Multiple entries

If $D_{xy}=\mu\ge2$, neither row can have an opposite. Thus $q_i-k_i\le2$ for $i=x,y$. This difference is the sum of $k_a-2$ over neighbors $a$ of $i$ in $H$.

If $x,y$ are adjacent, both degrees are at most four. Then $6\le s_i\le q_i\le6$ by (3). Hence both degrees are four, $\mu=2$, and all neighbors other than the opposite endpoint have degree two. The two common neighbors $u,v$ have $D_{uv}=1$, and the only positive entries of row $u$ are ones at $x,y,v$. This contradicts $s_u\ge7-k_v=5$.

If $x,y$ are nonadjacent, they have $\mu+1$ common neighbors. At most two have degree above two, and each has degree at most four. For a degree-two common neighbor $u$, the positive entries are ones exactly at the other common neighbors, so $s_u=\mu$. For $\mu=2$ this contradicts (3). For $\mu\ge3$ at least two common neighbors have degree two, forcing $\mu\ge5$ by (3). Then $k_x,k_y\ge6$ and $q_u\ge10$, impossible.

## Degree-two vertices

All rows are now simple. As in BOUND, a degree-two vertex in a triangle has positive mass two and otherwise has a unique positive partner, its opposite on a quadrangle, of degree at least six.

Suppose a degree-two vertex $x$ lies on a triangle $xau$. We have $k_a,k_u\ge5$ by (3) and $k_a+k_u\le11$ by $q_x\le9$. Since $q_a\ge k_a+k_u-2$, among its neighbors other than $u$ at most one has degree above two and that degree is at most three. Choose another degree-two neighbor $v\ne x$ of $a$. It cannot lie in a triangle since only $u$ could be the required high-degree neighbor of $a$ and $au$ is already in one. Thus $v$ lies on a quadrangle with opposite $u$, forcing $k_u=6$, $k_a=5$. The fourth vertex is adjacent to $u$ and has degree two since $q_u\le9$. Its opposite $a$ has degree five, impossible.

There are therefore no degree-two vertices in triangles. If any degree-two vertex exists, its opposite $y$ has degree at least six. Since $q_y\le9$, some neighbor of $y$ has degree two. The opposite of this neighbor is adjacent to $y$ and has degree at least six. This would give $q_y\ge10$.

## Relations among rows

All degrees in $H$ are now three or four since $2k_x\le q_x\le9$. Let $F$ count the fours. Each has at least three three-neighbors, so $F\le b/2$. If $b=17$, parity of the degree sum gives $F$ odd, hence $F\le7$.

Every vertex occurs in a size-two block since $q_x-k_x-2\ge1$. Group the nonzero rows up to sign. Every class has both signs, entries within a class vanish by the zero diagonal, and entries between two classes are either all zero or all nonzero by symmetry. Every row has support of size $2s_x\ge6$. A row of mass three has only fours in its support by (3) and its negative-entry version.

Suppose there is a block of size three. Its rows must be in distinct classes, since a pair of opposite rows would force a zero row, and equal rows would force a multiple entry. Each occupied column has one $+1$ and one $-1$. Hence the union of the three supports has size $s_1+s_2+s_3$. The union avoids all three classes, since entries within the block vanish, so its size is at most $b-6\le11$.

Two masses equal to three would require at least nine fours, since each occupied column occurs in at least one of these two rows. Thus the masses are $3,4,4$, $b=17$, and the three classes have size two each. Every vertex in the classes has just one possible opposite, so $q_x-k_x-2\le1$ forces all six to be threes with only three-neighbors. Yet the mass-three row requires $F\ge6$, giving $F=7$. These seven fours need at least 21 edges to the four remaining threes, impossible.

Thus larger blocks have size at least four. A three occurs in four blocks with at most $16-3-6=7$ other members in total by (1), so at most one block is larger than two. A four occurs in three blocks with at most $16-4-8=4$ other members, so all are size two. Each vertex has at least three distinct opposite rows. Each class therefore contains at least six vertices and there are at most two classes. One would force $D=0$. With two, each class has even size, the support size of any row in the other class. This leaves only $b=16$.

In this case $q_x\le8$. No triangle is possible, as all three pairs of vertices of a triangle have positive entries and only two classes exist. Thus $2s_x\le q_x\le8$, and the two classes each have size eight. Every $q_x$ equals eight. Consequently a three has exactly two four-neighbors, and a four has only three-neighbors. Counting edges between the two degree groups gives twice as many threes as fours, impossible on 16 vertices. This proves the upper bound.

## A graph with 28 centers

Use symbols $A_{ij},B_{ij}$ with $i,j$ modulo five. At fixed $i$ join the $A$ vertices by steps $\pm1$ in $j$ and the $B$ vertices by steps $\pm2$. Add $A_{ij}B_{k,j+ik}$ for every $i,j,k$. This is a standard representation of the Hoffman–Singleton graph. Remove $A_{00}A_{01}$ and $A_{03}B_{13}$ and insert $A_{00}A_{03}$ and $A_{01}B_{13}$. The resulting simple graph is seven-regular.

For reproducibility [verify.py](verify.py) checks all distances directly. Starting with each singleton, repeatedly take the union with its neighbors. After two rounds the set is the full graph except for starts in the following list, and after three rounds all starts cover the graph:
$$
\begin{array}{l}
 A_{00}, A_{01}, A_{03}, A_{04}, A_{12}, A_{21}, A_{30}, A_{44},\\
 B_{00}, B_{01}, B_{03}, B_{11}, B_{13}, B_{20}, B_{21}, B_{23},\\
 B_{30}, B_{31}, B_{33}, B_{40}, B_{41}, B_{43}.
\end{array}
$$
Hence exactly $50-22=28$ vertices are centers.
