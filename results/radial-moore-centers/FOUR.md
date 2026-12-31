# Four times the degree, up to a sublinear error

With the notation of [BOUND](PROOF.md), put $t=\lceil 3d^{2/3}\rceil$. For every $d\ge5$ we have
$$
      b\ \ge\ 4d-4t-\frac{48d^2}{t(t+1)}
      \ \ge\ 4d-\frac{52}{3}d^{2/3}-4.                                \tag{1}
$$
This applies also when $4d-3$ is a square. The proof uses the rank of a matrix on low-degree vertices first, then the graph on a small set of high-degree vertices.

## Splitting by degree

Suppose the first inequality fails. Write $Y=\{x\in B:k_x>t\}$, $h=|Y|$, $L=B\setminus Y$. By (2) of BOUND,
$$
            h\,t(t+1)\le\sum_{x\in B}k_x(k_x-1)
                    =\sum_{x\in B}q_x\le b(b-d-1)<12d^2 .
$$
Set $g=d-t-h$. Then $2d+1\le b<4g$, so $t+h<d/2$. Also $h<4d^{2/3}/3$ and $4t>3h+2$.

From each block meeting $Y$ discard the entire block. Every $x\in L$ still lies in at least $g$ blocks, as each point of $Y$ can share at most one block with $x$. Let $X$ be the set of nonzero rows of the principal submatrix $D_{LL}$, and write $w=|X|$. For the incidence matrix $G$ of the remaining blocks on $X$ (one row per block), and $P=D_{XX}$, we have
$$
                                  GP=0 .                              \tag{2}
$$
Indeed the sum of the defect rows over each original block is zero, and rows in $L\setminus X$ vanish on $L$.

## An obstruction to a nonzero matrix

Suppose $X$ is nonempty. Every column of $P$ has at least $g$ entries of each sign. Starting with any nonzero entry, its row index lies in at least $g$ retained blocks. Each needs an opposite sign in that column by (2), and these witnesses are distinct because two vertices share at most one block. Applying this argument also to an entry of the opposite sign proves the assertion.

Write $R$ for $G^\top G$ with its diagonal set to zero. Its off-diagonal entries are zero or one. They vanish wherever $P$ is nonzero since a pair in one block has no other path of length at most two. Therefore the mean row sum $u$ of $R$ satisfies $0\le u\le w-1-2g$. On the column space of $P$, (2) gives $v^\top Rv\le-g\|v\|^2$. By the variational principle at least $\operatorname{rank}P$ eigenvalues of $R$ are at most $-g$. Its largest eigenvalue is at least $u$ by testing on the all-ones vector. Hence
$$
 (\operatorname{rank}P)g^2\le\operatorname{tr}(R^2)-u^2
        = u(w-u) \le 2g(w-2g)<4g^2 ,
$$
where $w-2g<w/2$ because $w\le b<4g$.

A symmetric matrix of rank at most three, with zero diagonal and no zero rows, has proportional rows at every pair with zero mutual entry. To see this, quotient the coordinate space by the kernel, with the nondegenerate symmetric form induced by the matrix. The two coordinate vectors span a totally isotropic subspace, which lies in its orthogonal complement and hence has dimension at most one. Both images are nonzero, proving proportionality.

Partition the rows of $P$ by proportionality. A retained block meeting $X$ lies in just one such class after intersection with $X$, since entries within a block vanish. In a class fix a reference row. Each row in it has at least $g$ distinct companions with coefficients of opposite sign relative to that reference, by (2) and the block intersections. Each class thus contains at least $2g$ points. At least two classes are necessary since a nonzero entry precludes proportionality. This contradicts $w<4g$, proving $D_{LL}=0$.

## The remaining vertices

Put $U=\{x\in B:k_x\ge d-h\}\subseteq Y$. Every nonzero entry of $D$ has at least one endpoint in $U$. Indeed for $x\in L$ the row has all its negative partners in $Y$, so $s_x\le h$ and (3) of BOUND, including its negative version, forces every partner into $U$. If $x\in Y\setminus U$, the preceding conclusion gives no partners in $L$, and the same argument applies. In particular $U$ is nonempty.

Each member of $U$ has at least $d-2h+1$ neighbors in $L$. Two members have at most one common neighbor there, as two would give a pair of light vertices with positive defect. If $|U|\ge4$, the union of the light neighborhoods of any four gives
$$
                 b\ge h+4(d-2h+1)-6=4d-7h-2>4g,
$$
a contradiction. Thus $1\le|U|\le3$.

For each $y\in U$ choose a neighbor $x$ in $L$ adjacent to no other member of $U$. This is possible because $d-2h+1>2$ and at most two light neighbors are shared. We have $D_{xy}=0$, since a triangle through $x$ would make its two neighbors on that triangle positive partners of $x$ and hence members of $U$. But $x$ must have both a positive and a negative partner, and both lie in $U\setminus\{y\}$. It follows that $|U|=3$. Denote those partners by $z$ and $v$ respectively.

Since $D_{xv}=-1$, $y$ cannot be adjacent to $v$. Since $D_{xz}>0$ and $xz$ is not an edge, $x,z$ have two distinct common neighbors. These neighbors have positive mutual defect and one of them must belong to $U$. Only $y$ is possible. Thus $y$ is adjacent to $z$. Every vertex of $U$ has exactly one neighbor in $U$, impossible for three vertices. This proves (1).
