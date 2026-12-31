# A superlinear lower bound in every degree

For every radial Moore graph of radius two and degree $d$, the number $b$ of noncenters satisfies
$$
              b\ \ge\
                 \left(\sqrt{\frac{2}{4\log 2-1}}-o(1)\right)d\sqrt{\log d}
                    \qquad(d\to\infty).                                \tag{1}
$$
All logarithms are natural. Equivalently, subtract this lower bound from $d^2+1$ to bound $C(d,2)$ from above. This estimate includes square values of $4d-3$. For nonsquare values see the stronger [projection bound](PROJECTION.md).

The key is to count the distinct rows of a low-degree defect matrix in two ways. Averaging neighborhoods forces many different rows. Block incidence limits how much information a small number of columns can carry, even if individual entries are large.

## Retained blocks

Use [BOUND](PROOF.md). It suffices to consider $b\le 2d\sqrt{\log d}$ and $d$ sufficiently large. Put
$$
 t=\lceil\sqrt d\log d\rceil,\quad
 Y=\{i\in B:k_i>t\},\quad h=|Y|,\quad L=B\setminus Y,\quad g=d-t-h .
$$
Then $h t(t+1)\le b(b-d-1)$, so $h=O(d/\log d)$ and $g/d\to1$.

The matrix $D_{LL}$ cannot vanish. Indeed the last section of [RANK](RANK.md) uses only $g>0$ and $d-2h+1>h-1$ in this case. The defects would all meet $U=\{i:k_i\ge d-h\}$ and each member of $U$ would have a neighbor outside it adjacent to none of its other members. [SWITCH](SWITCH.md) would then force $d\in\{3,7,57\}$.

Restrict $D_{LL}$ to its nonzero rows and corresponding columns, obtaining the symmetric matrix $P$ on a set $X$ of $w$ indices. Keep the blocks avoiding $Y$, intersect them with $X$ and discard empty intersections. As in [FOUR](FOUR.md), the incidence matrix $G$ (one row per retained block) satisfies $GP=0$. Its column sums $g_j$ lie in $[g,d]$, and each pair of indices is in at most one block. Moreover each column of $P$ has at least $g$ positive and at least $g$ negative entries. For each nonzero coordinate the blocks through that index require distinct coordinates of the opposite sign. Start again at one of those to obtain the other count.

## Many different rows

Partition $X$ by equality of the rows of $P$, without identifying opposite rows. Within any class $C$ the matrix $P$ vanishes, by symmetry and its zero diagonal. Between classes its entries are constant.

Let $F$ be the adjacency matrix of the noncenters, and average its rows over $C$ to get $v_C$. For distinct $i,j\in C$, at most one length-two path joins the two vertices, since $D_{ij}=0$. Diagonal entries of $F^2$ on $C$ are at most $t$. Hence
$$
                 \|v_C\|^2\le1+t/|C| .
$$
Suppose $C,C'$ have a positive mutual entry. Then every cross pair has at least two paths of length one or two, all within the noncenters by BOUND. The fraction of adjacent cross pairs is at most $t/|C'|$. Thus
$$
                  \langle v_C,v_{C'}\rangle\ge2-t/|C'| .
$$
Both classes cannot have size greater than $2t$, by Cauchy–Schwarz. If any class is larger than $2t$, all the positive entries of any of its rows therefore lie in classes of size at most $2t$. If none is larger, all $w\ge 2g$ indices belong to such classes. In either case there are at least
$$
                        M\ge g/(2t)                                    \tag{2}
$$
distinct rows, where $M$ denotes the total number of classes.

## Finding inexpensive coordinates

Write $V=\operatorname{im}P$, of dimension $r$. Every $m$-dimensional subspace of $V$, $m>0$, is supported on at least $2g\sqrt m$ indices. To see this, let $S$ be its joint support, $n=|S|$, and let $G_S$ be the columns of $G$ in $S$. The matrix $R=G_S^\top G_S-\operatorname{diag}(g_j:j\in S)$ has entries zero or one. On the given subspace, identified with a subspace of $\mathbb R^S$, the quadratic form of $R$ is at most $-g$ times the squared norm. Thus $R$ has at least $m$ eigenvalues at most $-g$. Its largest eigenvalue is at least its mean row sum $u\ge0$, and $\operatorname{tr}(R^2)=nu$. Consequently $mg^2\le u(n-u)\le n^2/4$, as claimed.

Choose a row uniformly from the $M$ distinct rows, using one copy of each, and denote it by $Z$. Its transpose belongs to $V$. The random variables $1+Z_j$ are nonnegative integers. Their means $a_j$ satisfy
$$
             \sum_j a_j\le dw/g ,
$$
since every row has $\sum_j g_j Z_j=0$ by $GP=0$ and symmetry, whence $g\sum_j(1+Z_j)\le\sum_j g_j$.

Starting with $V$, consider at each step the subspace on which all coordinates chosen so far vanish. If its dimension is $m>0$, select an index $j_m$ of minimum $a_j$ in its joint support. The preceding support bound yields
$$
             a_{j_m}\le T/\sqrt m,\qquad T=\frac{dw}{2g^2}.
$$
The new coordinate is a nonzero functional on the current subspace, so the dimension drops by one. At the end these $r$ coordinates distinguish all rows. In particular their selection depends only on the distribution and not on the sampled row.

## Counting the encodings

For $s>0$ put $H(s)=(1+s)\log(1+s)-s\log s$. Then
$$
           \log M\le\sum_{m=1}^r H(T/\sqrt m).
$$
For completeness, assign each encoded vector $(1+Z_{j_m})_m$ the probability it would have under independent geometric distributions on the nonnegative integers with means $s_m=T/\sqrt m$. The $M$ probabilities sum to at most one because the encodings are distinct. By the arithmetic-geometric mean inequality their average negative logarithm is at least $\log M$. For coordinate $m$ the contribution to that average is
$\log(1+s_m)+a_{j_m}\log(1+1/s_m)\le H(s_m)$.

The support bound on $V$ gives $r\le w^2/(4g^2)\le T^2$. Since $H$ is increasing, comparison with a decreasing integrable function gives
$$
 \begin{aligned}
   \log M
   &\le\int_0^{T^2} H(T/\sqrt u)\,du\\
   &= T^2\int_0^1 2v H(1/v)\,dv
    = (4\log 2-1) T^2 .
 \end{aligned}
$$
Indeed $2vH(1/v)=2(1+v)\log(1+v)-2v\log v$.

Combining this with (2) yields the finite inequality
$$
              \log\frac{g}{2t}
                     \le (4\log 2-1)\frac{d^2 b^2}{4g^4}.
$$
The left side is $(1/2-o(1))\log d$ and $g/d\to1$, proving (1).
