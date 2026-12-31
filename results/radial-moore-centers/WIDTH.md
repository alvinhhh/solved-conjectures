# A uniform bound from projection constants

Put
$$
                  K=\frac{84}{2+5\sqrt8}=5.20377\ldots.
$$
For all sufficiently large degrees $d$, the number $b$ of noncenters in a radial Moore graph of radius two satisfies
$$
                 b\ \ge\ K(d-6d^{2/3}-1).
$$
In particular $C(d,2)\le d^2+1-K(d-6d^{2/3}-1)$. No assumption on $4d-3$ is needed.

## Reduction to rank five

Suppose the estimate fails along a sequence $d\to\infty$. Use [RANK](RANK.md) and [PLANES](PLANES.md) with $t=\lceil3d^{2/3}\rceil$. We have
$$
 h t(t+1)\le b(b-d-1)<K(K-1)d^2<27d^2,\qquad
 g=d-t-h>d-6d^{2/3}-1,\qquad b<Kg .
$$
Thus $g/d\to1$, and $D_{LL}=0$ is impossible by the last section of RANK. As there, let $P$ be the nonzero part of $D_{LL}$, of order $w\le b$ and rank $r$. In particular $P\succeq-dI$ and $r\le w^2/(4g^2)<7$. The retained incidence matrix $G$ has $GP=0$, with column sums $g_i\in[g,d]$. Any pair of indices occurs together in at most one block, and entries of $P$ within a block vanish. Every nonzero vector in its image has at least $g$ entries of each sign.

Here is the extra rank restriction. For any real orthogonal projection $\Pi$ of rank six in dimension $w$,
$$
                   \sum_{i,j}|\Pi_{ij}|\le \frac{2+5\sqrt8}{7}\, w .       \tag{1}
$$
This is the equal-weight case of the projection constant estimate in [Deręgowska and Lewandowska, (2) and Theorem 2.3](https://arxiv.org/pdf/2206.09454). We include a proof for this case.

Use the Gram representation $\Pi_{ij}=l_i l_j\langle u_i,u_j\rangle$, where $l_i\ge0$, the $u_i$ are unit vectors in $\mathbb R^6$, and $\sum_i l_i^2 u_i u_i^\top=I$. Write $a_{ij}=|\langle u_i,u_j\rangle|$ and $L=\sum_i l_i$, so $L^2\le6w$. Then
$$
 \sum_{i,j}l_i l_j a_{ij}^2\le
 \sum_{i,j}\tfrac12(l_i^2+l_j^2)a_{ij}^2=w,\qquad
 \sum_{i,j}l_i l_j a_{ij}^4\ge L^2/16 .
$$
The latter follows by projecting $\sum_i l_i u_i^{\otimes4}$ onto the tensor in [FIVE](FIVE.md). For $q=1/\sqrt8$, $c=1/(2q(1+q)^2)$, $A=cq^2(1+2q)$ and $B=c(1+2q+3q^2)$,
$$
                    A+By^2-cy^4-y=c(1-y)(y-q)^2(y+1+2q)\ge0
                    \quad(0\le y\le1).
$$
Use this at $y=a_{ij}$ and sum with weights $l_i l_j$. Since $A>c/16$, the bound is at most $(6A+B-6c/16)w$, giving (1).

If $r=6$, take $\Pi$ projecting onto the image of $P$. The matrix $R=G^\top G-\operatorname{diag}(g_i)$ has entries zero or one. Therefore
$$
             6g\le\sum_i g_i\Pi_{ii}
             \le\langle J/2-R,\Pi\rangle_F
             \le\tfrac12\sum_{i,j}|\Pi_{ij}|,
$$
since $G\Pi=0$ and $\mathbf1^\top\Pi\mathbf1\ge0$. This contradicts $w<Kg$.

The argument of RANK excluding a single positive or a single negative eigenvalue still holds, since three proportionality classes would require $w\ge6g$. Now $r\ge4$, so $w\ge4g$. Exactly two negative eigenvalues would give $\operatorname{tr}(P^2)\le6d^2<2gw$. Thus $r=5$ with two positive and three negative eigenvalues. For the largest eigenvalue $\lambda$,
$$
      2\sqrt5\,g\le w,\qquad
      \lambda\le3d,\qquad
      2gw\le\operatorname{tr}(P^2)\le12d^2 .                             \tag{2}
$$

## Simplicity and support

Every negative entry is $-1$. If a row has an entry of size at least two on the positive side, it cannot have an opposite row. At least $2g$ of its entries must then be zero, by counting two other members of every block through its index. A positive entry of value $m$ requires at least $mg$ negatives by the blocks through the index of that entry. With at least $g$ positives this excludes $m\ge3$ since $w<6g$.

Suppose a row contains a two. It has at least $2g$ negatives, between $g$ and $w-4g$ positives, and $w\ge5g$. Since $\sum_j g_j P_{ij}=0$, its positive mass is at least $2g^2/d$. Thus the number of twos in this row is at least
$$
                  T=2g^2/d-(w-4g)\ge(0.795-o(1))d .
$$
By symmetry at least $T$ rows contain a two. Each has squared norm at least $3g+3T$, and every other row has squared norm at least $2g$. Hence
$$
 \operatorname{tr}(P^2)\ge 2gw+T(g+3T)
       \ge (10+0.795(1+3\cdot0.795)-o(1))d^2>12d^2 ,
$$
a contradiction. Consequently $P$ has entries $0,\pm1$.

Group rows into classes up to sign, writing $p$ for a class size and $s$ for its row support size. As in FIVE the normalized sign vector of this class gives
$$
                               ps\le d\lambda .                          \tag{3}
$$
In fact $s<4g$. Otherwise fix an index of the class. If $m$ blocks through it have size two, there are at least $2g-m$ other zero positions, so $p\ge m\ge2g+s-w>(6-K)g$. Then $ps\ge4(6-K)g^2>3d^2$ for large $d$, contrary to (3).

## At most two mixed classes

The block decomposition in PLANES applies. Its geometric proof uses only simplicity, the sign counts, signature $(2,3)$ and support sizes less than $4g$. Each block partitions into opposite pairs and cancelling triples. For a mixed class, one in which both orientations occur, retain the actual support size in the triple partner count of PLANES. This gives
$$
                    w\ge s+p+2(2g-p),\qquad
                    p\ge s+4g-w\ge6g-w .                                \tag{4}
$$
Call two classes linked if their mutual entries are nonzero. Every two mixed classes of sizes $p,p'$ are linked. Otherwise the two orthonormal vectors of PLANES give $2g(p+p')\le3d^2$, whereas $2g(p+p')\ge4(6-K)g^2>3d^2$. For linked classes their principal submatrix gives $pp'\le d^2$.

Suppose there were three mixed classes $I,J,H$. Fix a row in $H$. At representatives of the two orientations in $J$ the row has opposite signs. The blocks through the first representative give at least $g$ entries of one sign, and the blocks through the other at least $g$ of the other sign. All these entries are outside $I$, because $I$ and $J$ are linked. The row is also nonzero on all of $I$, so $s_H\ge 2g+p_I$. By (4), $p_H\ge 2(6-K)g$. Thus
$$
                  p_H s_H\ge 2(6-K)(8-K)g^2>3d^2 ,
$$
contrary to (3).

## Bounding the largest eigenvalue

Pass to a subsequence on which $w/d\to x$, $\lambda/d\to z$, and the number of mixed classes is constant. By (2) and the last argument of PLANES,
$$
       2\sqrt5\le x\le K,\qquad 2<z\le3,\qquad x\le z^2-3z+6 .
$$
Let $f$ be a real $\lambda$-eigenvector with $\|f\|_\infty=1$. On each mixed class $|f|$ has a constant value $a$. By (3), (4) and $\lambda a\le s$,
$$
                    a\le\min\{1,d/p,(w-4g+p)/\lambda\}.
$$
As in FIVE, count the excess above $2/3$ per incidence in the pairs of the block partitions. The triples have no positive excess. The result is
$$
          g(\lambda+g)\le g\|f\|_1
          \le 2dw/3+\sum_{\rm mixed}\tfrac12 p^2(a-2/3)_+ .              \tag{5}
$$
Each summand is at most $d^2/6$ by $a\le1$ for $p\le d$ and $a\le d/p$ for $p\ge d$.

If there is at most one mixed class and $x\le5$, (5) gives $z\le2x/3-5/6$, impossible by the last quadratic in FIVE. If there are two mixed classes, (4) and $pp'\le d^2$ give $x\ge5$. It remains to consider $5\le x\le K<5.205$. On this interval
$$
                 z-2x/3+1\ge (3+\sqrt{4x-15})/2-2x/3+1>0.236 .
$$
The function on the right decreases and the strict inequality holds even at $5.205$. By (5), two mixed classes are therefore necessary.

Take the two sizes with $p\ge p'$, and pass to limits $P_1=\lim p/d$, $P_2=\lim p'/d$, $a_i=\lim |f|$ on the respective classes. Then $P_2\le1$ and $P_1P_2\le1$. We require
$$
           z-2x/3+1\le\sum_{i=1}^2\tfrac12 P_i^2(a_i-2/3)_+ ,
           \qquad a_i\le\min\{1/P_i,(x-4+P_i)/z\}.
$$
For $5\le x\le5.1$, $z>2.61$ and $P_2\ge0.9$, hence $P_1\le10/9$. Both $a_i<0.85$ and $P_1^2+P_2^2\le(10/9)^2+1$. The sum is less than $0.206$.

For $5.1\le x\le K$, $z>2.66$. The second summand is at most $\tfrac12(2.205/2.66-2/3)<0.082$. If $P_1\le1.15$, the first is at most $\tfrac12(1.15)^2(2.355/2.66-2/3)<0.146$. Otherwise it is bounded by $(P_1/2-P_1^2/3)_+$, decreasing until it reaches zero, and at most $0.135$. In all cases the sum is less than $0.236$, which proves the claim.
