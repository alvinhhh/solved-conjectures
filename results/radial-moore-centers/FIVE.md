# Five times the degree

For every sufficiently large degree $d$, a radial Moore graph of radius two has at least
$$
                           5d-36d^{2/3}-6
$$
noncenters. Equivalently $C(d,2)\le d^2-5d+36d^{2/3}+7$. This estimate is uniform in $d$. When $4d-3$ is nonsquare, [PROJECTION](PROJECTION.md) gives a stronger order of growth.

The proof combines a fourth moment for the rows of an orthogonal projection with a sharper estimate for the cancelling pairs of [PLANES](PLANES.md).

## The possible ranks

Suppose the bound fails along a sequence of degrees tending to infinity. Keep the notation and reduction of PLANES, with $t=\lceil3d^{2/3}\rceil$. We now have $h t(t+1)<25d^2$, still giving $h<3d^{2/3}$. Thus
$$
     g=d-t-h>d-6d^{2/3}-1,\qquad
     w\le b<6g-d<5g,\qquad g/d\to1.
$$
As before, the case $D_{LL}=0$ is impossible by [SWITCH](SWITCH.md). For the nonzero part $P$ of $D_{LL}$ we have $r=\operatorname{rank}P\le w^2/(4g^2)<25/4$. The proof in PLANES excluding either sign of multiplicity one uses only $w<5g$ and $g/d\to1$. Therefore $r\ge4$ and $w\ge4g$. Two negative eigenvalues are impossible since they give $\operatorname{tr}(P^2)\le6d^2<8g^2$. It remains to exclude rank six and rank five.

## A fourth moment excludes rank six

Assume $r=6$. Let $G$ be the retained block incidence matrix on the $w$ indices, with blocks indexing rows, and let $g_i\in[g,d]$ be the number of blocks containing index $i$. The matrix
$$
 R=G^\top G-\operatorname{diag}(g_i)
$$
has entries zero or one. Take a $w$ by $r$ matrix $U$ with orthonormal columns spanning the image of $P$, and put $\Pi=UU^\top$, $Z=g\Pi$, $S=J/2-R$. Since $GU=0$,
$$
     RU=-\operatorname{diag}(g_i)U,\qquad
     \langle S,Z\rangle_F=\tfrac g2\|\mathbf1^\top U\|^2+
                         g\sum_i g_i\Pi_{ii}\ge rg^2 .
$$
In particular
$$
                   \|S-Z\|_F^2\le w^2/4-rg^2\le g^2/4.                 \tag{1}
$$
We also have $\sum_i g_i U_{i,*}=0$ by summing the rows of $GU=0$. Hence
$\|\mathbf1^\top U\|\le(d-g)\sqrt w/d$, by applying $U^\top$ to the vector with entries $1-g_i/d$. Each row of $SU$ has norm at most $\sqrt w/2$, so
$$
       g\|U_{i,*}\|\le \sqrt w/2+\tfrac12\|\mathbf1^\top U\|.
$$
This gives $Z_{ii}\le(1+o(1))w/(4g)\le5/4+o(1)$. By positive semidefiniteness the same bound holds for all $|Z_{ij}|$. Since every $|S_{ij}|=1/2$, (1) now yields
$$
       \sum_{i,j}(Z_{ij}^2-1/4)^2
             \le (7/4+o(1))^2\|Z-S\|_F^2
             \le (49/64+o(1))g^2 .                                   \tag{2}
$$

On the other hand, for vectors $v_i$ with Gram matrix $Z$ in $\mathbb R^r$,
$$
 \sum_{i,j} Z_{ij}^4
 =\left\|\sum_i v_i^{\otimes4}\right\|^2
 \ge\frac{3}{r(r+2)}\left(\sum_i Z_{ii}^2\right)^2 .
$$
Indeed the tensor with entries
$\delta_{ab}\delta_{cd}+\delta_{ac}\delta_{bd}+\delta_{ad}\delta_{bc}$
has squared norm $3r(r+2)$ and inner product $3\sum_i\|v_i\|^4$ with the tensor sum. Apply Cauchy–Schwarz. Using $\operatorname{tr}Z=rg$, $\|Z\|_F^2=rg^2$ and $24g^2\le w^2<25g^2$ gives
$$
 \begin{aligned}
   \sum_{i,j}(Z_{ij}^2-1/4)^2
   &\ge \frac{3r^3g^4}{(r+2)w^2}-\frac{rg^2}2+\frac{w^2}{16}\\
   &\ge \left(\frac{81}{25}-3+\frac{24}{16}\right)g^2 ,
 \end{aligned}
$$
contradicting (2).

## A sharper estimate at rank five

Here $P$ has two positive and three negative eigenvalues. The block decomposition in PLANES requires only this signature, $w<5g$, the sign counts, the bound $P\succeq-dI$ and the retained block properties. In particular the entries are $0,\pm1$ and each retained block partitions into opposite pairs and cancelling triples. Every class containing both signs has size $p\ge6g-w>d$. The proof of uniqueness of such a class in PLANES therefore applies unchanged.

Let $\lambda$ be the largest eigenvalue of $P$, and $f$ a corresponding real eigenvector with maximum absolute entry one. Suppose a mixed class exists. On it $|f|$ is constant, say $a$, since its rows agree up to sign. Let $s$ be the support size of one such row. The normalized sign vector $v$ of the class has $v^\top P v=0$ and $v^\top P^2 v=ps$. Thus $(I+P/d)^{1/2}v$ is a unit vector with Rayleigh quotient $ps/d$ for $P$, giving
$$
                     \lambda a\le s,\qquad ps\le d\lambda,
                  \quad\text{hence}\quad a\le d/p .
$$

Every cancelling triple contributes at most two to the sum of absolute values. A pair contributes $2a$, an excess of $2a-4/3$ over a baseline of $2/3$ per incidence. There are at most $p^2/4$ such pairs. Their total excess is therefore at most
$$
         \frac{p^2}{2}(d/p-2/3)_+\le d^2/6,
$$
since $dp/2-p^2/3$ decreases for $p\ge d$. With no mixed class the excess is zero. The eigenvector estimate in PLANES now gives
$$
             \lambda\le \|f\|_1-g\le \frac{2dw}{3g}-g+\frac{d^2}{6g}.
$$
Taking limits along a subsequence as in PLANES, $x=\lim w/d$ and $z=\lim\lambda/d$ satisfy
$$
 2\sqrt5\le x\le5,\qquad
 2<z\le 2x/3-5/6\le5/2,\qquad
 x\le z^2-3z+6 .
$$
The last inequality follows by bounding the sum of squared eigenvalues, exactly as in PLANES. Together these imply $4z^2-18z+19\ge0$. The quadratic is convex and equals $-1$ at both $2$ and $5/2$. This excludes the last rank and proves the uniform bound.
