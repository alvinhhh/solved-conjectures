# A logarithmic factor for all degrees

For radial Moore graphs of radius two with $d\to\infty$, the number of noncenters satisfies
$$
                      b\ge (5/32-o(1))\,d\log_2 d .                       \tag{1}
$$
No restriction on the discriminant is needed. We combine the row count in [ENTROPY](ENTROPY.md) and the greedy selection in [BASES](BASES.md) with a bound on the diagonal of a projection. Logarithms without a subscript are natural.

## The two incidence matrices

Set $c=5/(32\log 2)$. It suffices to work with $b\le c d\log d$. Repeat the reduction of ENTROPY with
$$
 t=\lceil d^{2/3}\log d\rceil,\qquad h\le b(b-d-1)/(t(t+1))=O(d^{2/3}),
 \qquad g=d-t-h.
$$
The reduction uses only $g>0$ and $d-2h+1>h-1$ to exclude $D_{LL}=0$, and the neighborhood count works with this $t$. Thus we have a nonzero symmetric matrix $P$ on $w\le b$ indices with $M\ge g/(2t)$ distinct rows, annihilated by the retained block matrix $G$. Put $V=\operatorname{im}P$. We have
$$
        (1/3-o(1))\log_2 d\le\log_2 M,\qquad
        \dim V\le w^2/(4g^2)=O(\log^2 d).                                \tag{2}
$$

For the **full** incidence matrix $G_0$ from centers to noncenters, the matrix $dI+J-G_0^\top G_0$ is positive semidefinite. Indeed, with $F$ the adjacency matrix on the noncenters, it equals $F^2+F+I-D_{BB}$ by [BOUND](PROOF.md). On the kernel of $D_{BB}$ its form is therefore nonnegative. On the image of $D_{BB}$ it acts as $dI$ because $G_0 D_{BB}=0$ and $JD_{BB}=0$. These orthogonal spaces exhaust all directions.

Restricting to the indices of $P$ and deleting incidence rows only increases the restricted form. Thus $N=dI+J-G^\top G\succeq0$. Put $V_0=V\cap\mathbf1^\perp$, $r=\dim V_0$ and let $\Pi$ project orthogonally onto $V_0$, with $p_i=\Pi_{ii}$. Since $N$ acts as $dI$ on $V_0$, we have $N\succeq d\Pi$. Off-diagonal entries of $N$ are at most one, and diagonal entries are at most $1+t+h$. For a unit vector $f\in V_0$, fixed $\epsilon>0$, and $S=\{i:f_i\ge(1+\epsilon)/\sqrt d\}$, this gives
$$
  (1+\epsilon)^2 |S|^2\le d\langle f,\mathbf1_S\rangle^2
                  \le\mathbf1_S^\top N\mathbf1_S\le |S|^2+(t+h)|S|.
$$
In particular $|S|=O_\epsilon(d^{2/3}\log d)$. Also, $p_i\le w/g^2$. Indeed, for the off-diagonal part $R$ of $G^\top G$, row $i$ of $R\Pi$ equals $-g_i$ times row $i$ of $\Pi$, whose squared norm is $p_i$. Projection does not increase the norm of row $i$ of $R$, which has at most $w$ ones.

## Spherical caps

Fix $\rho>16/15$. We show that
$$
               \#\{i:p_i\ge\rho/d\}\le d^{1-\delta}                     \tag{3}
$$
for some $\delta>0$ depending on $\rho$ and all sufficiently large $d$. We may suppose $r\ge3$, since rank at most three of $V$ would imply the contradiction $M\le(2+w/g)^3$ in (2). For this last assertion choose three or fewer distinguishing coordinates. Entries are at least $-1$ and at most $w/g$ by the blocks through an entry of positive value $m$, which require at least $mg$ negative positions.

Let $y=rd/w$ and $a=\max(\rho,y)$. Choose $\epsilon,\eta>0$ sufficiently small and put $L=(1+\epsilon)^2/(1-\eta)$. We can ensure
$$
           L<\rho,\qquad
           \frac{c\rho}{2}\log\!\left(\frac{1}{1-L/\rho}\right)<1/3 .    \tag{4}
$$
Indeed at $L=1$, $\rho=16/15$ the expression is $1/3$, and the function $u\mapsto u\log(1/(1-L/u))$ is strictly decreasing for $u>L$ by differentiation.

Choose $f$ uniformly on the unit sphere of $V_0$. Whenever $p_i\ge(1-\eta)a/d$, the probability that $i\in S$ is at least
$$
          \frac{1}{16r}(1-L/a)^{(r-1)/2}.                               \tag{5}
$$
In fact $f_i/\sqrt{p_i}$ has the law of the first coordinate of a unit vector uniform on the sphere in $\mathbb R^r$. Its density on $(-1,1)$ is proportional to $(1-u^2)^{(r-3)/2}$ by spherical slicing, with normalizer at least $1/2$. Integrate from $v=\sqrt{L/a}$ to $v+(1-v)/r$. On this interval $1-u^2\ge(1-v^2)(1-1/r)$ and $(1-1/r)^{(r-3)/2}\ge1/2$. This gives (5).

Since $r=yw/d\le ca\log d$, the decrease in (4) and $r=O(\log^2 d)$ imply that (5) is at least $d^{-1/3+2\delta}$ for some fixed $\delta>0$. The expectation bound on $|S|$ shows that at most $d^{1-\delta}$ indices have $p_i\ge(1-\eta)a/d$. If $y\ge\rho$, then
$$
            r=\sum_i p_i\le(1-\eta)wy/d+d^{1-\delta}w/g^2
                           =(1-\eta)r+o(1),
$$
impossible. Therefore $a=\rho$, proving (3).

## Selecting the coordinates

As in ENTROPY, take $Z$ uniform on distinct rows and $a_j=\mathbb E(1+Z_j)$, so $\sum_j a_j\le wd/g$. Set
$$
                 c_j=(1+a_j)\log_2(1+a_j)-a_j\log_2 a_j
$$
with $0\log_2 0=0$. These costs satisfy $\max c_j=O(\log\log d)$ by $a_j\le 1+w/g$ and $c_j\le\log_2(1+a_j)+\log_2 e$. Also $c_j\le1+a_j$ by the tangent line at one.

Greedily select a basis $I$ of coordinate functionals on $V$ in order of increasing $c_j$. For $S_s=\{j:c_j>s\}$ the number $|I\cap S_s|$ equals the dimension of the vectors in $V$ supported on $S_s$, as in BASES. Intersecting these vectors with $V_0$ loses at most one dimension. The remaining dimension is at most $\sum_{j\in S_s}p_j$ by extending an orthonormal basis of that intersection to one of $V_0$. Integrating for $0\le s\le\max c_j$ gives
$$
 \begin{aligned}
     \log_2 M\le\sum_{j\in I}c_j
        &\le\max c_j+\sum_j c_j p_j\\
        &\le o(\log d)+\frac{\rho}{d}\sum_j c_j
          \le o(\log d)+(2+o(1))\rho w/d .
 \end{aligned}
$$
The first inequality is the geometric distribution argument in ENTROPY, using the actual means $a_j$ (a point mass at zero for a zero mean). For the exceptional indices in (3) we used $d^{1-\delta}(w/g^2)\max c_j=o(1)$.

It follows from (2) that $b\ge w\ge(1/(6\rho)-o(1))d\log_2 d$. Letting $\rho$ decrease to $16/15$ proves (1).
