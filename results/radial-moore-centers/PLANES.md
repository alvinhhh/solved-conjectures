# Excluding rank five in the low-degree defect matrix

For all sufficiently large $d$, without restriction on $4d-3$, the number of noncenters satisfies
$$
                    b\ \ge\ 2\sqrt6\,(d-6d^{2/3}-1).
$$
The proof sharpens [RANK](RANK.md). If the bound fails, the low-degree part of the defect matrix must have rank five. Its nonzero eigenvalues require a large top eigenvalue. We will bound that eigenvalue by showing that most of the rows in a block can be grouped into cancelling triples.

## Reduction

Suppose there is a sequence of counterexamples with $d$ tending to infinity. Use [BOUND](PROOF.md) and [FOUR](FOUR.md). Set $t=\lceil 3d^{2/3}\rceil$, $Y=\{x\in B:k_x>t\}$, $L=B\setminus Y$, $h=|Y|$, and $g=d-t-h$. Then $h t(t+1)\le b(b-d-1)<24d^2$, so $h<3d^{2/3}$, $g/d\to1$, and $b<2\sqrt6\,g<5g$.

If $D_{LL}=0$, the last section of RANK applies verbatim. In fact $g>0$, $d-2h+1>h-1$, and the remaining defects meet $U=\{i:k_i\ge d-h\}$, with a private neighbor outside $U$ for each of its members. The [switching argument](SWITCH.md) would force $d\in\{3,7,57\}$.

As in RANK, take the nonzero rows of $D_{LL}$ and the same columns to form $P$, of order $w$ and rank $r$. Retain the blocks disjoint from $Y$, intersected with this index set, dropping empty intersections. The rows of $P$ indexed by each retained block sum to zero, with zero entries at every pair within the block. Each vertex occurs in at least $g$ and at most $d$ such blocks, and each pair occurs at most once. In particular every nonzero vector in $\operatorname{im}P$ has at least $g$ positive and at least $g$ negative coordinates. Indeed, the blocks through any nonzero coordinate each require a distinct coordinate of the opposite sign, and we can then start at one of those coordinates.

We have
$$
  r g^2\le w^2/4<6g^2,\qquad P\succeq-dI,\qquad
             \operatorname{tr}P=0,\qquad \operatorname{tr}(P^2)\ge2gw
$$
by the incidence and eigenvalue bounds in RANK. If either sign of eigenvalue occurs only once, the proportional-row argument there gives classes of size at least $2g$. Since $w<5g$, there would be just two, forcing a negative eigenvalue of magnitude at least $2g>d$. Thus each sign occurs at least twice and $w\ge4g$. If only two eigenvalues are negative, their magnitudes sum to at most $2d$, giving $\operatorname{tr}(P^2)\le6d^2<8g^2$. Consequently $r=5$, with exactly two positive and three negative eigenvalues, and $w\ge2\sqrt5\,g$.

## The rows in a block

The entries of $P$ belong to $\{0,1,-1\}$. Otherwise $P_{xy}\ge2$ for some $x,y$. In row $y$, the blocks through $x$ require at least $2g$ negative positions, and at least $g$ positive positions occur. A block through $y$ cannot have size two since row $y$ has no opposite. Thus these blocks supply at least $2g$ zero positions, contradicting $w<5g$.

Group the rows into classes up to sign. Their supports have size at most $w-g<4g$ by the blocks through each row index. Two rows in different classes cannot have the same support. Their sum and difference would be nonzero vectors in $\operatorname{im}P$ with disjoint supports of sizes at least $2g$ each.

The rows in any one block span at most two dimensions. Indeed, on the quotient by the kernel of $P$, the images of the corresponding coordinate vectors span a totally isotropic subspace for the induced form of signature $(2,3)$. It projects injectively to the positive summand, and its dimension equals the row span dimension.

Any plane spanned by two independent rows $u,v$ contains at most three row classes. If their supports are disjoint, any row involving both would have support of size at least $4g$. Otherwise, for a third direction $a u+b v$ with $ab\ne0$, one coefficient has absolute value one by a coordinate lying in just one support. On the intersection of the supports the other coefficient must then have absolute value one or two. In the latter case all entries on the intersection have to reverse sign relative to the first term and no coordinate of the second support can be outside the first. This gives the same support as the first row, impossible. Thus both coefficients have absolute value one, and they must cancel everywhere on the intersection. This determines the third direction uniquely. Whenever there are three classes, representatives can therefore be oriented to sum to zero.

Pair off opposite rows within each block as far as possible. All remaining rows partition into zero-sum triples. Indeed a nonempty remainder needs three directions, and their unique linear dependence forces equal multiplicities with the signs of a cancelling triple.

## Classes containing both signs

Call a class mixed if both orientations occur in $P$. Suppose it has size $p=p_++p_-$. Choose one vertex of each sign. At least $(g-p_-)_+$ blocks at the first avoid all its opposites, and at least $(g-p_+)_+$ blocks at the second avoid all its opposites. Here $a_+=\max(a,0)$. The chosen vertex in each of these blocks must belong to a cancelling triple. Its two partners are distinct over all the blocks at a fixed vertex. They are also disjoint between the two chosen vertices. Indeed, a partner row $v$ that worked with both $u$ and $-u$ would require third rows $-u-v$ and $u-v$. The supports of $u,v$ intersect, as shown for any triple above, so one of these rows would have an entry of magnitude two.

All these partners are zero positions in the chosen row outside its class. Counting also its support gives
$$
            w\ge 2g+p+2(2g-p),\qquad p\ge6g-w>d
$$
for sufficiently large $d$, since $6-2\sqrt6>1$.

There is at most one mixed class. Indeed two such classes of sizes $p,q$ cannot be linked by a nonzero entry, since their principal submatrix would have least eigenvalue $-\sqrt{pq}<-d$. For an unlinked pair let $V$ be the matrix with two columns consisting of the sign vectors on those classes, each extended by zero and normalized to have length one. Then $V^\top P V=0$. The columns of $U=(I+P/d)^{1/2}V$ are orthonormal, so
$$
 \frac{2g(p+q)}d
 \ \le\ \frac{\operatorname{tr}(V^\top P^2 V)}d
 =\operatorname{tr}(U^\top P U)\le3d.
$$
The first inequality follows because $P$ applied to a normalized sign vector gives $\sqrt p$ times a representative column, or $\sqrt q$ for the other class. The last bound uses the sum of the positive eigenvalues. This contradicts $p,q>d$ and $g/d\to1$.

Write $\lambda$ for the largest eigenvalue of $P$, and take $p=0$ if there is no mixed class. The same calculation for a single normalized sign vector gives
$$
                         p\le \frac{d\lambda}{2g}.                       \tag{1}
$$

## A bound on a top eigenvector

Take a real $\lambda$-eigenvector $f$ with maximum absolute entry one. Since $f\in\operatorname{im}P$, its entries sum to zero on every cancelling pair and triple. On either, the sum of the absolute values is at most two. The total number of pairs in the block partitions is at most $p_+p_-\le p^2/4$ by pair uniqueness, taking zero pairs if $p=0$. Summing over all block incidences yields
$$
             g\|f\|_1\le \frac23 dw+\frac16 p^2.
$$
At a vertex where $|f_x|=1$, the other vertices of its blocks supply absolute mass at least $g$, all outside the support of row $x$. Therefore
$$
                     \lambda\le\|f\|_1-g
                       \le\frac{2dw}{3g}-g+\frac{d^2\lambda^2}{24g^3}.    \tag{2}
$$

Take a subsequence along which $w/d\to x$ and $\lambda/d\to z$. We have $2\sqrt5\le x\le2\sqrt6$ and $0\le z\le3$. The trace of the square forces $z>2$, since if $z\le2$ the two positive eigenvalues scaled by $d$ have limiting sum at most three and individual limits at most two, giving at most five for the sum of their squares. Together with the negative eigenvalues this would give $2x\le8$. Passing to a further subsequence for the smaller eigenvalue is harmless.

Bounding the smaller positive eigenvalue by $3d-\lambda$ and using (2) gives
$$
 2x\le z^2+(3-z)^2+3,\qquad z-z^2/24\le 2x/3-1 .
$$
As $z-z^2/24$ is increasing up to three and its value at $13/5$ exceeds $4\sqrt6/3-1$, we have $2<z<13/5$. Eliminating $x$ gives $17z^2-72z+72\ge0$. But this convex quadratic is negative at both $2$ and $13/5$. This contradiction proves the bound.
