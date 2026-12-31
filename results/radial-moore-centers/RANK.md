# A uniform bound beyond four times the degree

For the graphs of [BOUND](PROOF.md), if $d\ge64\,000$ then
$$
              b\ge 2\sqrt5\,(d-5d^{2/3}-1).
$$
The leading coefficient $2\sqrt5$ holds without an arithmetic condition on $d$. Two ingredients are a lower bound on the least eigenvalue of the defect matrix and a way of [removing all defects](SWITCH.md) when they meet a small set of vertices.

## A rank of at least five

Suppose the inequality fails. Use $t=\lceil3d^{2/3}\rceil$, $Y=\{x\in B:k_x>t\}$, $L=B\setminus Y$, $h=|Y|$ and $g=d-t-h$ as in [FOUR](FOUR.md). This time
$$
        h t(t+1)\le b(b-d-1)<(20-2\sqrt5)d^2,
        \qquad h<2d^{2/3}.
$$
Consequently $g\ge d-5d^{2/3}-1>(\sqrt3/2)d$ and $b<2\sqrt5 g$.

Suppose $D_{LL}$ is nonzero. As in FOUR, restrict to its nonzero rows and corresponding columns to form $P$ of size $w$. Discard the blocks meeting $Y$. The count giving at least $g$ retained blocks per row, the two sign counts, and the trace argument up to $u(w-u)$ in FOUR did not use $b<4g$. In full, the retained block incidence annihilates $P$, each column has at least $g$ entries of each sign and the off-diagonal incidence Gram matrix has at least $\operatorname{rank}P$ eigenvalues at most $-g$. Its largest eigenvalue is at least its mean row sum $u$, and its squared Frobenius norm is $wu$. Thus with $r=\operatorname{rank}P$,
$$
                    r g^2\le u(w-u)\le w^2/4<5g^2 .
$$

On the other hand all eigenvalues of $P$ are at least $-(d-3/4)$. This follows for $D$ by $D\mathbf1=0$ and
$$
                 D=(A+I/2)^2-(d-3/4)I
                   \quad\text{on }\mathbf1^\perp ,
$$
and then for its principal submatrix by the quadratic form estimate.

Both signs occur among the nonzero eigenvalues since $P$ has trace zero. If either sign occurs only once, two nonzero isotropic vectors orthogonal for the induced form on the quotient by the kernel must be proportional. Indeed a totally isotropic subspace projects injectively onto each of the two definite coordinate spaces. The proportional-row argument of FOUR now gives at least $2g$ vertices per class. Since $w<2\sqrt5g$, there are exactly two classes. Within each class entries vanish, so the off-diagonal rectangle has rank one and all its entries are nonzero integers. Its single singular value is its Frobenius norm and is at least $2g$. The corresponding negative eigenvalue of $P$ violates the lower bound.

The only remaining case has two positive and two negative eigenvalues. Their negative magnitudes are less than $d$ each, hence the positive eigenvalues sum to less than $2d$. This gives $\operatorname{tr}(P^2)<6d^2$. But $r=4$ forces $w\ge4g$, and by the sign counts and integrality,
$$
                      \operatorname{tr}(P^2)\ge 2gw\ge8g^2>6d^2.
$$
This contradiction proves $D_{LL}=0$.

## Removing the remaining defects

As at the end of FOUR, $U=\{x\in B:k_x\ge d-h\}\subseteq Y$ meets every nonzero entry of $D$. Indeed the rows in $L$ have at most $h$ negative partners and therefore only partners in $U$ by (3) of BOUND. The same reasoning then applies to $Y\setminus U$.

Every $i\in U$ has at least $d-2h+1$ neighbors in $L$. For each other point in $U$ at most one such neighbor is shared, since two would have positive mutual defect. As $d-2h+1>h-1$, we obtain a vertex in $L$ adjacent to $i$ and to no other point of $U$. By [SWITCH](SWITCH.md) this forces $d\in\{3,7,57\}$, a contradiction.
