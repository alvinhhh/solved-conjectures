# The lattice of tight profiles

We continue from [the real optimum](PROOF.md). The box $\mathcal B$ has integral endpoints, the losing origin is tight and every integer profile has score at most zero or at least one. The primitive integer vector $N=dw$ gives the scores multiplied by $d>1$. The matrix $M$ has tight winners as rows, $|\det M|=d$, $Mw=\mathbf1$. Write $C_i$ for its inverse columns and $c$ for a strictly positive objective with $c\cdot C_i>0$.

## Residues

The tetrahedron with vertices $0,M_1,M_2,M_3$ has no other lattice points. Indeed its base triangle was triangulated using every lattice point and intermediate scores are impossible. The residue classification below is a form of [White's width-one theorem for empty lattice tetrahedra](https://doi.org/10.4153/CJM-1964-040-2). We include an argument to keep track of the precise residues, including those for composite denominators.

The map $X\mapsto N\cdot X\bmod d$ is surjective with kernel the row lattice of $M$. Each map $X\mapsto C_i\cdot X\bmod1$ on lattice points vanishes on this kernel, so
$$
 C_i\equiv a_i w\pmod{\mathbb Z^3}
$$
for residues $a_i$ modulo $d$. Given $1\le t<d$ put $f_i(t)=\{ta_i/d\}$. Take an integer point of $N$-score $t$ and reduce its coefficients in the row basis modulo one. This shows that $\sum f_i(t)M_i$ is integral with score congruent to $t/d$ modulo one. Its score cannot be $t/d$, since it would then belong to the tetrahedron. Hence $\sum f_i(t)\ge1+t/d$. Adding this inequality and its version for $d-t$, the left side is at most three, and the right side equals three. Thus each $a_i$ is a unit and $\sum f_i(t)=1+t/d$.

Adjoin $a_4=-1$ so the four fractional parts sum to two for every nonzero $t$ modulo $d$. Let $A_i$ here denote the inverse of $a_i$ modulo $d$. Multiplying by $z^t$ and summing $0\le t<d$ at a nontrivial $d$-th root of unity gives
$$
 \sum_{i=1}^4\frac1{1-z^{A_i}}=2.
$$
Indeed for each $i$ substitute $j=ta_i\bmod d$ and use $\sum_{j=0}^{d-1}(j/d)u^j=-1/(1-u)$ at $u=z^{A_i}$. Clearing denominators with $S=\sum_i A_i$ gives
$$
 2-\sum_i z^{A_i}+\sum_i z^{S-A_i}-2z^S=0 .
$$
This also holds at $z=1$. Reducing powers modulo $d$ gives a polynomial of degree less than $d$ vanishing at all $d$-th roots. Its constant coefficient forces $S\equiv0\pmod d$, since no $A_i$ vanishes. The multiset of inverse residues is therefore invariant under negation. So too is the multiset of residues. One of the first three is $1$, and the others are opposites. This also holds for $d=2$, when all three are one.

## A sign test

For $w\cdot h=t/d$ and $\|h\|_\infty<1$ we have
$$
 f_i(t)-1<C_i\cdot h<f_i(t). \tag{1}
$$
Indeed $Y=\sum_i(1-f_i(t))M_i$ is integral of score $2-t/d$. The row coefficients of $Y+h$ sum to two. If any coefficient is integral, the fractional parts sum to zero or one. Subtracting an integral combination of the rows of total coefficient one then lands in the triangle. In the case of three integral coefficients, keep one coefficient equal to one and the other two zero. Removing $h$ gives an integral point of forbidden score $1-t/d$ in the box by its integral endpoints.

At $h=(t/d)c/(w\cdot c)$ we are in the open cube because $w_i\ge1$, and the coefficients of $Y+h$ are positive. If any exceeded one, the fractional parts would sum to one, giving the same contradiction. Thus the coefficients are between zero and one here and cannot cross an integer on the convex slice. This proves (1).

For $g\in\mathbb Z^3$ set
$$
 H=\sum_i g_i C_i,\qquad
 F_g(t)=\sum_{g_i>0}g_i f_i(t)+\sum_{g_i<0}|g_i|(1-f_i(t)).
$$
Then $H\cdot h<F_g(t)$ for nonzero $g$. **If $H$ is integral and $F_g(t)=1$ for some $t$, all its entries have the same weak sign.** Otherwise choose the coordinate $j$ of smaller weight in a pair $j,k$ of opposite signs. Negate $H,g$ and replace $t$ by $d-t$ if needed to get $H_j>0$. Set $h_j=1$, $h_k=(t/d-w_j)/w_k$, and the other coordinate to zero. Then $-1<h_k<0$ and $H\cdot h>1$, contradicting the bound by continuity from the interior of the slice.

The same argument applies to $C_i$ alone, choosing $t$ with $f_i(t)=1/d$ and using that nonzero entries have magnitude at least $1/d$. If the smaller weight carries a negative entry, use $-C_i$ at $d-t$ instead. As $C_i\cdot c>0$, all $C_i$ are nonnegative.

## A unimodular basis and three forbidden profiles

Now write $A=(1,a,d-a)$ for the least positive representatives of the three residues after reordering, where $1\le a<d$. We may also permute this triple and the corresponding rows. Set
$$
 R=\frac1d\sum_i A_iM_i,\qquad Q_i=R-M_i.
$$
These $Q_i$ are integral of score $1/d$. The transformation taking the rows $M_i$ to the rows $Q_i$ has eigenvalues $1/d,-1,-1$, hence determinant $1/d$. Thus the $Q_i$ form a lattice basis. We have $R=\sum_i A_i Q_i$, the rows of $M$ have coordinates $A-e_i$ in this basis, and the inverse columns of $Q$ are $K_i=A_iw-C_i\ge0$. A profile with basis coordinates $x$ has score $\sum_i x_i/d$.

The three points
$$
 P_i=\sum_j(A_j-1)Q_j+Q_i
$$
have score $(d-1)/d$ and are excluded. For distinct indices $P_i+Q_j=M_k$. Also $P_i=R'-M_i$ with $R'=\sum_j (1-A_j/d)M_j$.

**Each physical axis excludes exactly one of the three $P_i$.** Fix an axis and denote the corresponding three entries of $M$ in increasing order by $x\le y\le z$. Write the coefficients of $R'$ in this order as $u,v,r$ and $s=(d-1)/d$. Each coefficient lies in $(0,s]$ and their sum is $1+s$. Thus the middle value
$$
 ux+(v-1)y+rz\le (s-r)y+rz\le sz\le\max(0,z)
$$
and similarly it is at least $sx\ge\min(0,x)$. The spread of the three values is $z-x$, at most the width of the interval. This rules out two opposite violations. The three excluded points and three axes now force a bijection.

Permute the physical axes accordingly and orient each axis so that $P_i$ exceeds the upper endpoint in coordinate $i$. In these signed coordinates $Q_j$ has strictly negative entry in coordinate $i$ for every $j\ne i$, since $P_i+Q_j=M_k$. Its diagonal entry $Q_{ii}$ is strictly positive by the formula for $P_i$ and $0\in\mathcal B$. Thus the unimodular matrix $Q$ has positive diagonal and strictly negative off-diagonal after the indicated signed permutation. The weight inequalities $K_i\ge0$ and $C_i\ge0$ always refer to **original**, unsigned voter coordinates.

This leaves the [denominator two case](HALF.md), the [case with residues $(-1,1,1)$](UNIT.md) for $d\ge3$, and the [two-parent case](FAREY.md) when $a,d-a\ge2$.
