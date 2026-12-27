# Least integer weights when the residues are minus one, one, one

**Theorem.** Under the hypotheses of the [lattice reduction](LATTICE.md), suppose $d=D+1\ge3$ and the residues of the inverse columns can be ordered as $(-1,1,1)$ modulo $d$. Then the full game has a coordinatewise least type-preserving integer weight vector, with forced quota. This covers every denominator $3,4,6$, since their units are just $\pm1$ and the residue classification applies.

Work in the unimodular basis $Q$ with $A=(D,1,1)$ and write a profile as $(x,y,z)$ in this basis. These are not the physical box coordinates. Its score is $T/d$, $T=x+y+z$. The three tight winners in this basis are
$$
 (D-1,1,1),\quad(D,0,1),\quad(D,1,0).
$$
The excluded profiles $P_i$ are $(D,0,0),(D-1,1,0),(D-1,0,1)$.

Write $K_1=Dw-C_1$, $K_2=w-C_2$, $K_3=w-C_3$ for the integer functionals giving $x,y,z$. By the sign test applied to $C_2-C_3$, we may permute the last two indices to arrange $K_2\le K_3$. These and all other comparisons of weights are in original physical coordinates.

## Box inequalities

Permute and sign the physical axes as in the lattice reduction, dividing each by the positive diagonal entry in that axis. The box is then given by three intervals $[L_i,U_i]$ for the forms
$$
 X=x-by-cz,\qquad Y=y-ex-fz,\qquad Z=z-gx-hy
$$
with all six constants strictly positive. The signs used before division are all the same. In fact the signed integer matrix of rows $Q_i$ has positive diagonal and strictly negative off-diagonal. Its inverse has every off-diagonal cofactor strictly positive before division by the determinant. As the original inverse has nonnegative entries, the three axis signs must all equal the sign of this determinant. In particular each $K_i$ is strictly positive off its diagonal position.

The lattice point $(1,0,0)$ of score $1/d$ has its second and third forms between those of the origin and the corresponding tight winners $(D,0,1),(D,1,0)$. Thus $U_1<1$. Using the tight winners and the other two excluded profiles gives
$$
 b,c>D-1,\qquad U_2<1-e(D-1),\qquad U_3<1-g(D-1). \tag{1}
$$
In particular throughout the box
$$
 x<1+by+cz,\quad y-1<e(x-D+1)+fz,\quad z-1<g(x-D+1)+hy. \tag{2}
$$
For clarity, $U_2,U_3$ exclude the indicated profiles in their assigned directions by the axis bijection in the lattice reduction.

On the third physical axis the entries of the functionals satisfy $K_1=bK_2+cK_3$, $K_2=eK_1+fK_3$. On the second they satisfy $K_1=bK_2+cK_3$, $K_3=gK_1+hK_2$. In particular $eb<1$ on the third axis since $K_3\ge K_2>0$ there. On the second axis $gc\le1$ since $K_3>0$ and $K_2\ge0$ there. Thus $g<1/(D-1)$.

On the third axis $K_1\ge(b+c)K_2>DK_2$. Hence $K_1\ge DK_2$ everywhere by the sign test for $D C_2-C_1$ (the $d$ signed residues are all $1$). In particular $e<1/D$ on using $K_2=eK_1+fK_3$ there.

## A first candidate and all of its failures

Consider $B_0=K_2+K_3=w+C_1$, with score $y+z$.

**Every loser has $y+z\le0$.** Otherwise $x<0$ and (2) forces $y,z\ge1$. On the forbidden plane $T=1$ consider $(1-u-v,u,v)$, $1\le u\le y$, $1\le v\le z$ integral. Choose a pair minimizing $u+v$ subject to the two upper bounds $Y\le U_2$, $Z\le U_3$. Such a pair exists by starting at $(y,z)$, since increasing $x$ decreases both forms. Its first form is between the loser's and zero. If $v=1$, then $Y\ge1+e-f$ is above the value at $(D-1,1,1)$. If $v>1$, decrementing $v$ decreases $Z$ and so must violate the upper bound on $Y$. This means $Y>U_2-(f-e)\ge L_2$, since the second interval has width at least $1+f$ by the last two tight winners. The analogous argument decrementing $u$ gives $Z\ge L_3$. This forbidden point in the box proves the assertion.

Every integer solution of the three tight inequalities dominates at least one of $B_0$ and $F_0=w+D C_3=K_1+K_2+(1-D)K_3$. Indeed writing $s_i=1+k_i$ for the tight scores, $k_1\equiv1+k_2+k_3\pmod d$, so either $k_1\ge1$ or $k_2+k_3\ge D$, and $C_2\ge C_3$. Their difference $F_0-B_0=K_1-DK_3$ has one sign by the sign test. If $B_0\le F_0$ and $B_0$ works we are done.

In all remaining cases **$c<D$**. If $F_0\le B_0$, use $K_1=bK_2+cK_3\le DK_3$ on the third axis. Otherwise $K_1\ge DK_3$ gives $g\le1/D$ on the second axis. A bad winner for $B_0$ has $x\ge D+1$ and $y+z\le0$, with one of $y,z$ positive by (2). On the third axis $K_1\le D(K_2+K_3)$, since the difference is $dC_1$, so $c\le D+(D-b)K_2/K_3<D+1$.

In the case $B_0\le F_0$ with a bad winner, denote the positive coordinate among $y,z$ by $v$, the coefficient of that coordinate in $x-X$ by $r$, the other coefficient by $s$, and the coefficients analogous to $e,f$ by $i,j$. Thus $i\le1/D$, $ir\le1$. We have $x\ge Dv$ by (2) and $x<1+(r-s)v$. Since $x\ge D+1$ and $s>D-1$, this implies $r>D$ (for $v\ge2$ use $r>s+D-1/v$). On the physical axis of the other coordinate the identities $K_1=rK_v+sK_{\rm other}$, $K_v=iK_1+jK_{\rm other}$ and $K_1\le D(K_v+K_{\rm other})$ give
$$
 iD(r-s)+j(r-D)\le D-s.
$$
Indeed substitute the second identity in the first and clear the ratio, or multiply the last inequality by $1-ir$ and use $(1-ir)K_1=(s+rj)K_{\rm other}$. Here the other component on that axis must be positive, since otherwise $K_1=rK_v>D K_v$ contradicts the last inequality. Hence $s<D$ and $i(r-s)<1/D$. From (2),
$$
 v<1+i(x-D+1)<1+i((r-s)v+2-D)\le1+v/D.
$$
So $v=1$ and $r-s>D$. If $v=z$, then $c-b>D$ contradicts $c<D+1$ above. Consequently $v=y$, $s=c<D$ as claimed.

When $c<D$ holds from the outset, a bad winner with $z>0$ would have $x>(D-1)z$ by $g<1/(D-1)$ and (2), contradicting $x<1+(c-b)z<1+z$. The same calculation for $v=y$ applies since $e<1/D$. Thus every bad winner has the form
$$
 (x,1,-k),\qquad k\ge1,\quad x\ge D+k,\quad b>D-1+(1+c)k. \tag{3}
$$

## Correcting the first candidate

Let $m$ be the largest $k$ in (3), or zero if there is none. Set $B_m=(m+1)K_2+K_3$. This works for all winners. Indeed a winner with $y<0$ must have $z>0$ by (2). If $m>0$ then $b> D-1+(1+c)m$ and $g\le1/c$. Substitution from the first inequality of (2) in the last gives
$$
 (1-gc)z<1-g(D-2)+(gb+h)y.
$$
In particular if $g\ge1/D$ the right side is negative since $b>D$ and $y\le-1$. Otherwise $x\ge Dz$ by (2), contradicting $x<1+cz-b<Dz$. Hence $y<0$ is impossible when $m>0$. The case $y\ge0$ follows from (3), and $m=0$ is immediate.

For losers only $y\ge1$ needs checking. Then $z\le-y$, and $x>D-1+b(y-1)$ by (2) and $eb<1$. For $y\ge2$ this yields $x\ge my$, using $b>2m$ when $m>0$, so $z\le-(m+1)y$. For $y=1$ a violation would be a loser $(x',1,-k')$ with $1\le k'\le m$, $x'\le k'-2$. Choose a winner $(x,1,-m)$ as in (3). The forbidden point $(D-1+k',1,-k')$ has its first and third forms between those of the loser and winner, since $x\ge D+m$. Its second form is below the loser's. It is above the lower bound too: as $k'$ ranges from zero to $m$ this form varies linearly from the excluded upper value at $P_2$ to a value above the winner's. Thus it lies in the box, a contradiction.

## Comparing all integer representations

For an integer vector write its score as $a x+u y+v z$ with integral coefficients. If $a\le0$, tightness requires $v\ge1-Da$, $u\ge1-Da$. For $m>0$, applying the largest bad winner gives $u\ge1-ax+mv\ge1+m-Da$. Therefore its weights dominate $B_m$, since $D(K_2+K_3)-K_1=dC_1\ge0$.

For $a\ge1$ the tight scores at the first two winners give the expression
$$
 aV+K_3+pK_2+q(K_3-K_2),\qquad V=K_1+K_2-DK_3,
 \quad p,q\in\mathbb Z_{\ge0}.
$$
In fact $p,q$ are those two scores minus one. In particular $q=0$ forces the translated integer quota to be one by the second tight winner and the origin. Here $V=(D+1)C_3$ since $K_1=Dw-C_1$, $K_2=w-C_2$, $K_3=w-C_3$. Thus $V$ is nonnegative.

If $q\ge1$ the weights dominate $B_m$. To see this it suffices to check
$$
 H=K_1-(m+1)K_2-(D-1)K_3\ge0.
$$
On physical axes two and three this is strictly positive by $K_1=bK_2+cK_3$, $b>m+1$, $c>D-1$ (for $m=0$ use $b>D-1\ge1$). The first entry cannot be negative: $Q_1\cdot H=1$ and the original $Q_1$ has signs $(+,-,-)$ or $(-,+,+)$ with nonzero integer entries, so a negative first entry would give absolute dot product at least three.

It remains to check $q=0$. For $p\ge0$ set $F_p=V+K_3+pK_2$. If there is a loser with $y>0$, then $z\le-y$ and $x>D-1$ by (2), so $F_p$ and all $aV+K_3+pK_2$ with $a\ge1$ score positively there, ruling out this branch. Otherwise all losers satisfy $F_p\le0$: if $z\ge0$ use $T-Dz+py$, and if $z<0$ use $x<1+by+cz$ and $c>D-1$.

For a winner, whenever $F_p$ fails, its $V$-score is negative. For $y\ge0$ failure requires $z>0$ by $T\ge d$, whence $V=F_p-z-py<0$ on that profile. For $y<0$ we have $z>0$, and $V=x+y-Dz<1+(b+1)y+(c-D)z<0$. Thus increasing $a$ cannot repair a failure. If any feasible $q=0$ vector exists, the least such vector is $F_p$ for the smallest nonnegative integer $p$ satisfying the winner inequalities. This is only a system of one-variable linear bounds.

Finally
$$
 F_p-B_m=K_1-(m-p)K_2-DK_3.
$$
For $p\ge m+1$ this is nonnegative since $V\ge0$. For $j=m-p\ge0$ it is $(D-j)C_3-(j+1)C_1$, nonpositive when $j\ge D$ and of one sign otherwise by the sign test (all $d$ signed residues are $1$). Hence choose the smaller feasible vector. The integer quota is forced since $B_m$ and $F_p$ both score one at the second tight winner, and zero at the origin. Undo translation and any reflection. This proves the theorem.
