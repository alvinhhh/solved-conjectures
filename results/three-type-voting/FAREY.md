# The two-parent case of the three-type weight problem

Use the hypotheses of the [lattice reduction](LATTICE.md). In this proof $A,B,C,D$ without subscripts will also denote scalar coefficients of two linear forms. The symbols $P,Q$ without subscripts in the comparison argument denote integer functionals. We consider the remaining case $A=(1,a,b)$ with $a+b=d$, $\gcd(a,b)=1$ and $a,b\ge2$. In the unimodular $Q$ basis, write a profile as $(x,y,z)$. Its real score is $(x+y+z)/d$. The origin loses, and the three winners
$$
 M_1=(0,a,b),\quad M_2=(1,a-1,b),\quad M_3=(1,a,b-1)
$$
have score one. The box contains no lattice point of total strictly between zero and $d$.

The physical coordinates of a profile, after permuting and reversing axes as in the lattice reduction, are
$$
 X=L x-R y-S z,\qquad Y=H y-E x-F z,\qquad Z=J z-G x-I y
$$
with all nine coefficients positive integers. Denote their interval bounds by $L_X,U_X,\ldots$. The signed transformation has determinant $1$ or $-1$. Thus $HJ-FI>0$, since otherwise the determinant $L(HJ-FI)-R(EJ+FG)-S(GH+EI)$ would be at most $-4$. The exclusion of $(1,a-1,b-1)$ on its own axis gives
$$
 U_X<L-(a-1)R-(b-1)S .
$$

Write $(a,b)=(a_1,b_1)+(a_2,b_2)$ as the sum of its lower and upper Farey parents, so $a_2 b_1-a_1 b_2=1$. These have all entries positive, by the hypotheses on $a,b$. For example take the unique $0<b_1<b$ with $ab_1\equiv1\pmod b$ and put $a_1=(ab_1-1)/b$. Use new integer coordinates
$$
 y=a_1p+a_2q,\qquad z=b_1p+b_2q,\qquad
 p=a_2z-b_2y,\qquad q=b_1y-a_1z.
$$
Set $d_i=a_i+b_i$. Thus the total is $x+d_1p+d_2q$. Write
$$
 Y=-Ex-Ap+Bq,\qquad Z=-Gx+Cp-Dq,\qquad
 X=Lx-r_1p-r_2q.
$$
Here $r_i=Ra_i+Sb_i$. We will show $A,B,C,D>0$ and obtain a precise description of the win set.

## Staircase restrictions

For $1\le t<d$ put $m=\lfloor at/d\rfloor$ and $n=\lfloor bt/d\rfloor$ so that $m+n=t-1$. Consider the two forbidden points
$$
 (0,m+1,n),\qquad (0,m,n+1).
$$
Their $X$ coordinates are between those of the origin and $M_1$. For the first, the $Y$ coordinate is at least $\min(0,Y(M_1))$ and the $Z$ coordinate at most $\max(0,Z(M_1))$. Indeed $(m+1)b>na$ and the coordinates satisfy $m+1\le a$, $n\le b$. For example $H(m+1)-Fn\ge (n/b)(Ha-Fb)$, and $Jn-I(m+1)\le(n/b)(Jb-Ia)$. The analogous reversed bounds hold for the other point.

On the $Y$ axis the two points are separated by $H+F$, and on the $Z$ axis by $J+I$. Both are at most the widths, by $M_2,M_3$. They cannot be excluded on the same axis. Thus either the first is above $U_Y$ and the second above $U_Z$, or the first is below $L_Z$ and the second below $L_Y$. In terms of $v=Hm-Fn$ and $w=Jn-Im$, the first alternative has $v>U_Y-H$, $w>U_Z-J$, and the second has $v<L_Y+F$, $w<L_Z+I$. The two alternatives cannot be adjacent in the sequence, since increasing $t$ increases exactly one of $m,n$ by one, changing $v,w$ in opposite directions. At $t=d-1$ the excluded points are the assigned upper violations from the lattice reduction. Hence the upper alternative holds throughout.

For $t=d_2$ the first point has $(y,z)=(a_2,b_2)$, so $B>U_Y\ge0$. For $t=d_1$ the second has $(y,z)=(a_1,b_1)$, so $C>U_Z\ge0$. Since $M_1$ has $p=q=1$, its bounds imply $A,D>0$. Also $BC-AD=HJ-FI>0$. By $M_3$ on the $Y$ axis and $M_2$ on the $Z$ axis respectively,
$$
 E>(a_2-1)A+a_1 B,\qquad G>b_2 C+(b_1-1)D.
$$

## Classification on the box

**Claim.** All points with $x<0$ lose, all with $x>0$ win, and at $x=0$ the winning points are exactly those with $p,q\ge1$. Every loser has $p,q\le0$.

For $x<0$ the two upper bounds imply $Bq-Ap<0$ and $Cp-Dq<0$ since $E>B$, $G>C$. Thus $p,q<0$ by the determinant inequality, proving the assertion there. At $x=0$, if $p\le0$ then $Bq-Ap<B$ gives $q\le0$, and conversely. This proves the assertion there as well.

Suppose now that a loser has $x\ge1$. Since $X\le U_X$, we must have $y\ge a$ or $z\ge b$. By symmetry suppose $y\ge a$. Then $z\le -x-y$, so
$$
 U_X\ge (L+S)x-(R-S)y
$$
and $R>S$. Consider the forbidden point
$$
 W=(1,t,d-2-t),\qquad t=\left\lceil\frac{L-U_X-S(d-2)}{R-S}\right\rceil .
$$
The bound on $U_X$ shows $t\ge a$. The inequality on the loser and $U_X\ge0$ show $t<y/x+1$ and hence $t\le y$. The first coordinate $X(W)$ belongs to $(U_X-(R-S),U_X]$, inside the box since the width is at least $L+R$ by $M_1,M_2$.

On the third axis $Z(W)$ is between $Z$ of the loser and $Z(M_3)$ since $t\le y$, $d-2-t\ge z$, $t\ge a$ and $d-2-t\le b-2$. On the second axis $Y(W)\ge Y(M_3)$ and
$$
 Y(W)=(H+F)t-F(d-2)-E
 < U_Y/x+H+F-F(d-1)\le U_Y.
$$
Indeed $U_Y\ge (H+F)y+(F-E)x$ from the loser. Also $B>0$ and $A>0$ imply $F/H>a_1/b_1\ge 1/(d-2)$, as $b_1\le b-1\le d-3$. This yields the last inequality. The forbidden point lies in the box, a contradiction. The other case interchanges the last two axes. This proves the claim.

## Two separating vectors

Write $X_0,P,Q$ for the integer functionals returning $x,p,q$ on the profile lattice. Each has strictly positive values on the original three physical unit axes. For $X_0$ use the lattice reduction and the nonzero cofactors $BC-AD$, $r_1 D+r_2C$, $r_1 B+r_2 A$ (up to sign). On any physical unit axis, each of $Y,Z$ is $0$ or $\pm1$, so
$$
 Bq-Ap\ge(E-1)x,\qquad Cp-Dq\ge (G-1)x,
$$
which imply strict positivity of $p,q$.

Set
$$
 m=1+\max_{x>0}\lfloor -p/x\rfloor,\qquad
 n=1+\max_{x>0}\lfloor -q/x\rfloor
$$
on profiles of the box. They are at least $a_2,b_1$ respectively by $M_3,M_2$. The integer functionals
$$
 U=P+mX_0,\qquad V=Q+nX_0
$$
both represent the game with translated quota one by the classification. Both are tight at $M_1$. They are comparable: writing $C_i$ for the original inverse columns, $U-V$ is of the form $j C_2-(d-j)C_3$, since its values on $M_1,M_2,M_3$ are $0,b+m-n,-a+m-n$. For $0<j<d$ use the sign test in the lattice reduction with $t$ making $ta\equiv1$ modulo $d$. Outside that range use the nonnegative columns.

## Comparison with every integer representation

We prove that the smaller of $U,V$ is the coordinatewise least integer weight vector of the full game, including against representations with a different quota.

Write any feasible integer weight vector as
$$
 Z'=tX_0+uP+vQ,\qquad t,u,v\in\mathbb Z.
$$
This uses unimodularity. The origin loses, so every winner has $Z'$-score at least one. In particular $M_1$ gives $s=u+v\ge1$.

Fix an **original** physical positive unit vector $e$. Write $\alpha=P(e)/X_0(e)$, $\beta=Q(e)/X_0(e)$. Both are positive and $X_0(e)\ge1$. By the last two box equations,
$$
 B\beta-A\alpha\ge E-1,\qquad C\alpha-D\beta\ge G-1.
$$
The strict integral bounds on $E,G$ give $\alpha>b_2$ and $\beta>a_1$. It follows also that $\beta\ge E/B$ and $\alpha\ge G/C$. We will use one more bound
$$
 -a\le\alpha-\beta\le b.
$$
Indeed $P-Q=b C_2-aC_3$ by evaluation on the three winners, $X_0=C_2+C_3$, and the inverse columns $C_i$ are nonnegative.

## Two extreme winners

Choose a profile with $x>0$ attaining the maximum defining $m$. It wins. It satisfies $p\le-(m-1)x\le0$ and
$$
 \frac{q}{x}>
 1+a_1-\frac{R}{r_2}+\frac{r_1}{r_2}(m-a_2)>a_1,\qquad
 \frac{q}{x}<\beta+\frac1x. \tag{1}
$$
For the lower bound,
$$
 r_1p+r_2q\ \ge Lx-U_X\ \ge (L-U_X)x
 >((a-1)R+(b-1)S)x.
$$
Now $(a-1)R+(b-1)S=r_1(1-a_2)+r_2(1+a_1)-R$ by $M_3$, and $r_2>R$. The upper bound follows from $Bq\le Ex+Ap+U_Y<Ex+B$ and $\beta\ge E/B$.

Likewise a maximizing profile for $n$ satisfies $q\le-(n-1)x\le0$ and
$$
 \frac{p}{x}>
 1+b_2-\frac{S}{r_1}+\frac{r_2}{r_1}(n-b_1)>b_2,\qquad
 \frac{p}{x}<\alpha+\frac1x. \tag{2}
$$

## If a coefficient is nonpositive

Suppose $u=-j\le0$, so $v=s+j$. We can take a maximizer for $n$ with $(p-q)/x\ge b$. For $n=b_1$ take $M_2$ itself. For $n>b_1$, (2) gives $(p-q)/x>b_2+n-1\ge b$. At this winner
$$
 t> -s\,q/x+j(p-q)/x\ge s(n-1)+jb .
$$
By integrality $t\ge1+s(n-1)+jb$. Consequently
$$
 \frac{(Z'-V)(e)}{X_0(e)}=t-n+(s-1)\beta+j(\beta-\alpha)
 \ \ge (s-1)(n-1+\beta)+j(b+\beta-\alpha)\ge0 .
$$
Thus $Z'\ge V$ on every physical coordinate. If $v\le0$, exchange the last two axes and use (1) to obtain $Z'\ge U$. This exchange replaces the lower and upper parents by $(b_2,a_2)$ and $(b_1,a_1)$, respectively, interchanging $p,q$.

## If both coefficients are positive

We can arrange $r_1\ge r_2$ by the same exchange. Then $a_1\ge a_2$ and $b_1>b_2$. Indeed the determinant relation $a_2b_1-a_1b_2=1$ rules out $a_2>a_1$ together with $b_1>b_2$ since the entries are positive, and it rules out $a_1\ge a_2$ together with $b_1\le b_2$. The remaining ordering with $a_2>a_1$ would give $r_2>r_1$.

The lower bound in (1) gives $q/x>a_1+m-a_2$. Since the right side is an integer, the upper bound then gives
$$
 \beta>a_1+m-a_2\ge m.
$$

If $1\le u\le v$, use $M_2=(1,1+b_2,1-b_1)$ in $(x,p,q)$ coordinates. It gives
$$
 \frac{(Z'-U)(e)}{X_0(e)}
 = t+(u-1)\alpha+v\beta-m
 \ \ge (u-1)(\alpha-b_2-1)+(v-1)(b_1-1+\beta)
        +b_1-b_2-1+\beta-m>0 .
$$
Indeed $\alpha>b_2$, $b_1\ge b_2+1$, $\beta>m$, and $v-1\ge u-1$.

If $u>v\ge1$, use the first extreme winner and retain the integer margin one. By (1),
$$
 \frac{(Z'-U)(e)}{X_0(e)}
 \ge (u-1)(m-1+\alpha)-1+\frac1x+v(\beta-q/x)
 > (u-1)-1+\frac{1-v}{x}
 \ge u-1-v\ge0 .
$$
Here $m\ge a_2\ge1$, $\alpha>b_2\ge1$, $x\ge1$ and $v\ge1$.

Since the two candidates are comparable, all feasible integer weights dominate the smaller. That vector separates with quota one, and it scores exactly one at $M_1$ and zero at the losing origin. Its integer quota is therefore forced. Undoing translation and any reflection gives quota $1+\max_{X\in L}Z_{\min}\cdot X$ for the selected weights in the original game. This proves the coordinatewise minimum, hence the unique minimum sum for every strictly positive choice of multiplicities.
