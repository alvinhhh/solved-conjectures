# A uniform bound via exchanges and quadratic moments

## Result

Let $p\ge6$, $k\ge\max(4,\lceil p/2\rceil)$ be integers. For a finite indexed family in the closed Euclidean unit ball of $\mathbb R^{p-1}$, of length at least $k$ and sum zero, let $M$ be the least squared norm of a sum of $k$ distinct indices. Use the notation
$$
 R=R(p,q)=q(p-q)/(p-1),\qquad Q=\{\lfloor p/2\rfloor,\lceil p/2\rceil\},\qquad L=\max_q R(p,q).
$$
Write $k-q=pa+j$, $0\le j<p$, $c_0=k-2a-1$, and put
$$
 \beta_q=1+\frac{R(p,q)-1}{1+R(p,j)/[c_0(c_0-2)]},\qquad B=\max_{q\in Q}\beta_q.
$$

**Theorem.** $M\le B$ throughout the stated range. Sections 1–5 handle $p\ge100$ or $k\ge5p$ analytically. Section 6 supplies a finite rational certificate for the remaining parameters. The matching examples are the balanced constructions of [§1 of the main proof](PROOF.md#1-equalizing-the-sums-of-a-prescribed-type). Thus $B$ is the attained optimum. This gives the value, without classifying all maximizing families. The exact calculations in §6 are part of the proof.

The key point is that a positive quadratic on the fixed-size slice gives a positive semidefinite contribution to the Gram matrix on the sum-zero hyperplane. The same quadratic controls the translation through its first moment. We obtain a bound throughout the high-cost region by ruling out a crossing of a level set and checking an interior maximum in each component. In the final estimate the integer group sizes enter through a quadratic nonnegative on the integers. We need no a priori control on their balance.

We use the rounding theorem as stated in [§2 of the main proof](PROOF.md). All decimals below are exact rational bounds.

## 1. Numerical preliminaries

Call $p\ge100$ range I, and $6\le p<100,\ k\ge5p$ range II. In I we have $L-B\le .091$. Indeed take $q=\lceil p/2\rceil$, set $x=j/p$, and use $c_0-2\ge p(.5+x-3/p)$ and $(L-1)/(p-1)\le1/4$. This bounds the gap by $x(1-x)/[4(.5+x-3/p)^2]$, at most $1/[16(.5-3/p)(1.5-3/p)]$ by completing the square. In II, $c_0-2\ge(1-2/p)k-3\ge .56k$, so $L-B\le p^2/(16\cdot .56^2 k^2)<.008$.

The maximum rounding bound with fewer than $p$ fractional entries is at most $L-1/5$, by inserting even and odd integers in the quadratic. Suppose $R(p,q)> B$, $q\le k$. Define
$$
 \tau=p-2q,\quad \gamma=\tau/(p-2),\quad C=4R/p,\quad
 \lambda=\frac{p(p-1)(p-2)(p-3)}{8q(q-1)(p-q)(p-q-1)}.
$$
In I, $\tau^2\le1+.364(p-1)$, hence $|\tau|/p\le.061$, $|\gamma|\le.063$, $1\le C\le1.011$, $1.95\le\lambda\le2.02$, $\lambda C^2\ge1.99$. These follow directly using
$$
 \lambda C^2=2\frac{(p-2)(p-3)}{p(p-1)}\frac{q}{q-1}\frac{p-q}{p-q-1}.
$$
In II only central masses survive, since the next gap is at least $1/(p-1)$. Thus $|\gamma|\le.2$, $1\le C\le1.2$, $1.8\le\lambda C^2\le2$, $1.25\le\lambda\le2$, $\lambda C\le2$, by substituting $\tau=0,\pm1$.

For all surviving masses $\beta_q\le B$. Here is the comparison in I. The central case $B=L$ needs no proof. Write $P_q=j(p-j)/[c_0(c_0-2)]$. In going one step away from the nearer central integer, the numerator $(q-1)(p-q-1)$ of $\beta_q-1$ decreases by at least one. A decrease in $P_q$ is at most $(p-1)/[c_0(c_0-2)]$ with the old $c_0$, including a wrap to zero. For all intermediate masses $c_0\ge p/2+1$ if $k\ge p/2+2$ and $a=0$, and also when $a\ge1$ since $c_0\ge p-3+q$. Then $(B-1)(p-1)\le(p-2)^2/4\le c_0(c_0-2)$, so the inequality $(q-1)(p-q-1)\le(B-1)(p-1+P_q)$ propagates. At the only smaller noncentral $k=\lceil p/2\rceil+1$, the surviving masses have distance at most one from the central set, since $L-B\le (L-1)/(k-2)^2\le1/(p-1)$ for even $p$ and $<2/(p-1)$ for odd $p$. Thus the strict test already forces central mass.

## 2. Two slice identities

Let $v_i$, $1\le i\le p$, be ball vectors. Let $x\in[0,1]^p$ have sum $q$, and assume every rounding has cost strictly above $B$. Write
$$
 m=p^{-1}\sum v_i,\quad U_i=v_i-m,\quad U=[U_i],\quad G=U^TU,\quad
 s_i=1-\|v_i\|^2,\quad \bar s=p^{-1}\sum s_i,\quad
 h=U(q\mathbf1/p-x),\quad z=h-\gamma m .
$$
For uniform binary $y$ of sum $q$ set $\sigma=\mathbf1-2y$, $f=\sigma-\tau\mathbf1/p$. Denote its expectation by brackets. With $P=I-\mathbf1\mathbf1^T/p$ and $P_i=p/(p-i)$ for $i=1,2$, define
$$
 a(f)=\|h-Uf/2\|^2-B>0,\quad A=\langle a\rangle,\quad
 d=R(\|m\|^2+\bar s),\quad w=\langle af\rangle.
$$
Then $\langle ff^T\rangle=CP$ and
$$
 A+d=R-B+\|h\|^2,\qquad U^Tz=-w/C+\gamma Ps/2. \tag{1}
$$
Indeed, for $r_i=\|U_i\|^2$ the cubic term $\langle f\|Uf\|^2\rangle=-2C\gamma Pr$. This follows by expanding the centered binary products using $\langle y_i y_j\rangle=q(q-1)/(p(p-1))$ and $\langle y_i y_j y_l\rangle=q(q-1)(q-2)/(p(p-1)(p-2))$ for distinct indices. Now $Pr=-Ps-2U^Tm$.

There is an exact decomposition
$$
 G=P\operatorname{diag}(D)P+\lambda\langle aff^T\rangle,\quad
 \bar D=P_1(1-\|m\|^2-\bar s)-\lambda C A,\quad
 D_i-\bar D=P_2[-s_i+\bar s-2\langle U_i,m\rangle+2\tau\lambda w_i/p]. \tag{2}
$$
For distinct $i,j,l,t$ condition on the two pairs $i,j$ and $l,t$ both being split. Their orientations are independent fair signs. The conditional expectation of $a(f)(f_i-f_j)(f_l-f_t)$ is $2(G_{il}-G_{it}-G_{jl}+G_{jt})$, and the conditioning event has probability $1/(2\lambda)$. Thus the difference of the two matrices in (2) has zero alternating differences on distinct indices. Such a symmetric matrix has off-diagonals $b_i+b_j$, as seen by fixing one reference row and taking row differences off the two labels. Centering kills this additive part, leaving a centered diagonal matrix. Its trace and diagonal give (2) since $f_i^2=1-\tau^2/p^2-2\tau f_i/p$.

We also need $\|w\|\le1.86 A$ in I. On a balanced slice of even size $n$, write the odd part of a nonnegative quadratic as $u\cdot\sigma$ with $u\perp\mathbf1$. Its mean absolute value is at most the mean of the quadratic. For $X=u\cdot\sigma$,
$$
 \mathbb E X^2=\frac n{n-1}\|u\|^2,\quad
 \mathbb E X^4\le [3+6/(n-1)+9/((n-1)(n-3))]\|u\|^4.
$$
Expansion uses distinct pair and quadruple products $-1/(n-1),3/((n-1)(n-3))$, discarding the term $-[2+8/(n-1)+18/((n-1)(n-3))]\sum u_i^4$. Hölder gives $\mathbb E|X|\ge(\mathbb E X^2)^{3/2}/(\mathbb E X^4)^{1/2}$ when nonzero. The norm of the first moment of the quadratic against the signs is $n\|u\|/(n-1)$, hence at most the square root of the displayed fourth-moment coefficient times its mean. For the unbalanced slice first freeze $|\tau|$ uniformly chosen majority signs, then sample a balanced slice on the remaining $n=p-|\tau|$ positions. Conditional on the final signs, the expected sign vector with frozen entries replaced by zero is $pf/(p+|\tau|)$. Average the balanced estimate and use $n\ge93$. This proves the stated bound. In II the same argument gives $\|w\|\le2.6A$ since $n\ge6$.

## 3. A bound on every high-cost rounding configuration

We prove the following estimates with $S_s=\sum s_i$.
$$
\begin{array}{c|rrrr}
 &A+d&\min D_i&\|h\|&\|z\|^2\\ \hline
 \mathrm{I}&<.14&>.42&<.22&\le .39 A+.059 S_s\\
 \mathrm{II}&<.014&>.65&<.119&\le .17 A+.008 S_s
\end{array} \tag{3}
$$
In (1)–(2) put $b=q\mathbf1/p-x$, so $Ub=h$. In particular
$$
 \|h\|^2\ge (\min D_i)\|b\|^2+
 \frac{\lambda C^2}{A}\big(\langle h,z\rangle-\gamma b^Ts/2\big)^2. \tag{4}
$$
When all $D_i\ge0$ a stronger useful form follows from (1) by separating the deficit term. For any $t\perp\mathbf1$,
$$
 \|Ut\|^2\ge D_{\min}\|t\|^2+\lambda (t^Tw)^2/A .
$$
Since the columns are affinely independent, $U$ maps onto the ambient space. Indeed, an affine dependence would let us move $x$ with its image fixed until hitting the boundary, where the smaller rounding bound contradicts the hypothesis. The same argument excludes a point already on that boundary. Thus, if $D_{\min}>0$, taking the supremum against $Ut$ gives
$$
 \|z\|\le\frac{H A}{C\sqrt{D_{\min}+\lambda H^2 A}}
             +\frac{|\gamma| S_s}{2\sqrt{D_{\min}}}
 \quad\text{when }\|w\|\le H A. \tag{5}
$$

### A level set that cannot be crossed

The region where the minimum rounding cost exceeds $B$ is relatively open in a product of closed balls and the coefficient slice. Each component contains a local maximum of the minimum cost. Indeed maximize on its compact closure. The maximum is above $B$, and a relatively open neighborhood inside the region can be taken connected by intersection with a small ball, so the maximizer belongs to the component.

At such a maximum write $W$ for the cost. The differentiable constrained maximum problem with one auxiliary cost variable gives a law on active choices $y$ with
$$
 \mathbb E y=x,\qquad V\big(\mathbb E[(y-x)(y-x)^T]-\operatorname{diag}(w')\big)=0,
$$
where $V=[v_i]$, $w'_i\ge0$ vanish on interior ball columns. For detail, the inequality constraints are cost variable minus squared rounding cost and squared norms minus one. A direction strictly decreasing all active constraints exists by shrinking the vectors and decreasing the cost variable sufficiently. The multiplier rule therefore applies with objective multiplier one. The cost derivative normalizes the active multipliers, and the coefficient derivative gives $PV^TV(\mathbb E y-x)=0$, yielding the mean by affine independence. The vector derivatives give the displayed matrix relation. Taking the trace after multiplying by $V^T$ gives $\sum w'_i=W$. Multiplying by $\mathbf1$ gives $Vw'=0$. Since $V$ has rank $p-1$, symmetry and zero row sums of the covariance give
$$
 \operatorname{Cov}(y)=\operatorname{diag}(w')-w'w'^T/W.
$$
Hence all $w'_i>0$ because $x$ is interior. All vectors have norm one, and $w'_i\le W/2$ by the triangle inequality. The diagonal identity bounds
$$
 w'_i\le u=\tfrac W2(1-\sqrt{1-1/W}),\quad
 \|m\|\le pu/W-1,\quad
 \|b\|^2\le R-W+u-R/p .
$$
For the second inequality use $\sum(u-w'_i)v_i=pu m$; for the third use $\sum (w'_i)^2/W\le u$.

In I, $W\ge p/4$, $u\le1/4+.065/W$ (substitute the bound in $v-v^2/W$ for $W\ge25$), so $\|m\|\le1.04/p$, $d<.0028$, $\|b\|^2\le.094$. In II, $\|m\|\le.27/p$, $d<.0037$, $\|b\|^2<.020$. Indeed the function $v-v^2/W$ has derivative at least .66 up to $u$ since $W\ge1.792$. Thus $u-W/p\le(\tau^2/(4p^2)+.008/p)/.66$; use $p\ge7$ when $\tau\ne0$.

The elementary estimates from (2) we need everywhere are
$$
 D_{\min}\ge\begin{cases}
 1-4.09d-.409\sqrt d-2.32A&\mathrm{I},\\
 1-6d-3\|m\|-3A&\mathrm{II}.
 \end{cases} \tag{6}
$$
In fact the terms in the mean are bounded below by $-2P_2\|m\|$ since $\langle U_i,m\rangle\le\|m\|-\|m\|^2$. The deficits cost at most $P_2 S_s\le 4P_2d$, and $|w_i|\le(1+|\tau|/p)A$.

At the local maximum, $A+d<.21$ in I and $<.05$ in II. Otherwise set $r=\|h\|^2/A$. In I, $A\ge.2072$, $r\ge1-.091/A>.560$. As all deficits vanish, $D_{\min}\ge.978-2.32 A$. The error $|\gamma|\|m\|\|h\|/A$ is less than .002, since $r\le1+d/A$. For $A\le.41$, (4) implies $r\ge1.99(r-.002)^2$, impossible. For $A>.41$, $r>.778$ and $r\ge-2.32\cdot .094+1.99(r-.002)^2$, again impossible. In II, $A\ge.0463$, $r>.827$, and $D_{\min}\ge-3A$. The corresponding error is less than .044, so $r\ge-3\cdot .020+1.8(r-.044)^2$, impossible.

### Range I

At the local maximum (5) gives
$$
 \|h\|\le.00066+1.86 A/\sqrt{.978+4.42 A}.
$$
If $\|h\|\ge.22$, then $\|h\|^2\ge A-.091$. Squaring the upper bound gives at most $.001+3.46 A^2/(.978+4.42 A)$. This is below $.22^2$ for $A\le.14$, and below $A-.091$ for $A\ge.14$ by expanding.

We exclude the level $\|h\|=.22$ throughout the region. At or below this level, $A+d<.14$, so (6) gives $D_{\min}\ge .274+1.77 A$. From (5),
$$
 \|h\|\le.0126\sqrt d+.241 d+
       1.86 A/\sqrt{.274+8.51A}.
$$
The last term has derivative at least .91 on $[0,.14]$ and value below .216 at .14. Thus the right side is at most $.216+.0126\sqrt d-.669d<.22$. Connectedness proves the bound on the entire component. Also (5) yields $\|z\|\le.575\sqrt A+.091\sqrt{S_s}$, so by Cauchy $\|z\|^2\le.39 A+.059 S_s$, and $\|h\|\le.575\sqrt A+.195\sqrt d$ gives $\|h\|^2\le.45 A+.144d$. Consequently $d\le.107-.64 A$, and substituting in (6) gives $D_{\min}>.42$.

### Range II

At or below $A+d=.05$, (6) gives $D_{\min}\ge .20$ and (5) implies
$$
 \|h\|\le\sqrt{A/1.8}+.2\sqrt{d/1.8}+.4d/\sqrt{D_{\min}}.
$$
At the level, if $d\le.035$, then $D_{\min}\ge 1-3\sqrt{.035/1.8}-.21-.045>.32$, so the right side is at most $\sqrt{.05(1+.04)/1.8}+.014/\sqrt{.32}<.196$. Otherwise $A<.015$ and the bound is $\sqrt{.015/1.8}+.2\sqrt{.05/1.8}+.020/\sqrt{.20}<.170$. Both contradict $\|h\|^2\ge .042$. Thus $A+d<.05$ everywhere.

Now the last displayed bound gives $\|h\|^2\le[1/1.8+(.2/\sqrt{1.8}+.2)^2]\,(A+d)<.68(A+d)$. By (1), $A+d<.025$, hence $D_{\min}>.49$. From (5) with $H=2.6$, $\|h\|\le .588\sqrt A+.241\sqrt d$. Squaring gives at most $.405(A+d)$, so $A+d<.014$. In particular $D_{\min}>.65$ and $\|z\|\le .382\sqrt A+.030\sqrt{S_s}$, implying (3) by Cauchy.

## 4. Exchange gives groups

Suppose $M>B$. Use the polytope of box coefficients of total $k$ and vector sum zero. It is nonempty by the constant point. At a vertex at most $p$ entries are fractional by affine dependence. Rounding and §1 require exactly $p$, with fractional sum $q$ satisfying $R>B$. Choose a vertex maximizing $q$, and retain its $k-q+p$ positive indices, of unweighted vector sum $S$. This restriction defines a face. As in [the dimension-four argument](FOUR.md), each vertex of the face has the same $q$ and no zero, by counting positive entries. Each vertex has $k-q$ full entries. Its other $p$ entries give a configuration of §2, with
$$
 h=S-(p-q)m,\qquad z=S-lm,\qquad l=p-q+\gamma.
$$
Indeed the full sum is the negative of the fractionally weighted sum and $S$ adds the unweighted fractional columns.

At any vertex the full entries can be decreased independently by small amounts, solving for the interior entries. In particular all edges exchange one full index with one fractional index. Two such exchanged vectors have distance at most $2\max\|h\|/(1-q/p)$, by the displayed formula for $h$. This is below .94 in I and .56 in II. On the other hand two fractional columns at any vertex have distance at least $\sqrt{2D_{\min}}$ by (2), above .91 in I and 1.14 in II. In I use the stronger pair bound from (2),
$$
 D_i+D_j\ge2-4.09d-.818\sqrt d-4.64A>1.03,
$$
because the combined deficit is at most $P_2 S_s$ and $A+d\le.14$. Hence **no exchanged pair can be fractional together at a vertex of the retained face**.

Here are details turning this separation into a product of choices. At a given vertex assign each full index to the fractional slot it replaces when decreased along its edge. For any two full indices, keep all other full coordinates fixed at one. The resulting face is a polygon by independence and the local coordinates above. Its edges have distinct labels, the two free full coordinates at any vertex giving the two incident edge labels. Distinctness follows since fixing a coordinate at one gives a single face. If the polygon has at least five edges, two indices exchanged along a given edge occur as the preceding and following edge labels. Some pair of consecutive labels avoids them both (two labels cover at most four vertices), so they are fractional together, impossible. A triangle means the two initial full indices replace the same slot. A quadrilateral means they replace distinct slots and the replacement of either is unchanged after exchanging the other. In the triangle the second replaces the new occupant of the common slot. These statements follow by reading consecutive pairs of edge labels round the polygon. Together with the reverse edge for the displaced occupant, this proves persistence of all assignments after any exchange. Iterating realizes every transversal of the resulting groups as a fractional basis. This also covers zero or one full index directly.

## 5. A comparison that allows unbalanced groups

Write the group sizes as $n_i=b_i+1$ where $b_i\ge0$, $\sum b_i=k-q$. Draw one column $v_i$ uniformly and independently in each group. Unbracketed expectations below are over these draws. In formulas linear in the averaged quantities we write $A,d,S_s,\|z\|^2,\|m\|^2$ for their expectations, explicitly indicating products inside expectations. Write
$$
 V_i=\mathbb E\|v_i-\mathbb E v_i\|^2,\quad N_r=\sum n_i^r V_i,\quad
 e=\sum n_i(v_i-\mathbb E v_i),\quad K=k-\gamma .
$$
Since $z=S-lm$ with constant $S$,
$$
 N_0\le(p/l)^2\mathbb E\|z\|^2,\quad
 \mathbb E\langle e,z\rangle=-lN_1/p,\quad
 \mathbb E\langle e,m\rangle=N_1/p,\quad
 \mathbb E\|e\|^2=N_2.
$$
Define
$$
 c_i=b_i-(k-q)/p,\quad \eta=1-2j/p,\quad J=j(p-j)/p,\quad J'=P_1J,\quad H=\eta P_2.
$$
The two identities needed are
$$
 Uc=z-Km+e,\qquad
 c_i^2=J/p+\eta c_i+R_i,\quad R_i=(b_i-a)(b_i-a-1)\ge0. \tag{7}
$$
In the first, $\sum n_i v_i=S+e$; the second uses integrality. Set
$$
 T=K^2-2HK+J',\quad F=(R-\gamma^2)/T,\quad u=(\gamma+FH)/K .
$$
Then $K=P_2(c_0-2j/p)$, $T=P_2^2[c_0(c_0-2)+J']$, and $R-\gamma^2=P_2^2(R-1)$. Thus $\beta_q=R-FJ'$.

For clarity denote $X=\mathbb E\langle Uc,z\rangle$, $t=\mathbb E\langle z,m\rangle$, $Z=\mathbb E\|z\|^2$, $M_2=\mathbb E\|m\|^2$, and $r=f^Tc$. From (1) and (7),
$$
 X=-\mathbb E\langle ar\rangle/C+\gamma\mathbb E(s^Tc)/2,\qquad
 Kt=Z-X-lN_1/p.
$$
On the one hand
$$
 \mathbb E\|Uc\|^2=K^2M_2+2X-Z+N_2-2KN_1/p .
$$
On the other hand (2) and (7) give exactly
$$
\begin{split}
 \mathbb E\|Uc\|^2={}&J'(1-M_2-\mathbb E\bar s)-\lambda C JA
 -H\mathbb E(s^Tc)-2H(t-KM_2+N_1/p)\\
 &+2\eta\gamma\lambda\mathbb E\langle ar\rangle
 +\mathbb E\sum D_iR_i+\lambda\mathbb E\langle ar^2\rangle .
\end{split}
$$
Equate the two, multiply by $F$, substitute into $B=R-A-R\mathbb E\bar s+Z+2\gamma t-(R-\gamma^2)M_2$, then eliminate $t,X$. This gives
$$
\begin{split}
 B-\beta_q={}&-(1-F\lambda CJ)A+(1-F+2u)Z-\beta_q\mathbb E\bar s
 -F\mathbb E\sum D_i R_i\\
 &-2[(F-u)/C+F\eta\gamma\lambda]\mathbb E\langle ar\rangle
 -F\lambda\mathbb E\langle ar^2\rangle\\
 &+[FH+(F-u)\gamma]\mathbb E(s^Tc)+FN_2
 -2[F(K-H)+ul]N_1/p . \tag{8}
\end{split}
$$
This is a signed quadratic comparison. The negative square in line two handles the linear term regardless of the largest possible subset sum of the counts.

### Bounds in (8)

In I, $F\le1.07p/(4k^2)$, $K\sqrt F\ge.97\sqrt R$, $l/p\ge.468$; in II, $F\le1.13R/k^2$, $K\sqrt F\ge1.25$, $l/p\ge.40$. These follow from $J'\le p^2/[4(p-1)]$, $|H|\le P_2$ and the definition of $T$. Useful consequences are
$$
\begin{array}{c|rrrr}
 &\sqrt F& |u|/\sqrt F & F\lambda CJ & \beta_q/p\\ \hline
 \mathrm{I}&\le.104&\le.016&\le.22&\ge.24\\
 \mathrm{II}&\le.048&\le.163&\le.008&\ge.24 .
\end{array}
$$
For example $|u|/\sqrt F\le |\gamma|/(K\sqrt F)+\sqrt F |H|/K$. For the third column in I use $k\ge j+.46p$ and $x(1-x)/(x+.46)^2\le1/(4\cdot.46\cdot1.46)$ with $x=j/p$. In both ranges $\beta_q/p=(R-FJ')/p\ge.24$ by these bounds. The multiplier $F(K-H)+ul$ is positive. After dividing by $FK$ use $1-|H|/K-|H|l/K^2-|\gamma|l/(FK^2)$. In I, $l\le.54p$ and $FK^2\ge.94R$, in II $l\le.60p$ and $FK^2\ge.87R$, which suffice. In II use $l/p=(1+\gamma)/2$, $K\ge(5-.2/6)p$, $J'\le .30p$, $R\ge1.8$ and $|H|\le1.5$. Then

$$
 \frac{FK^2}{R}\ge\frac{1-.04/1.8}{1+3/29.8+1.8/29.8^2}>.88.
$$

In particular the normalized multiplier is at least $1-1.5/29.8-1.5(.60)6/29.8^2-.2(.60)4/.87>0$ in II.

Complete the square in $r$ in line two of (8). Its total contribution is at most
$$
 A\,\frac{[(\sqrt F+|u|/\sqrt F)/C+\sqrt F|\gamma|\lambda]^2}{\lambda}\le .05 A .
$$
Also $|FH+(F-u)\gamma|\le .12\sqrt F$ (use $|H|\le1.021$ in I). Since $|c_i|\le1+\sqrt{R_i}$ and $0\le s_i\le1$, the absolute contribution of the single-deficit term in line three is at most
$$
 .12\sqrt F\,S_s+.06 F\sum R_i+(.12)^2 S_s/.24
 \le .073 S_s+.06 F\sum R_i.
$$
By (3), $N_0\le.232$ in I (use $\|z\|\le .22+.063\sqrt{.14/25}$), and $N_0<.12$ in II. Hence
$$
 FN_2\le 1.5 F\sum R_i V_i+3F(k/p+1.6)^2N_0
 \le .348F\sum R_i+
 \begin{cases}.65 Z&\mathrm{I},\\1.86 Z&\mathrm{II} .\end{cases}
$$
Indeed $n_i\le\sqrt{R_i}+k/p+1.6$, and for the last term use $N_0\le(p/l)^2Z$ and the bounds on $F$. In II, $R\le .30p$ and $k\ge5p$, so the coefficient of $Z$ is at most $3(1.13)(.30)(1.32)^2/(6\cdot .40^2)<1.86$. With $D_i>.42$ the residual terms are absorbed. Since $1-F+2u\le1+(|u|/\sqrt F)^2$, (8) implies
$$
 B-\beta_q\le
 \begin{cases}
 -.73 A+1.66 Z-.167 S_s&\mathrm{I},\\
 -.942 A+2.89 Z-.167 S_s&\mathrm{II}.
 \end{cases}
$$
Both are strictly negative by (3) and $A>0$. This contradicts §1 and proves the claim.

## 6. The remaining finite range

Here is the full rational check for $6\le p<100$, $k<5p$. The central cardinalities are immediate by rounding, and $p=6,k=4$ is covered by [the four-index proof, §5](FOUR-SUBSETS.md), where the proposed formula gives $8/5$. It suffices to start at $k=\max(5,\lceil p/2\rceil+1)$. We still have $B\ge L-1/5$, checked below. For each $R>B$ the code checks $\beta_q\le B$ directly. The geometry can use either complementary mass, with $y=|\gamma|$ below. It uses a rational $g\ge R-B$, taking the worst gap for the same $p,q$ over these cardinalities when $p\ge13$. All geometry bounds apply to every configuration of cost greater than the actual $B$.

**First moments.** In §2 retain the discarded negative term and use $\sum u_i^4\ge\|u\|^4/n$. The code's $H$ bounds $\|w\|/A$. For $p=7$ the only surviving masses are 3 and 4. We use the sharper balanced six-sign bound $\sqrt3$, giving $H=8\sqrt3/7$ before rounding up.

To see this, fix the first sign positive by symmetry. The ten values of a linear form on the remaining choices of two positive signs have the form $z_i+z_j$ on five indices, absorbing the constant equally. For these ten numbers the square of the sum of absolute values is at least four times the sum of squares. Indeed maximize the sum of squares on the polytope where the sum of absolute values is at most one. The pair map is injective, so this is compact. At a vertex the zero pair sums have rank at least four, since otherwise one could perturb both ways preserving all zeros and the signed sum. In the graph of zero sums each connected component allows one scalar with alternating signs if bipartite, and only zero otherwise. Thus only one component can be nonzero. After scaling, all entries belong to $\{0,1,-1\}$. If there are $a,b$ entries of either sign the pair magnitudes consist of $N=(a+b)(5-a-b)$ ones and $T=\binom a2+\binom b2$ twos, with $(N+2T)^2\ge4(N+4T)$ for $1\le a+b\le5$ by substitution. Thus $(\mathbb E|X|)^2\ge(2/5)\mathbb E X^2$, giving the claimed first moment as $C_6=6/5$.

**Bounding the translation.** In the geometry routine only, put $P=P_1,Q_2=P_2$, $L'=H/C$, $\alpha=\lambda(C+2y(1+|\tau|/p))$, $b=pQ_2/R$. The code calls $L',\alpha$ respectively L and al. Put $m_0=\|m\|$. From (2),
$$
 D_i\ge P-2Q_2m_0+(2Q_2-P)m_0^2-Q_2s_i-\alpha A .
$$
Adding two such inequalities, or using one, substituting $S_s=p(d/R-m_0^2)$ for an upper bound on the relevant deficits and completing the square gives
$$
 D_i\ge D-bd-\alpha A,\quad D_i+D_j\ge E-bd-2\alpha A,
\quad D=P-\frac{Q_2^2}{pQ_2+2Q_2-P},\quad
 E=2P-\frac{4Q_2^2}{pQ_2+4Q_2-2P}.
$$

First bound $\|h\|$ for unit columns in **any** Euclidean dimension. To justify using the component argument, one can take the region of high-cost ball columns in that dimension, then project each column to the unit sphere by adding independent extra coordinates of lengths $\sqrt{s_i}$. The following detail avoids a dimension change along a path. For ambient dimension $d'$ of the original unit columns, take the component maximum of §3 in the balls in $\mathbb R^{d'}$. The same multiplier proof works because affine independence gives rank at least $p-1$ and the positive multiplier relation gives rank exactly $p-1$. This maximum has unit columns. A path to it exists inside the component by local path connectedness. Lift the **whole path** by the independent coordinates, preserving both endpoints and increasing every squared rounding error weakly. Thus the level exclusion need only hold for unit columns in arbitrary dimension. In (5) bound the projection of $z$ to the span of $U$ in that case. This suffices since $h$ lies in that span.

At the maximum the code bounds $m_0$ and $\|q\mathbf1/p-x\|$ by m and delta using §3 at $W=R-g$, since the cap decreases with the cost. By (1), $\|h\|^2\le L'\delta(g+\|h\|^2)+y\,\mathrm{m}\|h\|$. The positive root initializes a bound h. Six optional improvements use (5) with $A\le X=g+\mathrm{h}^2$, $D_i\ge P-2Q_2\mathrm{m}-\alpha A$, whenever the latter is positive.

For unit columns and $\|h\|\le\mathrm{h}$, one has $A\le X-Rm_0^2$. The loop with bins checks positivity of the lower bound on $D_i$ by minimization of a quadratic in $m_0$. On each interval $[w,w+\Delta]$ covering $[0,\sqrt{X/R}]$, (5) gives
$$
 \|h\|\le y(w+\Delta)+
 \frac{L'(X-Rw^2)}{\sqrt{P-2Q_2(w+\Delta)+(2Q_2-P)w^2+(\lambda H^2-\alpha)(X-Rw^2)}} .
$$
This uses monotonicity of the positive quotient in the bound on $A$, with positive constant term. The maximum is rounded **strictly** up to u. If u exceeds h we enlarge the proposed bound. If smaller, the local maximum still satisfies the new bound, so we can repeat. At termination u at most h rules out the level by strict rounding and the path argument applies. For arbitrary columns, lift them as above. The lifted $h$ has the original as an orthogonal projection, so the same bound holds.

**Returning to the original columns.** The code uses $A+d\le X$ for bounds dm and ep on $D_i,D_i+D_j$. In the even central case one can use $d\le g-(1-1/(\lambda C^2))A$ by (1) and the positive semidefinite term of (2), since $z=h$ and $D_i\ge D-bX>0$ here. The exchange test uses ep only for two or more full entries. For (5) use
$$
 D_i\ge D-bX+(b-\alpha)A.
$$
Since $D-bX>0$, the squared coefficient of $\sqrt A$ in (5) is at most aa, evaluated at $A=X$. The squared coefficient of $\sqrt{S_s}$ is at most ss using $S_s\le Xp/R$. Thus $\|z\|\le\sqrt{\mathrm{aa}\,A}+\sqrt{\mathrm{ss}\, S_s}$.

**Checking (8).** The code uses signed $\gamma$ again. Completing the square leaves the negative coefficient ma on $A$. The bounds on $N_0,S_s$ are V and S in the code. Allocate a fraction $r$ of $F\,\mathrm{dm}\,R_i$ to the variance term, the rest to the deficit. Namely subtract $r F\,\mathrm{dm}\,R_i/\mathrm V$ from the variance coefficient and $(1-r)F\,\mathrm{dm}\,R_i/\mathrm S$ from the deficit coefficient. The cost of these subtractions is covered because each variance and each expected deficit is bounded by the corresponding total bound. Take the nonnegative maxima mV and mS over possible group sizes, skipping size one for variance. These are quadratics, so testing endpoints and both integers surrounding an interior maximum suffices. It follows that
$$
 B-\beta_q\le-\mathrm{ma}\,A-\mathrm{ms}\, S_s+\mathrm{mz}\,Z .
$$
Here $\mathrm{ms}=\beta_q/p-\mathrm{mS}$ and $\mathrm{mz}=\max(0,1-F+2u+\mathrm{mV}(p/l)^2)$. The pointwise bound for $\|z\|$ gives the same bound for $\sqrt Z$ using the expected $A,S_s$, by Cauchy on the mixed term. Thus with $\mathrm{ma},\mathrm{ms}>0$ the first sufficient test is $\mathrm{mz}(\mathrm{aa}/\mathrm{ma}+\mathrm{ss}/\mathrm{ms})<1$ by weighted Cauchy, since $A>0$. The second success test for $p=7$ uses the following sharper version. For a sum-zero unit direction $v$, set $t=|v^Tw|\le HA$. By (1), (2) and Cauchy it suffices to have
$$
 \mathrm{mz}\left[\frac{t^2}{C^2\mathrm{ma}\, A}+\frac{y^2 S_s}{4\mathrm{ms}}\right]
 <D-bX+(b-\alpha)A+\lambda t^2/A .
$$
Indeed this bounds $|\langle Uv,z\rangle|^2/\|Uv\|^2$, and the original columns span affinely. Substitute $S_s\le p(X-A)/R$, then check endpoints $t^2=0,H^2 A^2$ by affinity. For each endpoint it remains to test $A=0,X$ by affinity after cancellation. At zero this is precisely the ss test since dm equals $D-bX$ in the odd case. At $X$ it is the aa test or automatic. Thus either success condition contradicts $B\ge\beta_q$.



### Coverage and reproduction

There are 22,183 pairs in this finite range. For each $p$ from 7 to 99 the first cardinality $\lceil p/2\rceil$ is central. Removing these 93 cases and $(6,4)$ leaves 22,089 pairs. We need only integral masses $1\le q<p$ with $q\le k$ and $R(p,q)>B$. Mass one has $R=1<B$. The radius is symmetric about $p/2$ and decreases moving away from the middle. Hence the [first calculation](verify_uniform.py) stops at the first failed strict inequality when scanning downwards and includes both feasible orientations at every earlier step. It tests 43,512 signed triples. Its square-root upper bound for rational $x\ge0$ is $(\lfloor10^8\sqrt{x}\rfloor+1)/10^8$ by integer square root. In bounding the cap, dividing the radicand by this upper root gives a lower root.

The [second calculation](verify_independent.py) visits all 1,412,205 feasible positive masses before rounding and the same 43,512 triples afterward. It computes the maxima of the group-size quadratics by visiting all integral sizes. It also replaces the interval bounds by positivity of a quartic. Write $t=\|m\|$, $Y=X-Rt^2$ and $f=P-2Q_2t+(2Q_2-P)t^2$. For a proposed strict upper bound $v>yt$, squaring the positive inequality in (5) for unit columns reduces the test to

$$
(v-yt)^2\big[f+(\lambda H^2-\alpha)Y\big]-(H/C)^2Y^2>0 .
$$

The program checks this on a closed interval containing $[0,\sqrt{X/R}]$. On rescaling to $[0,1]$, power coefficients $a_i$ give degree-four Bernstein coefficients $\sum_{i\le j} a_i\binom ji/\binom4i$ by the binomial theorem. Positive coefficients suffice since the basis is nonnegative with sum one. When subdivision is needed, successive midpoint averages give the coefficients on the two half intervals. Both halves must pass. Once the level itself is excluded, any successful smaller bound from this test applies to all configurations already below that level.

Run both programs with Python 3.10 or newer. Both use the analytic reductions above and the separate four-index result for $(6,4)$.

~~~sh
python3 -IB verify_uniform.py
python3 -IB verify_independent.py
~~~
