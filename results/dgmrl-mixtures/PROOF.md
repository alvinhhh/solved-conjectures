# When a finite mixture has decreasing generalized mean residual life

[Question and sources](README.md) · [Definitions](../../lean/MixtureModel.lean) · [General family](../../lean/MixtureFamily.lean) · [Ordered supports](../../lean/MixtureCutoff.lean) · [Exact checks](verify.py)

A law $P$ on the nonnegative half-line with finite mean has survival function and first tail moment
$$
S_P(x)=P((x,\infty)),\qquad T_P(x)=\int_{(x,\infty)}u\,dP(u).
$$
On ages $x>0$ with $S_P(x)>0$, write
$$
R_P(x)=1+\frac{\mathbb E_P[X-x\mid X>x]}x
      =\frac{T_P(x)}{xS_P(x)}.
$$
The DGMRL condition is that $R_P$ be nonincreasing. This includes ages in gaps of the support. We use strict survival throughout, so the statements also apply to laws with atoms.

## 1. A fixed vector of weights

Let $P_i$ be finitely many such laws, with arbitrary overlap. Write $S_i=S_{P_i}$ and $T_i=T_{P_i}$. For $0<x<y$ define
$$
K_{ij}(x,y)=y S_i(y) T_j(x)-x S_i(x) T_j(y).
$$
For any nonnegative weights $w_i$ summing to one, **the mixture is DGMRL if and only if**
$$
\sum_{i,j} w_i w_j K_{ij}(x,y)\ge0\qquad(0<x<y). \tag{1}
$$
Indeed, both $S$ and $T$ are linear in the law. Expanding $y S(y)T(x)-x S(x)T(y)$ gives the sum. If $S(y)>0$ this is exactly the comparison $R(x)\ge R(y)$ after clearing positive denominators. If $S(y)=0$ then $T(y)=0$ too, and both terms vanish.

## 2. All weights, tested two laws at a time

**Every mixture of the family is DGMRL if and only if**, for all $i,j$ and all $0<x<y$,
$$
K_{ii}\ge0,\qquad K_{jj}\ge0,\qquad
K_{ij}+K_{ji}\ge-2\sqrt{K_{ii}K_{jj}}. \tag{2}
$$
Indices may coincide. In particular, it suffices to test all mixtures of each pair, even for an arbitrarily large finite family.

For a pair, (1) is the nonnegativity of $A s^2+E s t+B t^2$ for $s,t\ge0$, with $A=K_{ii}$, $B=K_{jj}$, $E=K_{ij}+K_{ji}$. Homogeneity removes the constraint $s+t=1$. Testing the axes gives $A,B\ge0$. The identity
$$
A s^2+E s t+B t^2=(\sqrt A\,s-\sqrt B\,t)^2+(E+2\sqrt{AB})st
$$
gives sufficiency of (2). For necessity use $s=\sqrt B$, $t=\sqrt A$ if both are positive. If $A=0$ and $E<0$, set $t=1$ and take $s$ large. Interchange the variables if $B=0$.

The key step is reducing a failure involving many weights to one involving only two. Suppose some mixture fails at $x<y$. Both tails are positive, so choose $r$ strictly between $R(x)$ and $R(y)$, in that order. Set
$$
u_i=T_i(x)-r x S_i(x),\qquad v_i=r y S_i(y)-T_i(y).
$$
The two weighted sums $\sum_i w_i u_i$ and $\sum_i w_i v_i$ are strictly negative. Any convex combination making both sums negative has positive tails at both ages, since a zero tail forces its first moment to vanish. It therefore violates (1).

Here is a direct two-dimensional argument. If some $u_i,v_i$ are both negative, the single component suffices. Otherwise choose $i$ minimizing $q=v_i/(-u_i)$ among the indices with $u_i<0$. This set is nonempty and $q\ge0$. At every index $k$ with $u_k<0$ we have $v_k+q u_k\ge0$. But the weighted sum of these expressions over **all** indices is strictly negative. Thus some $j$ has $u_j\ge0$ and $v_j+q u_j<0$, so $v_j<0$. It follows that $v_i u_j-u_i v_j<0$.

Give $i$ and $j$ the positive coefficients $u_j-v_j$ and $v_i-u_i$. The resulting two coordinate sums are **both** $v_i u_j-u_i v_j$. Divide the coefficients by their sum. This gives a two-component failure and proves (2).

## 3. Ordered supports and a sharp mean test

Let the lower law $\nu$ be supported on $[0,b]$, $b>0$. Suppose the upper law $\eta$ is DGMRL, is strictly above $b$ almost surely, and has finite mean $\mu>b$. No shape assumption on $\nu$ is needed. Give $\nu$ probability $p\in(0,1)$ and write $t=p/(1-p)$ for its odds. Let $S,T$ now refer to $\nu$ alone, and put
$$
a(x)=x(1+tS(x)).
$$
Through age $b$ the mixture has
$$
R(x)=\frac{\mu+tT(x)}{a(x)} .
$$
From $b$ on, only the upper law survives. The formulas agree at $b$ and give $\mu/b$, so the lower-interval comparison also handles all pairs crossing $b$.

For $0<x<y\le b$, if $a(x)\le a(y)$, monotonicity follows from $T(x)\ge T(y)$. In the remaining cases cross multiplication gives the exact test
$$
\boxed{\quad \mu\le
\frac{t\,[a(y)T(x)-a(x)T(y)]}{a(x)-a(y)}
\quad\text{whenever }a(x)>a(y).\quad} \tag{3}
$$
Thus the upper law affects the answer only through its mean, subject to the stated support and DGMRL assumptions. The infimum of the right sides is the sharp threshold, with no upper bound if there are no such pairs.

For later use set
$$
d=y-x,\quad \Delta=S(x)-S(y)=\nu((x,y]),\quad H=T(x)-T(y),
\quad D=1+tS(y),\quad N=\mu+tT(y).
$$
Then $x\Delta\le H\le y\Delta$ and $yS(y)\le T(y)\le bS(y)$. The comparison for this pair is equivalent to
$$
t(x\Delta N-y H D)\le d D N. \tag{4}
$$

## 4. Existence of an interior mixing weight

**Some interior weight works if and only if** there exists a finite $K\ge0$ with
$$
x\,\nu((x,y])\le K(y-x)\qquad(0<x<y\le b). \tag{5}
$$
Indeed, whenever $tK\le1$,
$$
a(y)-a(x)=dD-tx\Delta\ge d-tK d\ge0,
$$
so every sufficiently small positive weight works.

Conversely, suppose a positive finite $t$ works. We have $N-yD\ge\mu-y\ge\mu-b$, $D\le1+t$, and $N+ty\Delta\le\mu+tb$ since $T(y)+y\Delta\le bS(x)\le b$. From (4) and $H\le y\Delta$,
$$
\begin{aligned}
t x\Delta(\mu-b)
&\le t x\Delta(N-yD)\\
&\le dD(N+t y\Delta)\\
&\le d(1+t)(\mu+tb).
\end{aligned}
$$
This proves (5) with $K=(1+t)(\mu+tb)/(t(\mu-b))$.

## 5. A cutoff for convex lower distribution functions

Assume the terminal chords satisfy
$$
(b-y)\Delta\le (y-x)S(y)\qquad(0<x<y\le b). \tag{6}
$$
This holds for every convex distribution function on $[0,b]$ by the secant-slope inequality for $x<y<b$ and $F(b)=1$. The case $y=b$ is automatic. Under (6), the exact criterion is
$$
\boxed{\quad t b(\mu-b)\,\nu((x,y])\le \mu (y-x)
       \qquad(0<x<y\le b).\quad} \tag{7}
$$
Equivalently, multiply $tb(\mu-b)$ by the supremum of the interval slopes $\nu((x,y])/(y-x)$ and compare to $\mu$. Infinite supremum excludes every interior weight.

**Necessity.** Comparing $z$ with $b$ and using $T(z)\le bS(z)$ gives
$$
t(z\mu-b^2) S(z)\le \mu(b-z)\qquad(0<z<b).
$$
For fixed $0<x<y\le b$ and any $x<z<b$, two applications of (6), at $(x,y)$ and $(x,z)$, give
$$
\frac{\Delta}{y-x}\le\frac{S(x)}{b-x}\le\frac{S(z)}{b-z}.
$$
Choose $z$ sufficiently close to $b$ that $z\mu-b^2>0$. Then $t(z\mu-b^2)\Delta\le\mu(y-x)$. Let $z$ increase to $b$ to obtain (7). No density limit is involved.

**Sufficiency.** Since $H\ge x\Delta$, the left side of (4) is at most $t x\Delta(N-yD)$. The bounds on $T(y)$ give $N-yD\le(\mu-b)+(b-y)D$ and $\mu+txS(y)\le N$. Consequently
$$
\begin{aligned}
t x\Delta(N-yD)
&\le t x\Delta(\mu-b)+t x(b-y)\Delta D\\
&\le \mu d+t x d S(y)D\\
&\le dD(\mu+t x S(y))\le dDN .
\end{aligned}
$$
The second line uses (7), $x\le b$ and (6). The next uses $D\ge1$. This proves (4).

## 6. Uniform components

For $\nu=U[a,b]$, $0\le a<b$, the distribution function on $[0,b]$ is the maximum of zero and an affine function. Its largest interval slope is $1/(b-a)$, attained inside $(a,b)$. Thus the interior weights are exactly
$$
t\,b(\mu-b)\le \mu(b-a),\qquad
p\le\frac{\mu(b-a)}{\mu(b-a)+b(\mu-b)}. \tag{8}
$$
For the paper's lower $U[1,2]$ and upper $U[3,4]$, $\mu=7/2$, and (8) says $t\le7/6$, or $p\le7/13$. Equality is included. At $p=0$ and $p=1$ a single uniform remains. A uniform $U[a,b]$ has $R(x)=(a+b)/(2x)$ below $a$ and $(b+x)/(2x)$ from $a$ up to $b$, with the same value at the junction. It is DGMRL. The full answer for the example is therefore
$$
\boxed{\quad p\in[0,7/13]\ \cup\ \{1\}.\quad}
$$

### More than two ordered intervals

For clarity, the following consequence is a written application of the block calculation. Drop zero weights, and let $[a_i,b_i]$ be the remaining uniform intervals in increasing order with $b_i\le a_{i+1}$. For each $i$ before the last put
$$
Q_i=\sum_{j>i}w_j,\qquad \mu_i=\frac1{Q_i}\sum_{j>i} w_j\frac{a_j+b_j}2 .
$$
The necessary and sufficient conditions for the specified weights are
$$
w_i b_i(\mu_i-b_i)\le Q_i\mu_i(b_i-a_i)\quad\text{for every }i\text{ before the last}.
$$
Between $b_{i-1}$ and $b_i$ all earlier components have vanished and all later ones survive, taking $b_0=0$. The lower-interval formula of Section 3 holds with $t_i=w_i/Q_i$, mean $\mu_i$ and the tails of component $i$. The proof of sufficiency in Section 5 is local to this interval. Necessity only needs comparisons to $b_i$ from ages tending to $b_i$ within $(a_i,b_i)$, so it too applies within the block. The last uniform is DGMRL and the formulas agree at each common boundary. This gives one inequality per nonfinal interval, including two inequalities for three intervals.
