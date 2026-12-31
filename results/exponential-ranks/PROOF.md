# The rank of a Plackett–Luce competitor is unimodal

**Theorem.** In a finite Plackett–Luce ranking with arbitrary positive
weights, the position of any one competitor has a unimodal distribution.
Unless all weights are equal, there is either a unique most probable
position or a tie between two consecutive positions. In the equal case
the distribution is uniform.

This answers the [question on p. 2 of Dylan Ireland's paper](https://github.com/dylanireland/exponential-spacings-covariance/blob/fe7b4cff981513e1f463cc57ae44fa0c4d25e223/paper.tex).
Ireland proved unimodality through four competitors. His Theorem 4 also
shows that a general affirmative answer implies the spacings covariance
conjecture of [Khaledi and Kochar](https://doi.org/10.1017/S0269964800144055).

## A clock and its surviving opponents

Use independent exponential clocks and list their arrivals in increasing
order. The probability of a given clock ringing first is its rate divided
by the sum of all rates. Memorylessness repeats this rule after every
arrival, giving exactly the Plackett–Luce ranking.

Distinguish one clock of rate $x>0$. Write $A$ for the set of its $m$
labelled opponents, with rates $a_i>0$ that may repeat. Denote deletion
by $A-i$ and adjoining one label of rate $s$ by $A+s$. If $k$ opponents
survive when the clock rings, its position is $m+1-k$. Set
$$
 B_A(z,t)=\prod_{i\in A}\bigl(1+(z-1)e^{-a_i t}\bigr),\qquad
 F_{h,k}(A,x)=[z^k]\,(1-z)^h\int_0^\infty e^{-xt}B_A(z,t)\,dt
$$
for every integer $h\ge0$, using zero for negative indices. Write
$Q_k=F_{0,k}$. At time $t$ the generating function for the number of
surviving opponents is $B_A(z,t)$. Integrating against the density of
the distinguished clock gives
$$
 \Pr(\text{position}=m+1-k)=xQ_k(A,x).
$$
In particular the first differences of this reversed probability
sequence are $xF_{1,k}=x(Q_k-Q_{k-1})$ for $1\le k\le m$.
Reversal preserves unimodality.

We will show that the zero of each first difference is unique as the
distinguished rate varies, and that these zeros are ordered by $k$.
The difficulty is that deleting a competitor introduces another
difference. We therefore prove the ordering simultaneously for an
entire family of higher differences. To control their last zeros we
allow the coefficient of one difference to vary and use a differential
equation in the rates.

The following facts will be used repeatedly. Expanding the finite
product gives a sum of terms of the form $C/(x+\sum_{i\in J}a_i)$.
Every $F_{h,k}$ is thus real analytic at positive arguments, homogeneous
of degree $-1$ in the rates including $x$, and
$F_{h,k}=F_{h-1,k}-F_{h-1,k-1}$ for $h\ge1$. For $0\le k\le m$ its
leading term as $x\to\infty$ is
$$
 (m-k)!\, e_{m-k}(a)\,x^{-(m-k+1)} ,
$$
where $e_j$ is the elementary symmetric polynomial and $e_0=1$.
Indeed, the least power of time in the coefficient requires exactly
$m-k$ deaths. Expanding the rational functions, or integrating the
Taylor expansion at time zero, gives the next-order error uniformly
for rates in bounded sets. Finally, $F_{h,0}=Q_0>0$.

## Statement and induction

For integers $h\ge0$, real $\alpha\ge1$, and $1\le k\le m=|A|$, put
$$
 P_{h,\alpha,k}=F_{h,k}-\alpha F_{h,k-1},\qquad
 f_{h,k}=F_{h,k}/F_{h,k-1}.
$$
The ratio is used only when its denominator is positive. Thus the generating function for $P$ has multiplier $(1-\alpha z)(1-z)^h$. Write $r_{h,k}$ for the largest positive zero of $F_{h,k}$ for $h\ge1$, with $r_{0,k}=r_{h,0}=0$. The following assertions hold.

**Ratio and root.** On $x>r_{h,k}$ the ratio $f_{h,k}$ is defined and
$$
 \partial_x f_{h,k}>0\quad\text{whenever } f_{h,k}\ge 1. \tag{A}
$$
There is exactly one root $R_{h,\alpha,k}$ of $P_{h,\alpha,k}$ on that interval. It is simple with positive derivative, with negative sign before it in the interval and positive sign afterwards. In particular $R_{h,1,k}=r_{h+1,k}$.

**Comparison.** With $R_{h,\alpha,0}=0$,
$$
   R_{h,\alpha,k-1}\le R_{h,\alpha,k}.
   \tag{B}
$$
The inequality is strict unless $k\ge2$, the rates are constant, and $\alpha=1$.

Induct first on $m$, with **all** orders and parameters available on smaller sets. At a given size induct on $h$, proving (A) and the root assertion for all $k,\alpha$ before proving (B). The empty set needs no assertions. For constant rates $a$, the product formula
$$
 F_{h,k}=F_{h,0}\prod_{j=1}^k\frac{x/a-h+j-1}{j}
$$
gives $R_{h,\alpha,k}=a(h+1+k(\alpha-1))$ and verifies the assertions directly. To see the product formula, substitute $u=e^{-at}$ in the integral at
$h=0$. Its coefficient becomes
$$
 Q_k=\frac1a\binom mk\int_0^1 u^{x/a+k-1}(1-u)^{m-k}\,du .
$$
The beta integral gives $Q_k/Q_{k-1}=(x/a+k-1)/k$.
Taking successive differences gives the displayed formula for every
$h$, by the binomial recurrence. This includes the single-label base.

On $x>r_{h,k}$, the denominator is positive by earlier orders and their comparisons. For $h\ge1$ and nonconstant rates, $f$ tends to zero at the left endpoint by strict comparison. For $h=0$, $Q_k/Q_{k-1}$ at $x=0+$ need not tend to zero when $k>1$. In that case the required inequality is $Q_k(0+)<Q_{k-1}(0+)$. Indeed $Q_j(0+)$ for $j\ge1$ is the expected holding time with $j$ surviving opponents. Along each order of deaths the total surviving rate strictly decreases, so these expectations strictly increase as $j$ decreases. Also $Q_0(0+)=+\infty$. At infinity $f$ grows as a positive constant times $x$, since the leading power in the time integrand of $F_{h,k}$ is $t^{m-k}$ with positive coefficient. Thus (A) implies the root and sign assertions, also for any range of levels $\alpha$ where (A) holds at each crossing. The root increases with the level.

For $h=0$, (A) follows directly. The ratio of the time integrands for $Q_k,Q_{k-1}$ is $e_k(y)/e_{k-1}(y)$, where $y_i=1/(e^{a_i t}-1)$. This is strictly decreasing in $t$ by Newton's inequalities, since differentiation in $y_i$ has numerator $e_{k-1}(y_{-i})^2-e_{k-2}(y_{-i})e_k(y_{-i})>0$, taking $e_{-1}=0$. The derivative of the integrated ratio is minus its integrand ratio's covariance with $t$ under the normalized denominator weight, hence strictly positive. Indeed, for two independent times the product of the difference of the times and the difference of the ratios is almost surely negative, and its expectation is twice this covariance.

## A derivative consequence at any regular level

Fix $m,h,k,\alpha$ such that the root and sign assertions hold for this level and index on **all** sets of this size. We only need the comparison on smaller sets. Write $P_k=P_{h,\alpha,k}$, $K_k=P_{h+1,\alpha,k}$. For $A=B+s$ with $b=|B|=m-1$, expansion gives
$$
 P_k(A,x)=H(x)-K_k(B,x+s),\qquad H(x)=P_k(B,x).
$$
Let $R(s)=R_{h,\alpha,k}(B+s)$. It is smooth by simplicity and local uniform positivity for all sufficiently large $x$. Here $P_{h,\alpha,0}=Q_0$, and the endpoint limits are
$$
 R(0+)=R_{h,\alpha,k-1}(B),\qquad
 R(+\infty)=
 \begin{cases}R_{h,\alpha,k}(B)& k\le b,\\+\infty&k=b+1.\end{cases}
$$
At zero the limiting function is $P_{k-1}(B,x)$, positive everywhere for $k=1$. For $s$ bounded including zero, the leading small-time term has uniformly positive coefficient since the added opponent may be among the $k$ survivors. At infinity for $k\le b$, $H(x)$ and $K_k(B,x)$ have the same leading term $Cx^{-p}$ with $C>0,\ p=b-k+1$, and error $O(x^{-p-1})$. There is no escaping zero as $s,x\to\infty$, since $x(1-(1+s/x)^{-p})\ge xs/(x+s)$. For $k=b+1$, $H(x)$ is negative for every sufficiently large fixed $x$ by its leading time coefficient $-(h+\alpha)$, so the largest root escapes. In bounded cases the convergence on compact positive intervals and simplicity of the limiting largest root yield the limits.

Implicit differentiation gives
$$
 H'(R(s))=(1+R'(s))\,\partial_x P_k(B+s,R(s)).
$$
If $H'(u)\le0$ for an attained level $u$, every crossing of that level has derivative at most $-1$. Hence there is only one crossing and $R(0+)\ge u\ge R(+\infty)$. This contradicts the endpoint ordering from smaller sets, except if both endpoints equal $u$. In that case $H'(u)>0$ by simplicity at its largest root. We have proved
$$
 H'(R(s))>0,\qquad 1+R'(s)>0. \tag{C}
$$
When $k\le b$, all levels strictly between $R(s)$ and $R(+\infty)$ are attained. Consequently $H(R(s))$ has the sign of $R(s)-R(+\infty)$.

At such a regular level, for $f=f_{h,k}$ and any label $i$, the differential operator $D_i=\partial_x-\partial_{a_i}$ cancels the shifted term in the expansion. At $x=R_{h,\alpha,k}$ this gives
$$
 D_i f=H'(x)/F_{h,k-1}(A,x)>0,\qquad B=A-i. \tag{D}
$$

## Compactness of possible failures of (A)

Take $h\ge1$. We show that if there are points with $x>r_{h,k}$, $f\ge1$ and $f_x\le0$, their levels attain a finite maximum. By homogeneity set $x=1$. From any sequence of such points take a subsequence for which the rates converge in $[0,\infty]$. Let $s$ be the number tending to zero, $C$ the set of $c$ finite positive limiting rates, and all others tend to infinity. The integrated coefficients $F_{u,j}$ converge to $F_{u,j-s}(C,x)$ locally in $C^2$ for $x>0$, by dominated convergence in time. The limiting generating polynomial acquires a factor $z^s$. At $x=1$ every coefficient with $0\le u\le h,\ 0\le j\le k$ is nonnegative before and after passing to the limit by the earlier comparisons and root assertions.

If $s\ge k$, put $q=s-k$ and denote the slow rates by $S$. Divide $F_{h,k}$ by $e_q(S)$ and $F_{h,k-1}$ by $e_{q+1}(S)$. Their respective local $C^1$ limits are
$$
 M_q(x),\ M_{q+1}(x),\qquad
 M_j(x)=\int_0^\infty t^j e^{-xt}\prod_{a\in C}(1-e^{-at})\,dt.
$$
Indeed at least $q$ of the slow opponents must die for the first coefficient. The exactly $q$ term has slow death probability asymptotic to $t^q e_q(S)$ for fixed $t$, with no contribution from positive powers of the other factors. Terms with $\ell>q$ deaths are bounded before division by $t^\ell e_\ell(S)$ times a fixed constant, and $e_\ell(S)/e_q(S)\to0$. The same argument works with $q+1$. The derivative of $M_q/M_{q+1}$ is strictly positive by strict Cauchy–Schwarz, excluding such a sequence.

If $k>s+c$, the limiting $F_{h,c+1}(C,1)$ must be nonnegative. But
$$
 F_{h,c+1}(C,1)=-\sum_{u=0}^{h-1}F_{u,c}(C,1)<0
$$
by the order recurrence and $Q_c(C,1)>0$. Thus $1\le l=k-s\le c$.

Now $1\ge r_{h,l}(C)$, since the simple largest root on the limiting set persists nearby under convergence on compact intervals. If the limit denominator $F_{h,l-1}(C,1)$ is positive, the limit numerator is positive as well, and $1>r_{h,l}(C)$. If $c<m$ this contradicts (A) on the smaller set. If $c=m$ we have an actual point of failure with convergent finite levels.

A zero denominator requires $l\ge2$ and $1=r_{h,l-1}(C)=r_{h,l}(C)$, hence constant rates $a$ on $C$. Near $x=1$ factor the numerator and denominator in the sequence as
$$
 (x-u_n)U_n(x),\qquad (x-v_n)V_n(x)
$$
using the unique nearby simple roots of the two functions. Both roots tend to $1$, and $v_n\le u_n<1$. To see they are the largest roots, the earlier comparisons place both largest roots below $1$, and each is at least its nearby root. Local $C^2$ convergence gives local $C^1$ convergence of the divided factors, by integrating the first derivatives along the segments from the roots. Thus $U_n/V_n$ converges locally in $C^1$ to $(x/a-h+l-1)/l$, strictly positive and strictly increasing near $1$. The factor $(x-u_n)/(x-v_n)$ is positive and nondecreasing at $1$, again contradicting $f_x\le0$. This proves the claimed compactness and attainment.

## The elliptic argument

Suppose a maximum failure level $\alpha_*\ge1$ exists, and let $p=(x,a_1,\dots,a_m)$ be a point attaining it. In this section $f=f_{h,k}$. The derivative $f_x(p)$ must be zero, since a negative derivative would persist at a slightly smaller $x$ with larger $f$. At every level $\alpha>\alpha_*$, all crossings on $x>r_{h,k}$ are simple and upward for all sets of this size, hence unique there. Consequently (D) holds on the open region $x>r_{h,k},\ f>\alpha_*$.

Each $F=F_{u,j}$ is rational and analytic at positive arguments. The expansion on deleting one label gives $F_{a_i a_i}=F_{x a_i}$. Differentiating the degree $-1$ Euler identity in $x$ therefore gives
$$
 L F=0,\qquad L=x\partial_{xx}+\sum_i a_i\partial_{a_i a_i}+2\partial_x.
$$
Writing $G=F_{h,k-1}$, we have $L(fG)=LG=0$. Hence $f$ solves an elliptic equation with the same second-order part as $L$, analytic first-order coefficients and no zeroth-order term. Explicitly,
$$
 L f+2G^{-1}\left(xG_x f_x+\sum_i a_iG_{a_i}f_{a_i}\right)=0.
$$

Let $T$ be the first nonzero homogeneous Taylor term of $f-\alpha_*$ about $p$, of degree $n\ge1$. It exists since $f$ is nonconstant in $x$. It is harmonic for the constant-coefficient operator
$$
 L_p^0=x(p)\partial_{xx}+\sum_i a_i(p)\partial_{a_i a_i}
$$
by taking the lowest degree in the equation (automatic for $n=1$). After a linear rescaling, the mean value property shows $T$ takes both signs. In particular $p$ is approached from $f>\alpha_*$. The condition $x>r_{h,k}$ is open by simplicity of the largest root and locally uniform positivity at large $x$. Thus (D) gives $D_i f(p)\ge0$ for all $i$. By homogeneity,
$$
 \sum_i a_i D_i f=(x+\sum_i a_i)f_x.
$$
All $D_i f(p)$ therefore vanish, so $n\ge2$.

For every direction $v$ with $T(v)>0$, (D) along $p+\epsilon v$ implies $D_iT(v)\ge0$ for each $i$. If $n$ is even, $D_iT$ is odd and vanishes on this symmetric open set, hence identically. If $n$ is odd, $D_iT$ is even and nonnegative on both sign regions of $T$, hence everywhere. It is harmonic for $L_p^0$ and homogeneous of positive degree, so again vanishes identically by the mean value property. Thus $T$ depends only on the sum of its coordinates. A nonzero power of that sum of degree $n\ge2$ cannot be harmonic for $L_p^0$. This contradiction proves (A).

## Comparison at a tie

Fix $1\le k<m$, put $g=R_{h,\alpha,k}(A)$, and assume the rates are nonconstant. Write
$$
 t_i=P_{h,\alpha,k}(A-i,g)=P_{h+1,\alpha,k}(A-i,g+a_i).
$$
For the smaller set $B=A-i$ write $u=R_{h,\alpha,k}(B)$ and $v=R_{h+1,\alpha,k}(B)$. We have $u\ge r_{h+1,k}(B)$ since $\alpha\ge1$. Moreover
$$
 P_{h+1,\alpha,k}(B,u)=-P_{h,\alpha,k-1}(B,u)\le0
$$
by (B) on $B$, including index zero. Hence $u\le v$, with strict negativity of $P_{h+1,\alpha,k}(B,\cdot)$ on $(u,v)$.

If $t_i\ge0$, the sign consequence of (C) gives $g\ge u$, hence $g+a_i>u$ and $g+a_i\ge v$, with equality precisely if $t_i=0$. If $t_i<0$, then $g+a_i<v$. For $a_i<a_j$, (C) on the smaller sets at order $h+1$, varying the rate added to $A-i-j$, gives
$$
 R_{h+1,\alpha,k}(A-i)+a_j>
 R_{h+1,\alpha,k}(A-j)+a_i.
$$
Thus $t_i\ge0$ and $t_j\le0$ cannot occur in this order. Equal rates give equal $t_i$.

Time integration by parts and differentiation in $z$ give
$$
 \sum_i a_i t_i=0,\qquad
 (k+1)P_{h,\alpha,k+1}(A,g)=\sum_i t_i-\alpha F_{h+1,k}(A,g).
$$
Indeed the time derivative acts on the opponent factors and the initial coefficient vanishes for $k<m$. For the second identity apply $(1-z)\partial_z$ to the generating function. The opponent terms are $t_i-P_{h,\alpha,k}(A,g)=t_i$, and differentiating the multiplier gives $-hP_{h,\alpha,k}-\alpha F_{h+1,k}$ at index $k$. At the tie $F_{h+1,k}=(\alpha-1)F_{h,k-1}\ge0$.

The $t_i$ cannot all vanish, and every positive term has strictly larger rate than every negative term. Choosing a positive cut $c_0$ between the two groups gives $\sum_i(a_i-c_0)t_i>0$, hence $\sum_i t_i<0$. Thus $P_{h,\alpha,k+1}(A,g)<0$. Positivity at infinity implies $R_{h,\alpha,k+1}(A)>g$, closing the induction.

## Reading the rank distribution

For $h=0,\alpha=1$, (A) says that $Q_k-Q_{k-1}$ changes from
negative to positive precisely at $R_{0,1,k}$ as $x$ increases.
By (B), for fixed $x$ these differences are positive for an initial
segment of indices, possibly zero at the transition, then negative.
If the opponent rates are not all equal, (B) is strict and at most
one difference can vanish. If they are all $a$, all thresholds are
$a$, so the sequence is strictly monotone unless $x=a$, when it
is constant. The case of no opponents is immediate. This proves the
theorem. $\square$
