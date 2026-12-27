# Seven coupons with triples drawn, eight draws

**Theorem.** For eight iid draws of a three-element subset of seven coupons, the unique maximizing law up to permutations draws some fixed triple A with probability $h=x/(1+x)$ and each of the four triples disjoint from A with probability $(1-h)/4$. Here x is the unique positive solution of
$$
 3[(x+1/4)^7-x^7]=1-4^{-7}.
$$
The optimum probability of covering all seven coupons is $1-f(x)$ where
$$
 f(x)=\frac{1+4[(x+1/4)^8-4^{-8}]-3x^8}{(1+x)^8}.
$$

This addresses the drawn-triple case of [Zderzhikov–Shabanov, §8](https://arxiv.org/pdf/2611.38970v1#page=38). The proof is independent of any support restriction. It uses the exact rational checks in [draw8.py](draw8.py). All decimals are exact.

## Normalization

Represent outcomes by their **omitted four-sets**. Scale the probability law by $U=1.546$ and use product masses. Write $F_n(S)$ for the mass of n-tuples on which at least one point of S is omitted throughout. Let $F=F_8([7])$.

For the proposed law, success needs at least one A and at least two distinct other triples. Counting the remaining sequences gives the failure probability f above. The rational trial $x=.617$ satisfies $U^7f(x)<1$. Fix a global minimizer by compactness, so $F<U$. The partial derivatives on supported omitted sets D are $8F_7(D)$, equal by transfers. Averaging implies $F_7(D)=F/U<1$ there. Let $p_i,q_{ij},w_{ijl}$ be the one-draw omission masses of the indicated points together. Every positive marginal occurs on some support set. Hence
$$
 \sum p_i=4U,\qquad 4U-6\le p_i\le1.
$$

Put $w=\max w_{ijl}$ and choose A attaining w, with complement B. We use $W=.634$, $R=.75$, $H=.875$.

## Comparing the two blocks

Write $u=\sum_{i\in A}p_i/3$ and $v=U-3u/4$, the mean omission marginal in B. Let y be the mass of omitting exactly B. Write $s_i$ for the mass of outcomes omitting exactly i points of A for $i=1,2$. Then
$$
 3(u-w)=s_1+2s_2,\quad y=U-w-s_1-s_2,\quad
 z=w+s_2,\quad w\le z\le(3u-w)/2,\quad y=U+w+z-3u.
 \tag{1}
$$

Let X and Y count common omissions in A and B on eight draws. On $X=0$, use $\mathbf{1}_{Y>0}=Y-(Y-1)_+$. On $X>0$ no draw can omit exactly B, so the product integral of $Y\mathbf{1}_{X>0}$ is at most $\sum_{j\in B}(p_j-y)^8$. By convexity of $p^8-(p-y)^8$ on $p\ge y$,
$$
 F\ge F_8(A)+4[v^8-(v-y)^8]-E,\qquad E=\int (Y-1)_+. \tag{2}
$$
If $Y\ge2$ no draw can omit all A. If $Y=4$ every draw omits B. Consequently
$$
 E\le 2(U-w)^8+y^8. \tag{3}
$$
Here is a second bound using the maximality of w:
$$
 E\le (U-w)^8+w^8+\max(y,2U-3u)^8. \tag{4}
$$
Indeed write $y+r_j$ for the omission mass of the triple $B\setminus\{j\}$. Then $0\le r_j\le w-y$ and $\sum_jr_j=s_1$ exactly. Counting $Y=2,3,4$ gives
$$
 E\le (U-w)^8+\sum_j(y+r_j)^8-2y^8.
$$
If $s_1\le w-y$, concentrating the increments on one entry by convexity bounds the last two terms by $w^8+y^8$. Otherwise concentrate $w-y$ on one entry and all remaining increments on a second, relaxing the second cap if necessary. This vector dominates the original in every sorted partial sum. The resulting bound is $w^8+(2y+s_1-w)^8$, and $2y+s_1-w=2U-3u$ by (1).

Two lower bounds for the A term will be useful. First,
$$
 F_n(A)\ge3u^n-z^n-w^n\qquad(n=7,8). \tag{5}
$$
Each pair in A has omission mass w plus an increment, and the three increments sum to $s_2$. Concentrate the increments on one pair by convexity and use inclusion-exclusion and Jensen. Since some support set contains A whenever $w>0$, we also have $F_7(A)<1$ in that case.

Second, with $c=15/8$ and $C=33/25$,
$$
 F_8(A)\ge c u^8-C w^8. \tag{6}
$$
Label the points so their pair masses on 12, 13, 23 are $w+a,w+b,w+d$, with a largest. By inclusion-exclusion, $p_1\ge w+a+b$, $p_2\ge w+a+d$, and
$$
 (w+a+e)^8-(w+a)^8\ge(w+2e)^8-(w+e)^8\qquad(e=b,d),
$$
the loss from $(p_1^8+p_2^8)/2+p_3^8$ to $F_8(A)$ is at most the average over $e=b,d$ of $3(w+e)^8-(w+2e)^8-w^8$. Differentiating gives a maximum over $e\ge0$ of $w^8[(3/2)(2-(3/2)^{1/7})^{-7}-1]\le Cw^8$. The weighted sum is at least $(3u)^8/(2\cdot2^{1/7}+1)^7\ge c u^8$ by Hölder. Both scalar constants are checked rationally.

### Large intersection, $w\ge H$

Compare to the proposed law drawing A with mass $U-u$ and each other triple with mass $u/4$, with failure mass
$$
 u^8+4[v^8-(u/4)^8]-3(U-u)^8.
$$
The inequality $\mathbf{1}_{X>0}\ge(X-\mathbf{1}_{X=3})/2$ gives $F_8(A)\ge(3u^8-w^8)/2$. Also $y\le U-u$ and $v-y\le u/4+2(u-w)$ by (1). Use (2) and (3) and bound power differences by derivatives. The original failure minus the displayed value is at least
$$
 8(u-w)[H^7/2-8(9/4-2H)^7-2(U-H)^7].
$$
The bracket is strictly positive. Thus $u=w$, which by (1) excludes split outcomes. At fixed $0<u<U$ uniform weights for the triples in B are uniquely optimal. Conditional on the positions of the draws in B with at least one A and at least two other draws, the conditional failure is a sum of powers of the four conditional weights, uniquely minimized by uniformity. Such positions have positive probability. Finally the derivative of $f(h/(1-h))$ with respect to h divided by $8(1-h)^7$ equals $3[(x+1/4)^7-x^7]-(1-4^{-7})$. It increases strictly from negative to positive, giving the stated optimum.

### Intermediate intersection, $R\le w\le H$

By (1), $v-y\le 9u/4-2w$ and $y\le U+w/2-3u/2$. Substitution in (2), (3), (6) contradicts $F<U$ by the following test. For $w=R,H$ and every $R\le u\le1$,
$$
 c u^8-Cw^8+4[v^8-(9u/4-2w)_+^8]-2(U-w)^8-(U+w/2-3u/2)^8>U.
$$
The left side is concave in w. Here and below $r_+=\max(0,r)$.

### Intermediate intersection, $W\le w\le R$

Set
$$
 G(u,w,z)=4[v^8-(v-y)_+^8]-(U-w)^8-w^8-\max(y,2U-3u)^8
$$
where $y=U+w+z-3u$. The maximum is positive for $u\le1$. Equations (2) and (4) give $F\ge F_8(A)+G$. For each fixed u, G is concave jointly in w and z.

If $z\ge u$, use (6). Check
$$
 c u^8-Cw^8+G(u,w,z)>U
$$
for $W\le u\le1$, $w=W,R$, and $z=u,(3u-w)/2$. This suffices by concavity, first interpolating in w after each affine substitution for z, then in z.

If $z\le u$, use (5). At $z=u$ its right side for eight draws is $2u^8-w^8$, larger than the right side of (6). For the other endpoint use $z=w$ when $u\le.9$ and $z=.8$ when $u\ge.9$. Indeed $3(.9)^7-R^7-(.8)^7>1$ so (5) and stationarity force $z>.8$ for $u\ge.9$. The checker verifies
$$
 3u^8-z^8-w^8+G(u,w,z)>U
$$
at $w=W,R$ and those other endpoints on their respective u intervals. Concavity again suffices, yielding a contradiction.

## Small intersection, $w\le W$

Choose a pair P with largest joint omission mass a, then a pair Q of largest joint omission mass b among the remaining five points. Let J be the final three points. Ties are arbitrary. Write m for the triple omission mass of J.

### Removing one pair

Consider removing pair $i,i'$ of mass d from the current set of points, leaving T. Let $r_j=w_{ii'j}$ for $j\in T$. The decrease of $F_8$ on removing the pair is at least
$$
 p_i^8+p_{i'}^8-d^8-\sum_{j\in T}(q_{ij}^8+q_{i'j}^8-r_j^8).
$$
Use the union bound over j for the overlap with T and inclusion-exclusion within the pair. Thus the cost against the eighth power of one endpoint's marginal p is
$$
 d^8/2+\sum_{j\in T}(q_{ij}^8-r_j^8/2),\qquad
 q_{ij}\le\min(d,p-d+r_j),\qquad \sum r_j\le2d. \tag{7}
$$
These constraints follow from greediness, intersection and the two further omissions available.

We give upper bounds $K_n(p,d)$ on (7) with the following lists of caps for the decreasingly sorted $r_j$. A list of length five allows padding the three entries of Q by zeros.
$$
\begin{array}{c|c}
 n & \text{caps}\\\hline
 5 & W,W,W,W,W\\
 1 & W,.5,.5,.5,.5\\
 -1 &.466,.466,.466\\
 0 &.416,.416,.416
\end{array}
$$
If $2d\le p$ use $K_n=11d^8/2$. Otherwise put $x=p-d$. Reduce each cap to its minimum with $2d-p$. Clipping any larger entry in (7)'s bound increases or preserves that bound, since $\min(d,x+r)^8-r^8/2$ decreases above the cutoff. Fill the reduced caps in order with total budget $2d$, leaving unused surplus if any. For the filled entries $e_j$ set
$$
 K_n(p,d)=d^8/2+\sum_j[(x+e_j)^8-e_j^8/2].
$$
This is valid because the summand is increasing and convex and the filled vector dominates each feasible vector in all decreasing partial sums.

At least one removal admits list 1, and both allow list 5. Indeed, suppose Q has two extensions by distinct $j,l\in J$ of masses above $.5$. Each of the four points in $Q\cup\{j,l\}$ belongs to one such heavy triple. For any of these points s, the event of omitting P together with s is disjoint from the event of omitting the heavy triple containing s, since together they require five omissions. Both events omit s of marginal at most one. This leaves at most one extension of P with mass above $.5$.

The following further constraint couples the two removals to the residual triple:
$$
 r_j\le U-a-m\quad\text{at the removal of Q for every }j\in J. \tag{8}
$$
Indeed the events of omitting P, omitting Q together with j, and omitting J are pairwise disjoint, since every two require at least five omissions. Thus when $m\ge M=.38$, Q admits list $-1$ for $a\ge.70$ and list 0 for $a\ge.75$.

### The last three points

Use Bonferroni on J. For any pair there of mass e let p be the marginal of the opposite point. We have $e\le b\le a$ and $a+b+e\le2U-p$. Indeed the mass of drawing both points of a pair is U minus their two omission marginals plus their joint omission mass. For three disjoint pairs the events of drawing both members are disjoint, so summing gives the claim.

When $m\le M$, take a largest pair in J, of mass c. Each other pair shares an endpoint with that pair. If the endpoint has marginal p, the other pair's mass is at most
$$
 \min(c,(p+M-c)_+). \tag{9}
$$
This follows by intersecting the two pair events. This time charge each of these other two pairs to its shared endpoint, and half the cost $c^8$ to each endpoint.

### Scalar tests

Let $L=5/2$ and $g(p)=p^8-Lp$. Partition $[0,1]$ at the following integers divided by 1000:
```
0 600 680 700 720 740 750 755 760 765 770 775 780 785 790 795
800 810 820 840 850 860 870 880 890 900 910 920 940 1000
```
Take consecutive-endpoint intervals $I=[a_0,a_1]$ and $D=[b_0,b_1]$ containing a and b with $b_0\le a_0$. Define
$$
 A_n(I)=\min_{d\in I,\ d\le p\le1}\{g(p)-K_n(p,d)\},
 \qquad T_0=\min_{0\le p\le1}g(p).
$$
The baseline contribution from both removed pairs after subtracting the linear terms is at least
$$
 P_0=2\min\{A_1(I)+A_5(D),\ A_5(I)+A_1(D)\}.
$$
When $m\ge M$, let $P_1=P_0$ if $a_0<.70$. Otherwise set $P_1=\max(P_0,2[A_5(I)+A_n(D)])$ with $n=0$ for $a_0\ge.75$ and $n=-1$ otherwise. This uses (8).

For J the baseline bound after subtracting linear terms is, with $s=a_0+b_0$,
$$
 S_0=3\max\left\{T_0-b_1^8,\
 \min_{4U-6\le p\le1}\left[g(p)-\min((2U-p)/3,(2U-p-s)_+)^8\right]\right\}.
$$
For $m\le M$ use (9) to improve this to
$$
 S_1=\max\left\{S_0,\ T_0+2\min_{0\le p\le1,\ 0\le c\le b_1}
 [g(p)-c^8/2-\min(c,(p+M-c)_+)^8]\right\}.
$$
For every interval pair the checker verifies both
$$
 4UL+P_0+S_1>U,\qquad 4UL+P_1+S_0>U.
$$
Use the first for $m\le M$ and the second for $m\ge M$. Since $\sum p_i=4U$, this forces $F>U$ and finishes the proof.

## Exact verification

Run `python3 -IB draw8.py` with the standard library. The checker splits the cap allocation into convex polygons by exact affine comparisons in $(p,d)$, triangulates by a fan, and similarly splits (9) in $(p,c)$. In the singleton bound it clips the breakpoints $2U-3s/2$ and $2U-s$ to the marginal interval.

For the three-entry lists, the bound at $2d=p$ can be read from either closed piece. The looser value $11d^8/2$ is covered by the low-side polygon. Only the bin $[0,.6]$ meets this line since $p\le1$, and it includes the entire low-side triangle. On the upper side the limiting value $7d^8/2$ is also a valid bound there.

On each triangle or interval all power bases are nonnegative affine functions. In the intermediate tests, any positive part or maximum inside a subtracted power can first be bounded above by its chord on the full u interval. The routine `lower` uses a tangent for each positive term and affine interpolation through the vertices for each negative term. The sum is affine so its minimum is at a vertex. The code scales the vertices by a common denominator with a factor $2^{18}$, ensuring exact midpoints through the allowed subdivision depth. Rounding the tangent location down is harmless. Every terminal region contributes a lower bound to the minimum, so the stopping heuristic affects only tightness.
