# Omitted triples on seven points, lengths 5 through 8

This proves the five- through eight-draw cases of the question in [Zderzhikov and Shabanov, §8](https://arxiv.org/pdf/2611.38970v1#page=38). The [longer lengths](MIDDLE.md) use the same normalization.

**Theorem.** For $k=5,6,7,8$, put
$$
 t=k-1,\qquad a=\frac{4\cdot3^k-6\cdot2^k+4}{4^k},\qquad U=1+a^{-1/t}.
$$
The largest probability of collecting all seven points by draw $k$, when independent identically distributed triples are omitted, is $1-U^{-t}$. The unique maximizing law up to permutation puts probability $1/U$ on one triple and divides the rest equally over the four triples in its complement.

## Setup

Scale the measure to total mass $U$. For $S\subseteq[7]$, write $F_n(S)$ for the product mass of $n$-tuples of triples whose intersection meets $S$. We minimize $F=F_k([7])$ on a compact simplex, since the probability of failure is $F/U^k$.

First suppose one triple has mass $z$ and the remaining triples are in its four-point complement. Then $F\ge z^k+a(U-z)^k$. Indeed only tuples staying on one side can fail. On the four-point side the labels are the excluded points. Success there means seeing all four labels, with conditional failure $a$ at uniform weights by inclusion-exclusion. Uniform labels uniquely maximize success for positive total mass. Zero weights preclude success, and averaging two unequal positive weights strictly helps by conditioning on positions assigned to that pair and all other labels. When both other labels occur and the pair has $j\ge2$ positions, the conditional probability to see both is $1-u^j-(1-u)^j$ at relative weight $u$, uniquely maximized at $1/2$. The scalar minimum is $U$, uniquely at $z=1$, by strict convexity and $a(U-1)^t=1$.

Take a global minimizer. Transfers between positive triples give a common value $F_t(T)=K$ on every support triple $T$, since the derivative in a coordinate is $k F_t(T)$. Averaging gives $K=F/U\le1$. For marginal masses $p_j$ and pair masses $q_{jl}$, this implies
$$
 p_j\le1,\qquad p_j^t+p_l^t-q_{jl}^t\le1\quad(q_{jl}>0). \tag{1}
$$
These follow by counting one or two common-point events on a support triple.

## At most three neighbors

Choose $i$ with $p_i=m$ maximal. Then $3U/7\le m\le1$. Let $D=\{j\ne i:q_{ij}>0\}$, $d=|D|\ge2$. The incident pair masses sum to $2m$. Put
$$
 f(s)=(1-m^t+s^t)^{1/t},\qquad r=(2m^t-1)^{1/t}.
$$
The scalar checks below verify $3r>2m$ and
$$
 5m+f(2m-2r)+f(0)<3U. \tag{2}
$$
By (1), $p_j\le f(\min(q_{ij},r))$ for $j\in D$, using $f(r)=m$. The capped arguments have sum at most $2m$. For $d\ge4$ their vector is weakly majorized by $(r,r,2m-2r,0,\ldots,0)$, meaning that each decreasing partial sum is bounded by its counterpart. The increasing convex function $f$ therefore gives
$$
 3U\le (7-d)m+2m+f(2m-2r)+(d-3)f(0)
 \le 5m+f(2m-2r)+f(0),
$$
contradicting (2). Here and below the convex comparison follows by summing positive parts $(s-c)_+$ using the partial sums, then approximating an increasing convex function by piecewise linear ones.

If $d=2$, the sole triple through $i$ saturates both neighbors' marginals, and the initial optimization applies. Hence consider $d=3$.

## The three-neighbor case

Name the neighbors $1,2,3$ with incident masses
$$
 a_1=m-x,\qquad a_2=m-y,\qquad a_3=x+y,\qquad
 0\le x\le y,\quad x+2y\le m.
$$
Thus the masses of $i23,i13,i12$ are $x,y,m-x-y$, respectively. Write $R$ for the three remaining points, $n=U-m$, $r_j=p_j-a_j$ for $j=1,2,3$, and $Z=\sum_{s\in R}p_s$. All triples through $i$ miss $R$.

**Claim.** Neither 1 nor 2 occurs with a point of $R$. We give the inequalities for a small interval proof of this claim. Suppose such a contact exists.

First, $p_j\le\min(m,f(a_j))$. A stronger joint bound on $p_1,p_2$ comes from $i12$, which is positive since $m-x-y\ge m/3$. Its common-point mass is
$$
 K=m^t+p_1^t+p_2^t-a_1^t-a_2^t-q_{12}^t+(m-x-y)^t.
$$
Since $q_{12}\le m-x-y+r_1\le m-y$, we obtain
$$
 p_1^t+p_2^t\le J=1+(m-y)^t-\Delta,\quad
 \Delta=m^t-(m-x)^t-(m-y)^t+(m-x-y)^t. \tag{3}
$$
The mixed difference $\Delta$ increases in each variable, by integrating $t(t-1)(m-u-v)^{t-2}$ over $0\le u\le x,0\le v\le y$. Thus $p_1+p_2\le 2(J/2)^{1/t}$. If a lower bound $b\le a_1$ exceeds $(J/2)^{1/t}$, the sharper upper bound is $b+(J-b^t)^{1/t}$, by monotonicity on that side of the maximum. A negative radicand excludes the box.

Let $P$ upper bound $p_1+p_2$, let $A$ upper bound both $p_1,p_2$, let $C$ upper bound $p_3$, and let $H$ upper bound both $r_1,r_2$. Write $h$ for an upper bound on $r_1+r_2$. Then $Z\ge3U-m-P-C$. The assumed contact of $j\in\{1,2\}$ with $s\in R$ has $q_{js}\le r_j$, so by (1)
$$
 p_j+p_s\le 2((1+H^t)/2)^{1/t}.
$$
Consequently the average of the two largest marginals in $R$ is at least
$$
 l=\max\left(\frac Z3,\frac{3U-m-C-A-2((1+H^t)/2)^{1/t}}2\right). \tag{4}
$$
In (4) the second bound is obtained by retaining the two points other than $s$. Either $Z>3m$ or $l>m$ already suffices for contradiction.

If $Z>2n$, then $R$ itself has positive mass and $F_t(R)\le1$. Write $v$ for the mass of $123$, and $s_j$ for the mass of triples whose intersection with $R$ is just $j\in R$. Such triples contain 1 or 2, and $123$ contains both. Thus
$$
 2v+\sum_{j\in R}s_j\le r_1+r_2\le h.
$$
For two points $u,w$ of $R$, with third point $j$, inclusion-exclusion among draws avoiding $i$ gives
$$
 q_{uw}=p_u+p_w-n+v+s_j. \tag{5}
$$
In particular, for the two largest marginals in $R$ with average $b$, the pair mass is at most $\min(b,2b-n+h)$. By (1) and convexity this implies
$$
 2l^t-\min(l,\max(0,2l-n+h))^t\le 1. \tag{6}
$$
Indeed the left side increases in $l$, as is seen by differentiation on each of its three pieces.

For a second test put $B=3m-U=2m-n$, $W=B+h$, $L=B+\min(r_1,h/2)$. By (5) the descending sums of one, two, and three pair masses in $R$ are at most $W,W+L,W+2L$, since $v\le\min(r_1,h/2)$. Each mass is also at most $m$. Therefore the following three numbers weakly majorize these pair masses, whether or not they are displayed in decreasing order.
$$
 \min(W,m),\qquad L+\max(0,W-m),\qquad L.
$$
Their first two entries sum to $W+L$, and their first entry suffices for the largest mass. Applying the power function, and dropping the nonnegative triple term from inclusion-exclusion for $F_t(R)$, gives
$$
 3(Z/3)^t\le1+\min(W,m)^t+(L+\max(0,W-m))^t+L^t. \tag{7}
$$
One can use any upper bounds on $W,L,m$ in this partial-sum argument, using the same upper bound on $m$ in both appearances. The finite check below excludes every contact by (3)–(7). This proves the claim.

## Two four-point sets sharing a point

All positive triples now belong either to $i123$ or to $R\cup\{3\}$. These two families are disjoint. Call 3 the shared point and the three other points in each set its core. If the shared point occurs on only one side (or neither), the initial optimization applies. Suppose it occurs with positive mass on each side.

For tuples using both sides, failure means all draws contain the shared point. Thus, with side masses and each side's mass through the shared point fixed, we may uniformly divide the latter mass among the three possible triples on that side. This only improves or preserves success within each side by label averaging, and leaves mixed tuples unchanged. The resulting law is still a minimizer. Both core triples must be positive. Otherwise every tuple within the side with zero core mass already fails, and shifting some of that side's mass to its core strictly lowers mixed failure without increasing either within-side failure. The strict decrease follows since the mixed failure mass at positive shared masses $b,c$ is $(b+c)^k-b^k-c^k$.

On one side let $p$ be a core point marginal, $v$ the mass of each of the three triples containing the shared point, and $s=v/p\in(0,1/2)$. The core triple has mass $p-2v$, the side has mass $p+v$, and the shared point has total marginal $P_*$ across both sides. On the core triple and on a triple containing the shared point, stationarity respectively gives
$$
 K=3p^t-3(p-v)^t+(p-2v)^t,\qquad
 K=2p^t+P_*^t-(p-v)^t-2(2v)^t+v^t.
$$
Define
$$
 J(s)=3-3(1-s)^t+(1-2s)^t,\quad
 \Phi(s)=1-2(1-s)^t+(1-2s)^t+2(2s)^t-s^t.
$$
Then $K=p^t J(s)$, $P_*^t=p^t\Phi(s)$. The ratio $\Phi/J$ is strictly increasing. To see this, substitute $s=z/(1+2z)$, multiply both polynomials by $(1+2z)^t$, and compare their coefficients. The denominator has positive coefficients. The numerator-to-denominator ratios in degrees $0,1$ are zero, in $2\le j<t$ they are
$$
 \frac{2^j-2}{3(2^j-1)},
$$
and at degree $t$ the ratio is one. These increase strictly from degree one onward, so pairing terms of opposite orders in the quotient derivative gives strict positivity for $z>0$.

Hence the two sides have equal $s$, then equal $p$ and $v$. Thus $\Phi(s)=(6s)^t$ and $p=U/(2(1+s))$. Necessarily $s<1/6$. Indeed the transformed numerator above divided by $(6z)^t$ is strictly decreasing, and $\Phi(1/6)<1$ by $4^t+2\cdot2^t<2\cdot5^t$. Finally $J(s)/(1+s)^t$ is nonincreasing, since its derivative has the sign of
$2(1-s)^{t-1}-(1-2s)^{t-1}-1\le0$ by convexity. Therefore
$$
 K\ge (U/14)^t(3\cdot6^t-3\cdot5^t+4^t)>1,
$$
where the strict scalar test is checked below. This contradicts stationarity, completing the proof.

## Exact finite verification

All masses in the code are scaled by $N=10^6$. The integers U and V enclose the true scaled total. Every root is rounded up to an integer by binary search using only exact integer power comparisons. The first loop covers $m\in[3U/7,1]$ in unscaled notation and proves (2) by monotonicity on each interval. The remaining recursion uses **closed** boxes for $(m,x,y)$, with uppercase letters M,X,Y for upper endpoints. The endpoints enclose arbitrary reals. It trims only by $x\le y,\ x+2y\le m$, and the two children share their midpoint.

For clarity, $f(m-u)^t=1-m^t+(m-u)^t$ decreases in both $m,u$. The excess bound $\min(u,f(m-u)-(m-u))$ decreases in $m$ and increases in $u$, since $0\le f'\le1$ at fixed $m$. This gives A,B,C for the three marginal bounds and E,H for the first two excess bounds, with $A\ge B$ and $H\ge E$. The variable gap is a lower bound on $\Delta$, so J bounds (3) from above. P is an upper bound, Z and l are lower bounds, h is an upper bound, d bounds $n-h$ from below, and base bounds $2m-n$ from above. Thus each return certifies an empty box or a strict contradiction. The recursion has no acceptance by small width. Run [short.py](short.py) with Python 3.10 or later.

The output gives the length, the two integer bounds on the scaled total, and the number of visited boxes.

```
5 2069044 2069045 485
6 2100632 2100633 5339
7 2127283 2127284 2671
8 2149503 2149504 1869
```
