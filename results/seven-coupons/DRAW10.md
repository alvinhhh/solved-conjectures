# Seven coupons with drawn triples, horizons 10 through 12

**Theorem.** For $k=10,11,12$ the unrestricted maximizing iid law on drawn triples in [Zderzhikov–Shabanov §8](https://arxiv.org/pdf/2611.38970v1#page=38) is unique up to permutations. It draws one triple A with probability $h=x/(1+x)$ and each of the four triples disjoint from A with probability $(1-h)/4$. With $t=k-1$, x is the unique positive solution of
$$
 3[(x+1/4)^t-x^t]=1-4^{-t}.
$$
The maximum success probability is $1-f(x)$ where
$$
 f(x)=\frac{1+4[(x+1/4)^k-4^{-k}]-3x^k}{(1+x)^k}.
$$

All decimals below are exact. Numerical inequalities are proved by [draw10.py](draw10.py) using only rational and integer operations. The main steps are to bound the contribution of three common omissions inside a four-point block, then to use the fact that two greedy pairs cannot both have two large triple intersections with later points.

## Stationarity

Use **omitted four-sets** as outcomes and scale to total mass U. The checker picks $3/2<U<7/4$ such that $U^k f(x_0)\le U$ at a rational trial parameter $x_0>0$. Indeed for the proposed law success requires drawing A at least once and at least two distinct triples outside A, giving the stated failure by counting the other sequences.

Let $F_n(S)$ be the product mass of n-tuples with some coupon in S omitted throughout. Take a minimizer of $F=F_k([7])$ by compactness, so $F\le U$. On the support, transfers of mass between outcomes show the partial derivatives $kF_t(M)$ at the omitted sets M are equal. Their weighted average gives $F_t(M)=F/U\le1$ there. Write $p_i,q_{ij},w_{ijr}$ for the masses of omitting all the indicated coupons in one draw. Thus $\sum p_i=4U$ and $4U-6\le p_i\le1$, since each positive marginal occurs in a support set.

Let $w=\max w_{ijr}$, attained on A, with four-point complement B. Put $W=.70$, $M_0=.75$, $H=.88$, $C=1.4$.

## A large or intermediate triple intersection

Let $u=\sum_{i\in A}p_i/3$, $v=U-3u/4$, and let y be the mass of omitting B. The split outcomes omit one or two A points, so
$$
 U+2w-3u\le y\le U+w/2-3u/2. \tag{1}
$$
Let X and Y count common omissions in A and B respectively. For $X=0$, use $\mathbf{1}_{Y>0}=Y-(Y-1)_+$. The product integral of $Y\mathbf{1}_{X>0}$ is at most $\sum_{j\in B}(p_j-y)^k$ because no draw may omit exactly B in this event. By convexity of $p^k-(p-y)^k$ for $p\ge y$,
$$
 F\ge F_k(A)+4[v^k-(v-y)^k]-E,\qquad E=\int (Y-1)_+. \tag{2}
$$
If $Y\ge2$ no draw omits all of A. If $Y=4$ all draws omit B. Hence
$$
 E\le 3(U-w)^k,\qquad E\le2(U-w)^k+y^k. \tag{3}
$$

**When $w\ge H$**, $F_k(A)\ge(3u^k-w^k)/2$ by Jensen and $\mathbf{1}_{X>0}\ge(X-\mathbf{1}_{X=3})/2$. Compare (2) to the proposed law with mass $U-u$ drawing A and $u/4$ on each other triple, whose failure mass is $u^k+4[v^k-(u/4)^k]-3(U-u)^k$. By (1), $v-y\le u/4+2(u-w)$. Taking differences of powers and using (3), the original failure minus the proposed failure is at least
$$
 k(u-w)\left[H^t/2-8(9/4-2H)^t-3(U-H)^t\right].
$$
The bracket is positive by the checker. Thus $u=w$ and there are no split draws. For fixed u, conditional on the positions outside A, failure when both types occur is the sum of powers of the conditional probabilities of the outside triples. Uniform weights uniquely minimize this by strict convexity since at least two outside positions and at least one A have positive probability. Here $0<u<U$. Differentiating $f(h/(1-h))$ in h and dividing by $k(1-h)^t$ gives $3[(x+1/4)^t-x^t]-(1-4^{-t})$, strictly increasing from negative to positive. This proves the conclusion in this case.

For the intermediate range use, with $n=t,k$,
$$
 F_n(A)\ge c_n u^n-Cw^n,\qquad c_n=3^n/(2\cdot2^{1/(n-1)}+1)^{n-1}. \tag{4}
$$
In fact order the pair masses on A as $w+a,w+b,w+c$ on 12,13,23 with a largest. The loss from $(p_1^n+p_2^n)/2+p_3^n$ to $F_n(A)$ is at most the average for $d=b,c$ of $3(w+d)^n-(w+2d)^n-w^n$. This follows by inclusion-exclusion, $p_1\ge w+a+b$, $p_2\ge w+a+c$, and $(w+a+d)^n-(w+a)^n\ge(w+2d)^n-(w+d)^n$. Differentiation gives a maximum of $w^n[(3/2)(2-(3/2)^{1/(n-1)})^{1-n}-1]<Cw^n$. Apply Hölder to the weighted sum.

**When $M_0\le w\le H$**, the checker proves for $z=M_0,H$ and every $M_0\le u\le1$ that
$$
 c_k u^k-Cz^k+4[v^k-(9u/4-2z)_+^k]-2(U-z)^k-(U+z/2-3u/2)^k>U. \tag{5}
$$
The left side is concave in z. At $z=w$ it bounds F from below by (1)–(4), a contradiction.

**When $W\le w\le M_0$**, the maximum triple mass yields a stronger duplicate estimate. Let $y+s_j$ be the one-draw omission mass of the triple $B\setminus\{j\}$. Thus $0\le s_j\le w-y$ and $\sum s_j\le U-w-y$, since the contributing outcomes outside B omit exactly three B points. Counting $Y=2,3,4$ gives
$$
 E\le(U-w)^k+\sum_j(y+s_j)^k-2y^k
 \le(U-w)^k+w^k+(U-2w+y)^k. \tag{6}
$$
For the second inequality, if $\sum s_j\le w-y$ put all increments into one entry. Otherwise concentrate $w-y$ in one entry and the rest in a second, allowing the latter to exceed its cap. Convexity justifies both operations and $U\ge2w$.

Some support set contains A, so $F_t(A)\le1$. By (4) we have $u\le L_0=((1+CM_0^t)/c_t)^{1/t}$. The checker proves for $z=W,M_0$, $W\le u\le L_0$ and $y=U+2z-3u$ or $U+z/2-3u/2$ that
$$
 c_k u^k-(C+1)z^k+4[v^k-(v-y)^k]-(U-z)^k-(U-2z+y)^k>U. \tag{7}
$$
All power bases are nonnegative at the rectangle corners for each displayed substitution. For either substitution the expression is concave in z, and at $z=w$ it is concave in y on (1). Thus (2), (4), and (6) contradict $F\le U$.

## Small triple intersections, $w\le W$

Choose a pair P with largest omission mass a, then a pair Q with largest omission mass b on the remaining five points. Denote the last three points by J. Ties are arbitrary. At removal of either pair $i,i'$ of mass d, let R be the remaining points and $r_j=w_{ii'j}$ for $j\in R$. The decrease in $F_k$ on removing the pair from consideration is at least
$$
 p_i^k+p_{i'}^k-d^k-\sum_{j\in R}(q_{ij}^k+q_{i'j}^k-r_j^k).
$$
This is the union bound over j for overlap of the pair event with the remaining points. For either endpoint of marginal p the cost against $p^k$ is therefore
$$
 d^k/2+\sum_{j\in R}(q_{ij}^k-r_j^k/2),\qquad
 q_{ij}\le\min(d,p-d+r_j),\quad \sum r_j\le2d. \tag{8}
$$
The first constraint follows by greediness and intersection, and the second by counting the two further omissions available.

**At least one of the two removals has at most one $r_j>1/2$.** Otherwise Q has two such entries for distinct $j,l\in J$. Each of Q's two endpoints and each of $j,l$ lies in one of these heavy triples. For any such point s, the omission event of $P\cup\{s\}$ is disjoint from the omission event of that heavy triple containing s, because together they require five omissions. Both events omit s, of marginal at most one. Thus $w_{P\cup\{s\}}<1/2$ and at most one entry for P can exceed $1/2$.

Call one such removal restricted and the other unrestricted. We can safely use five slots in (8) for each, padding with zeros. Sort by decreasing $r_j$. The caps are $W,1/2,1/2,1/2,1/2$ for the restricted removal and all W for the unrestricted one. Write $n=1,5$ respectively.

Define an upper bound $K_n(p,d)$ for (8) as follows. If $2d\le p$, take $11d^k/2$. Otherwise put $x=p-d$ and replace each cap by its minimum with $2d-p$. Indeed above that value the expression $\min(d,x+r)^k-r^k/2$ decreases, so clipping an entry there cannot hurt the upper bound. Now fill the slots in order to these reduced caps with total budget $2d$, leaving any surplus unused. Write the resulting entries as $z_j$. Set
$$
 K_n(p,d)=d^k/2+\sum_{j=1}^5[(x+z_j)^k-z_j^k/2].
$$
The function $(x+z)^k-z^k/2$ is increasing and convex for $z\ge0$. Each partial sum of the filled vector dominates that of any feasible sorted vector, so this bounds (8), equivalently by successively transferring mass from later to earlier slots.

On J use Bonferroni and charge each pair of omission mass c to its opposite point of marginal p. Since three disjoint pairs cannot have two pairs simultaneously drawn, $a+b+c\le2U-p$. Indeed each pair has mass of drawing both equal to U minus its marginal sum plus its joint omission mass, and summing these gives at most U. Also $c\le b\le a$, hence $c\le (2U-p)/3$.

For intervals I and T of possible restricted and unrestricted masses, respectively, let $s=\inf I+\inf T$ and use
$$
\begin{aligned}
 A_n(I)&=\min_{d\in I,\ d\le p\le1}[p^k-K_n(p,d)-\lambda p],\\
 B(s)&=\min_{4U-6\le p\le1}\left[p^k-\min\{(2U-p)/3,(2U-p-s)_+\}^k-\lambda p\right].
\end{aligned}
$$
The checker uses $\lambda=k(4U/(3D+4))^t$ with D a rational upper bound on $2^{1/t}$. For every ordered pair of consecutive-endpoint intervals in the partition
$$
 (0,.70,.74,.76,.77,.78,.79,.80,.81,.82,.84,.86,.90,1)
$$
it certifies
$$
 4U\lambda+2A_1(I)+2A_5(T)+3B(s)>U.
$$
By (8) and $\sum p_i=4U$, F is at least this large. This excludes the last case.

## Verification details

Run `python3 -IB draw10.py`. The standard-library checker rounds $f(x_0)^{-1/t}$ down and rounds the roots in the denominators of $c_n$ up. It enlarges the interval for $L_0$ by rounding upwards. In (5) the chord through the two endpoint values of the positive part dominates that positive part and can be used inside the subtracted power.

In (8) the reduced caps and the amounts put into the five slots are piecewise affine in $(p,d)$. The routine `cells` splits each convex polygon by the exact affine comparisons at each step, including the point at which the budget runs out. It triangulates the resulting regions by a fan in `pair`. The singleton objective splits at $p=2U-3s/2$ and $p=2U-s$ clipped to the domain.

On each interval or triangle all bases of powers are nonnegative affine functions. The routine `lower` bounds positive terms by tangents and negative terms by affine interpolation through the vertices, then minimizes their affine sum on the vertices. It uses a common integer denominator divisible by a power of two for all midpoint subdivisions. The tangent locations can be rounded down freely. The minimum includes every terminal cell's lower bound, so stopping early affects only tightness. No numerical optimizer or floating-point decision is involved.
