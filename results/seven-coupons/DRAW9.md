# Seven coupons, nine independent draws of triples

**Theorem.** Among all iid laws on the 35 triples of seven coupons, the maximum probability of covering all seven by draw nine is
$$
 1-f(x),\qquad
 f(x)=\frac{1+4[(x+1/4)^9-4^{-9}]-3x^9}{(1+x)^9},
 \qquad 3[(x+1/4)^8-x^8]=1-4^{-8},
$$
where $x$ is the unique positive root. The only optimal laws, up to relabeling, draw a fixed triple $A$ with probability $x/(1+x)$ and each of the four triples disjoint from it with probability $1/[4(1+x)]$.

The maximum lies strictly between $0.972680860279$ and $0.972680860280$. The checker brackets $x$ between $0.629494438744528$ and $0.629494438744529$ by the signs of the defining polynomial and bounds the terms in $f$ separately.

This treats the nine-draw case of [Zderzhikov–Shabanov §8](https://arxiv.org/pdf/2611.38970v1#page=38). It adapts the [argument for 10–12 draws](DRAW10.md). The new estimate (5) uses the exact mass of outcomes omitting two points of $A$. It lowers the cutoff for the pair argument to $2/3$. All decimal bounds are exact, and [draw9.py](draw9.py) verifies the finite inequalities.

## Normalization and marginals

Take the omitted four-set as the outcome. Give the law total mass $U=1.56834$, and let $F_n(S)$ be the product mass of sequences of $n$ draws for which some point of $S$ is omitted throughout. Minimize $F=F_9([7])$ on this compact simplex. The proposed family fails if it never draws $A$, or if it draws $A$ and at most one distinct outside triple. Counting gives failure probability $f(x)$. The trial $x=.63$ has $U^8f(.63)\le1$, so $F\le U$ at a minimizer.

The partial derivative for an omitted set $M$ is $9F_8(M)$. Transfers among positive masses imply equality of these derivatives on the support. Taking their weighted mean gives $F_8(M)=F/U\le1$ there. Write $p_i,q_{ij},w_{ijr}$ for the one-draw masses of omitting all the indicated points. Each positive marginal occurs in a support set, so $p_i^8\le1$. Thus
$$
 \sum_i p_i=4U,\qquad 4U-6\le p_i\le1.
$$
Let $w=\max w_{ijr}$ be attained on $A$, and put $B=[7]\setminus A$, $u=\sum_{i\in A}p_i/3$, $v=U-3u/4$. Then $w\le u\le1$ and $v$ is the mean marginal on $B$. Let $y$ denote the mass of omitting $B$ and $T$ the mass of omitting exactly two points of $A$. Counting omissions on $A$ gives
$$
 y=U+2w-3u+T,\qquad 0\le T\le 3(u-w)/2. \tag{1}
$$

## Bounding failure by the two blocks

Let $X,Y$ count the points omitted throughout nine draws in $A,B$ respectively. Write $E=\int(Y-1)_+$ for the product mass integral. On $X=0$ use $\mathbf{1}_{Y>0}=Y-(Y-1)_+$. For $X>0$ no draw can omit $B$, so $\int Y\mathbf{1}_{X>0}\le\sum_{j\in B}(p_j-y)^9$. By convexity of $p^9-(p-y)^9$ on $p\ge y$,
$$
 F\ge F_9(A)+4[v^9-(v-y)^9]-E. \tag{2}
$$
For $Y\ge2$ no draw omits $A$, and $Y=4$ requires all draws to omit $B$. Consequently
$$
 E\le 2(U-w)^9+y^9\le3(U-w)^9. \tag{3}
$$

For $w\le.75$ a second bound is useful. Write $y+s_j$ for the mass of omitting $B\setminus\{j\}$. Then $0\le s_j\le w-y$ and $\sum s_j\le U-w-y$. Since $(Y-1)_+=\mathbf{1}_{Y\ge2}+\binom Y3-2\mathbf{1}_{Y=4}$,
$$
 E\le(U-w)^9+\sum_{j\in B}(y+s_j)^9-2y^9
 \le(U-w)^9+w^9+(U-2w+y)^9. \tag{4}
$$
Indeed, if the sum of increments is at most $w-y$, concentrate it in one entry. Otherwise write $S=\sum_j s_j$. The entries $(w-y,S-w+y,0,0)$, sorted in decreasing order, majorize the increments. Their first partial sum is at least $w-y$, and from the second on the sum is $S$. This comparison requires no cap on the second entry, and its base $S-w+2y$ is at most $U-2w+y$. Convexity and $U\ge2w$ give (4) in both cases.

For the three pairs inside $A$, write their masses as $w+a,w+b,w+c$ with $a$ largest. Here $a+b+c=T$. Concentrating the increments into one entry in inclusion–exclusion and applying Jensen gives, for $n=8,9$,
$$
 F_n(A)\ge3u^n-(w+T)^n-w^n. \tag{5}
$$
In particular if $2/3\le w\le.75$ and $T\le u-w$, then $F_8(A)\ge2u^8-w^8$. Some support set contains $A$, so $F_8(A)\le1$, forcing $u<.95$.

We also use
$$
 F_9(A)\ge (15/8)u^9-(7/5)w^9. \tag{6}
$$
To see this, label the pairs $12,13,23$ in the indicated order. By inclusion–exclusion the excess of $(p_1^9+p_2^9)/2+p_3^9$ over $F_9(A)$ is at most the average over the two entries $d=b,c$ of
$3(w+d)^9-(w+2d)^9-w^9$. Indeed $p_1\ge w+a+b$, $p_2\ge w+a+c$, and $(w+a+d)^9-(w+a)^9\ge(w+2d)^9-(w+d)^9$. Differentiating in $d\ge0$ bounds that average by $w^9[(3/2)(2-(3/2)^{1/8})^{-8}-1]<(7/5)w^9$ for $w>0$. By Hölder the weighted sum is at least $3^9u^9/(2\cdot2^{1/8}+1)^8\ge(15/8)u^9$.

## Large triple intersections

If $w\ge H=.88$, use $\mathbf{1}_{X>0}\ge(X-\mathbf{1}_{X=3})/2$ to get $F_9(A)\ge(3u^9-w^9)/2$. Compare (2)–(3) with the law drawing $A$ with mass $U-u$ and each outside triple with mass $u/4$. Its failure mass is
$$
 u^9+4[v^9-(u/4)^9]-3(U-u)^9.
$$
By (1), $v-y\le u/4+2(u-w)\le9/4-2H$. Taking differences of powers, the original failure minus the comparison failure is at least
$$
 9(u-w)\left[H^8/2-8(9/4-2H)^8-3(U-H)^8\right].
$$
The bracket is positive. Thus $u=w$, forcing all draws to omit either $A$ or $B$ as a subset. Conditional on drawing $A$ at least once and on having $m\ge1$ outside positions, failure is the sum of the $m$th powers of the four conditional outside probabilities. Uniform weights minimize this uniquely since $m=2$ occurs with positive probability and $0<u<U$. For $h=x/(1+x)$, differentiating $f(h/(1-h))$ in $h$ and dividing by $9(1-h)^8$ gives $3[(x+1/4)^8-x^8]-(1-4^{-8})$. It increases strictly from negative to positive, proving the claimed optimum in this case.

## Intermediate triple intersections

Set $W=2/3$, $M=.75$. For $M\le w\le H$, (1)–(3) and (6) give
$$
 F\ge (15/8)u^9-(7/5)w^9+4[v^9-(9u/4-2w)_+^9]
       -2(U-w)^9-(U+w/2-3u/2)^9. \tag{7}
$$
This is concave in $w$ on $[M,H]$ for fixed $u\in[M,1]$. The checker verifies that both endpoints exceed $U$ throughout that interval of $u$.

For $W\le w\le M$, use (2) and (4), with $y$ from (1). Set
$$
 G=4[v^9-(v-y)^9]-(U-w)^9-w^9-(U-2w+y)^9.
$$
By (5) and (6), each of these lower bounds holds on its indicated interval, and both apply at $T=u-w$.
$$
 F\ge G+\begin{cases}
 3u^9-(w+T)^9-w^9 & 0\le T\le u-w,\\
 (15/8)u^9-(7/5)w^9 & u-w\le T\le 3(u-w)/2.
 \end{cases} \tag{8}
$$
Each branch is concave in $T$ on its indicated interval. Substitute $T=\alpha(u-w)$ at both endpoints of each branch. The resulting expressions are concave in $w$ on $[W,M]$ for fixed $u$ in $[W,.95]$ for the first branch and $[W,1]$ for the second. This extension allows $w>u$ in testing the endpoints. All bases of the subtracted ninth powers remain nonnegative, as verified at the rectangle corners. The checker proves each expression at $w=W,M$ exceeds $U+.02$. Thus the entire intermediate range is excluded.

## Small triple intersections

Suppose $w\le W$. Pick a pair $P$ of largest joint omission mass $a$, then a pair $Q$ of largest mass $b$ on the remaining five points. Call the remaining three points $J$. At either removal let $i,i'$ be the pair, $d$ its mass, $R$ the points still remaining and $r_j=w_{ii'j}$ for $j\in R$. The decrease in $F_9$ from removing the pair is at least
$$
 p_i^9+p_{i'}^9-d^9-\sum_{j\in R}(q_{ij}^9+q_{i'j}^9-r_j^9),
$$
by a union bound over $j$ on the overlap. The cost against an endpoint's $p^9$ is therefore
$$
 d^9/2+\sum_{j\in R}(q_{ij}^9-r_j^9/2),\qquad
 q_{ij}\le\min(d,p-d+r_j),\quad \sum r_j\le2d. \tag{9}
$$
The constraints follow from greediness, intersection within the event omitting $i$, and the two remaining omission slots.

**One of the two removals has at most one $r_j>1/2$.** If $Q$ has two such extensions $j,l\in J$, each of the four points $s\in Q\cup\{j,l\}$ belongs to a triple of mass above $1/2$ disjoint from $P$. Omitting that triple and omitting $P\cup\{s\}$ are disjoint events since together they require five omissions. Both omit $s$ and $p_s\le1$. Hence all four of these extensions of $P$ have mass below $1/2$.

Label one such removal restricted and the other unrestricted. Pad the list of $r_j$ to length five with zeros and sort decreasingly. Use caps $W$ on the first $n$ entries and $1/2$ thereafter, with $n=1,5$ respectively. Bound (9) by $K_n(p,d)$ as follows. If $2d\le p$, use $11d^9/2$. Otherwise reduce each cap to at most $2d-p$. This is valid because $\min(d,p-d+r)^9-r^9/2$ decreases above $2d-p$. Fill slots in order to their reduced caps with budget $2d$, discarding any surplus. For the resulting entries $z_j$ put
$$
 K_n(p,d)=d^9/2+\sum_{j=1}^5[(p-d+z_j)^9-z_j^9/2].
$$
The summand is increasing and convex on $z_j\ge0$. To reach the filled vector from any sorted feasible clipped vector, top up the first deficient entry by transfers from the last positive later entries and then by any unused budget. Repeat from left to right. Each transfer and increase can only raise the sum.

On $J$ use the first two terms of inclusion–exclusion, charging each pair of mass $c$ to its opposite point of marginal $p$. Three disjoint pairs cannot have two simultaneously drawn in a triple. Summing their masses of drawing both endpoints gives $3U-(4U-p)+a+b+c\le U$. Thus $a+b+c\le2U-p$ and $c\le b\le a$ implies $c\le(2U-p)/3$.

Use $\lambda=3.05$ and intervals $I,D$ for the restricted and unrestricted masses, with $s=\inf I+\inf D$. Define
$$
 A_n(I)=\min_{d\in I,\ d\le p\le1}(p^9-K_n(p,d)-\lambda p),\qquad
 B(s)=\min_{4U-6\le p\le1}\left[p^9-\min\{(2U-p)/3,(2U-p-s)_+\}^9-\lambda p\right].
$$
By (9) and the marginal sum,
$$
 F\ge4U\lambda+2A_1(I)+2A_5(D)+3B(s)>U+.004. \tag{10}
$$
The strict inequality is checked for every ordered pair of consecutive-endpoint intervals with endpoints
$$
 \{0,136,140,144,146,147,\ldots,164,166,168,172,180,200\}/200.
$$
This excludes the last case and completes the proof.

## Exact verification

Run `python3 -IB draw9.py`. The checker uses integers and rational numbers throughout. In (6) it rounds the two eighth roots upward to $1.053$ and $1.0906$ respectively. For (7), the chord of the positive part dominates it on the $u$ interval, so substitution in the subtracted power gives a lower bound.

For (10), `cells` splits polygons by each affine comparison in the cap and budget rules. The resulting affine pieces are triangulated by a fan. The singleton expression splits at $2U-3s/2$ and $2U-s$ clipped to the allowed interval. On every segment or triangle, `lower` uses tangents for positive multiples of ninth powers and affine interpolation through the vertices for negative multiples. It minimizes the resulting affine bound on the vertices. All bases are nonnegative affine functions. A common denominator with a factor $2^{18}$ makes up to 18 midpoint subdivisions exact. Tangent locations may be rounded down freely. Every terminal piece contributes its bound, so the stopping criterion affects only sharpness.
