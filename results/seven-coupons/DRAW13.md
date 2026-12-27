# Seven coupons with drawn triples, horizons 13 through 99

**Theorem.** In the drawn-triple model of Zderzhikov–Shabanov, [§8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38), for each integer $13\le k\le99$ the unique optimal iid law up to relabeling puts mass $h=x/(1+x)$ on a triple A and $(1-h)/4$ on each triple disjoint from A. Here $t=k-1$ and $x$ is the unique positive solution of
$$
 3[(x+1/4)^t-x^t]=1-4^{-t}.
$$
The maximum completion probability is
$$
 1-\frac{1+4[(x+1/4)^k-4^{-k}]-3x^k}{(1+x)^k}.
$$

The proof uses three scalar tests certified by [draw13.py](draw13.py). All decimal constants are exact.

## Normalization

Work with omitted **four-sets** and product masses. Choose a total mass $U$ in $(3/2,7/4)$ for which a proposed law scaled by U has failure mass at most U. The checker gives such a choice separately for each k. Let $p_i,q_{ij},w_{ijl}$ denote the one-draw masses omitting the indicated coupons. Thus $\sum_i p_i=4U$. Write $F_n(S)$ for the mass of n-tuples whose common omission hits S, and $F=F_k([7])$.

Fix a global minimizer by compactness. On each positive-mass omitted set M the derivative of F with respect to its mass is $k F_t(M)$. Transfers between support sets show that $F_t(M)$ is constant there. Averaging over M shows that constant is $F/U\le1$. Every positive marginal belongs to some support set, so
$$
 4U-6\le p_i\le1.
$$
Write $w=\max w_{ijl}$ and put $H=.88$. For $k=13$ use $(W,B_0)=(.728,.810)$ and for $k\ge14$ use $(W,B_0)=(.756,.816)$.

## A comparison for any three coupons

Let A attain w, let B be its four-point complement, let $u=\sum_{i\in A}p_i/3$, and let $v=U-3u/4$ be the mean marginal in B. Let y be the mass of omitting exactly B. Split draws omit one or two points of A and have total mass $U-w-y\le 3(u-w)$. Hence $y\ge U+2w-3u$.

For a tuple write X and Y for the numbers of common omissions in A and B. On $X=0$ use $\mathbf{1}_{Y>0}=Y-(Y-1)_+$. The mass-weighted contribution of $Y\mathbf{1}_{X>0}$ is at most $\sum_{j\in B}(p_j-y)^k$, since each draw must avoid the outcome B. A tuple with $Y\ge2$ cannot have a draw omitting all of A, so the duplicate cost $(Y-1)_+$ integrates to at most $3(U-w)^k$. Convexity of $p^k-(p-y)^k$ for $p\ge y$ now gives
$$
 F\ge F_k(A)+4[v^k-(9u/4-2w)^k]-3(U-w)^k. \tag{1}
$$
Indeed $0\le v-y\le9u/4-2w$.

**Large common omission, $w\ge H$.** By $\mathbf{1}_{X>0}\ge(X-\mathbf{1}_{X=3})/2$,
$F_k(A)\ge(3u^k-w^k)/2$. Compare (1) with the proposed law of mass $U-u$ drawing A and $u/4$ on each of the four other triples. Its failure mass is
$$
 u^k+4[v^k-(u/4)^k]-3(U-u)^k. \tag{2}
$$
In fact success requires at least one A and at least two distinct other triples. Subtracting (2) from (1) and bounding differences of powers by derivatives gives a gain of at least
$$
 k(u-w)\left[H^t/2-8(9/4-2H)^t-3(U-H)^t\right].
$$
The bracket is strictly positive by the first scalar test. Thus $u=w$ and there are no split draws. At fixed $u\in(0,U)$ uniform weights are uniquely optimal. Conditional on the positions of draws outside A, with at least two such draws and at least one A, the conditional failure is the sum of powers of the four conditional weights, uniquely minimized by equal weights. These positions have positive probability. For the uniform law the derivative of the normalized failure with respect to $h=1-u/U$, divided by $k(1-h)^t$, equals $3[(x+1/4)^t-x^t]-(1-4^{-t})$, with $x=h/(1-h)$. It increases strictly from negative to positive, yielding the stated optimum.

**Intermediate common omission, $W\le w\le H$.** Here we sharpen (1). Only tuples consisting entirely of the omitted set B can have $Y=4$. Thus the duplicate cost is at most $2(U-w)^k+y^k$. Each split draw omits at most two points of A, so its total mass satisfies $U-w-y\ge3(u-w)/2$. We may replace $3(U-w)^k$ in (1) by
$$
 2(U-w)^k+(U+w/2-3u/2)_+^k.
$$

We give a three-point estimate that also works for four-set omissions. Label A so its pair masses on 12, 13, 23 are $w+a,w+b,w+c$, respectively, with a largest. Then
$$
 F_k(A)\ge(p_1^k+p_2^k)/2+p_3^k-Cw^k,\qquad C=1.4. \tag{3}
$$
To see this use inclusion-exclusion and $p_1\ge w+a+b$, $p_2\ge w+a+c$. For $d=b,c$ we have
$(w+a+d)^k-(w+a)^k\ge(w+2d)^k-(w+d)^k$.
Consequently the loss from the weighted sum in (3) is at most the average over $d=b,c$ of $3(w+d)^k-(w+2d)^k-w^k$. Its maximum over $d\ge0$ is
$w^k[(3/2)(2-(3/2)^{1/t})^{-t}-1]<Cw^k$
by differentiation and the checker.

Let $D\ge2^{1/t}$ be the checker's rational upper bound. Hölder in (3) gives the positive term $(3u)^k/(2D+1)^t$. The second scalar test is, for $z=W,H$ and every $W\le u\le1$,
$$
 \frac{(3u)^k}{(2D+1)^t}+4[(U-3u/4)^k-(9u/4-2z)_+^k]
 -Cz^k-2(U-z)^k-(U+z/2-3u/2)_+^k>U. \tag{4}
$$
Here $r_+=\max(r,0)$. The left side is concave in z and $u\ge w$. Thus the sharpened lower bound exceeds U, a contradiction.

## Small common omission, $w\le W$

Greedily choose a pair P of largest joint omission mass a, then a pair Q of largest joint omission mass b on the remaining five points. Let J be the three points left over. Ties are arbitrary. The argument charges each pair for overlaps only with points still present when that pair is removed.

Consider one removal, of a pair $i,i'$ of mass d. Let L consist of the remaining points, and put $r_j=w_{ii'j}$ for $j\in L$. The decrease of $F_k$ on removing the pair is at least
$$
 p_i^k+p_{i'}^k-d^k-\sum_{j\in L}(q_{ij}^k+q_{i'j}^k-r_j^k).
$$
This follows by the union bound over j for the overlap of the two groups, using exact inclusion-exclusion within the pair. Thus for either endpoint of marginal p, its cost against $p^k$ is
$$
 d^k/2+\sum_{j\in L}(q_{ij}^k-r_j^k/2). \tag{5}
$$
One has $q_{ij}\le\min(d,p-d+r_j)$ by greediness and intersection. Sort the $r_j$ in decreasing order. Since $\sum r_j\le 2d$ (only two further omissions fit), the rank m entry has $r_j\le2d/m$. The total cost at ranks $m\ge3$ is therefore at most
$$
 R(p)=\sum_{m=3}^5\left(\frac{mp}{2m-2}\right)^k.
$$
Indeed $\min(d,p-d+2d/m)\le mp/(2m-2)$. When $d\ge B_0$ one may instead use
$$
 R_*(p)=\sum_{m=3}^5(p-B_0+2B_0/m)^k.
$$

The cost of the first two entries together with $d^k/2$ is at most
$$
 L(p)=\max\left(\frac{p^k}2+W^k,\ \frac52((p+W)/2)^k-W^k\right). \tag{6}
$$
In fact each entry is bounded by the maximum on $0\le r\le W$ of $\min(d,p-d+r)^k-r^k/2$, attained at $r=\min(W,(2d-p)_+)$. For $2d\le p+W$ the combined bound is $5d^k/2-(2d-p)_+^k$, increasing in d because $2d-p\le d$. If $p\le W$ this gives at most $3p^k/2$. Otherwise it reaches the second term of (6). For $2d\ge p+W$ the expression is $d^k/2+2(p-d+W)^k-W^k$, convex in d up to $d=p$, giving the two displayed endpoints. When $d\le B_0$ the simpler bound $5B_0^k/2$ also holds.

For the final three points use Bonferroni, charging each pair in J to the **opposite** point in J of marginal p. If this pair has omission mass c then $c\le b\le a$, and
$$
 a+b+c\le 2U-p.
$$
Indeed the mass drawing both members of any of these three disjoint pairs is U minus their two omission marginals plus their joint omission mass. These three events are disjoint since only three coupons are drawn. Summing gives the claim. Therefore $c\le(2U-p)/3$, and when $b\ge B_0$ also $c\le2U-p-2B_0$.

For clarity define the following lower bounds on contributions of individual points.
$$
\begin{aligned}
 P(p)&=p^k-L(p)-R(p), &
 P_0(p)&=p^k-5B_0^k/2-R(p),\\
 P_*(p)&=p^k-L(p)-R_*(p),\\
 S(p)&=p^k-((2U-p)/3)^k, &
 S_*(p)&=p^k-\min((2U-p)/3,(2U-p-2B_0)_+)^k.
\end{aligned}
$$
Use $[f]_j=\min_p(f(p)-\lambda_j p)$ with $\lambda_j=k(4U/(jD+7-j))^t$. The domains are $[0,1]$ for P and $P_0$, $[B_0,1]$ for $P_*$, and $[4U-6,1]$ for both singleton functions. The final scalar tests are
$$
\begin{aligned}
 4U\lambda_2+2[P]_2+2[P_0]_2+3[S]_2&>U,\\
 4U\lambda_4+4[P_*]_4+3[S_*]_4&>U.
\end{aligned}
$$
If $b\le B_0$ use the first inequality, charging $P_0$ to the second pair. If $b\ge B_0$ use the second. In either case summing the bounds uses $\sum p_i=4U$ and forces $F>U$. This completes the proof.

## Rational verification

Run `python3 -IB draw13.py`. Only the standard library is needed. To obtain U the checker picks a rational x near the proposed optimum, computes its exact probability of failure f, and rounds $f^{-1/t}$ down. This ensures $U^kf\le U$ without assuming the optimizing root rational. Roots are enclosed by integer bisection.

Each remaining minimization is a sum of signed positive-part powers of affine functions and a linear term. For a positive coefficient use a tangent at an interior grid point, and for a negative coefficient use the chord between interval endpoints. Their sum is affine and its lesser endpoint bounds the whole interval below. The routine `lower` rounds the domain outwards, scales to integers, and subdivides adaptively. Its stopping heuristic affects only tightness. It includes every terminal interval's lower bound in the minimum. In the singleton bound with a minimum inside, the split is at $p=2U-3B_0$, clipped to the domain. The two branches of (6) are checked separately. No floating-point comparisons or optimizer output are needed.
