# Simultaneous comparison near a partition

Let $X$ be a random triple drawn from a fixed law $y$ on a set of seven coupons. Write $F_k(y)$ for the chance that $k$ independent copies of $X$ leave at least one coupon unseen. The comparison law assigns $h$ to a fixed triple $A$ and equal masses to the four triples disjoint from $A$.

## Clipping the parameter

Write $b=(1-h)/4$, $q=h+b$ and let
$$
 f_k(h)=(1-h)^k+4q^k-3h^k-4b^k.
$$
This is family failure for $k\ge 3$, by counting words without the anchor $A$, then those with $A$ but at most one distinct complementary triple. Earlier horizons give no constraints. Restrict $h$ to $I=[1/3,3/7]$. Indeed, with $t=k-1$ and $x=h/(1-h)$ the derivative divided by $k(1-h)^t$ is
$$
 3[(x+1/4)^t-x^t]-(1-4^{-t}).
$$
It increases in $x$, is nonpositive at $x=1/2$ and positive at $x=3/4$. At $1/2$, the difference $(3/4)^t-(1/2)^t$ decreases for $t\ge2$, and the derivative vanishes for $t=2$. Thus clipping to $I$ strictly reduces failure at every $k\ge3$ whenever the parameter lies outside $I$, including at the endpoints $0,1$ by continuity and strict monotonicity. On $I$,
$$
 f_k''(h)/(k(k-1))=(1-4^{1-k})(1-h)^{k-2}+(9/4)q^{k-2}-3h^{k-2}>0
$$
since $1-h\ge q>h$.

## An all-horizon comparison around a partition

Fix any triple $A$, let $B$ be its complement, and put
$$
 h=\tfrac13\mathbb E|X\cap A|,\qquad v=1-h,\qquad
 s=\Pr(0<|X\cap A|<3).
$$
**Theorem.** If $s\le2v/7$, the family at $h$ clipped to $I$ dominates simultaneously. If $s>0$ the improvement is strict for every $k\ge3$.

When $s=0$, let $b_i$ be the probability of $B\setminus\{i\}$ for $i\in B$. Then
$$
 F_k(y)=v^k+\sum_{i\in B}\left[(h+b_i)^k-b_i^k\right]-3h^k. \tag{1}
$$
For $h>0$ the summand is strictly convex in $b_i$. Averaging the four masses and clipping proves the comparison, strict for $k\ge3$ unless the masses are equal and $h\in I$. If $h=0$ then failure is certain, so clipping again gives strict improvement.

Suppose $s>0$. Put $u=\mathbb E(|X\cap B|\mid\text{split})/3\in[1/3,2/3]$, $e=us$, $\delta=(1-u)s$, $w=h-\delta=\Pr(X=A)$ and $d=v-e=\Pr(X\subset B)$. As before $b=v/4$ and $q=h+b$.

### A lower bound without overlap estimates across the partition

If $N$ points in $A$ are still missing, $1_{N>0}\ge(N-1_{N=3})/2$. Jensen applied to the three omission marginals gives
$$
 \Pr(N>0)\ge (3v^k-d^k)/2 + k s(1-3u/2)d^{k-1}. \tag{2}
$$
On words with one split and all other draws in $B$, the slack is $1/2$ if the split draws two points of $A$, zero otherwise. The conditional probability of two points of $A$ is $2-3u$, giving the correction above.

Count additionally only words containing $A$ that miss some point of $B$. The expected number of missed $B$ points on these words is
$\sum_{i\in B}[p_i^k-(p_i-w)^k]\ge4[q^k-(b+\delta)^k]$,
where $p_i$ are omission marginals with average $q$. The function used is convex on $[w,1]$. To bound the overcount, any draw contained in $B$ leaves at most one missed point. All-$A$ words have excess three. On words with no draw contained in $B$ and at least one split, the excess is at most three minus the number of $B$ points hit by the first split. Conditional on the sequence of draw types its expectation is at most $3(1-u)$. Including even words consisting entirely of splits in this cost gives
$$
 F_k(y)\ge (3v^k-d^k)/2 + k s(1-3u/2)d^{k-1}
 +4[q^k-(b+\delta)^k]-3[(1-u)(h+e)^k+u(h-\delta)^k]. \tag{3}
$$
This inequality holds for arbitrary $s$. No assumption about independence of points within a draw was made.

### At or below balance

Write $H=h/v$, $z=s/v$, $H_*=3/4$, $S=2/7$, $c=1/4$. Subtract $f_k(h)$ from (3) and divide by $v^k$. The result is
$$
 D_k(H,z,u)=\tfrac12[1-(1-uz)^k]+kz(1-3u/2)(1-uz)^{k-1}
 -4[(c+(1-u)z)^k-c^k]
 -3[(1-u)(H+uz)^k+u(H-(1-u)z)^k-H^k].
$$
The last bracket increases with $H$ by Jensen on the derivative, for $H\ge(1-u)z$. Hence for $H\le H_*$ we need only check $H_*$. At fixed $u$, $D_k(H_*,z,u)/z$ is nonincreasing on $(0,S]$. The first numerator is concave and vanishes at zero, the second term after division is nonincreasing, and both subtracted brackets are convex in $z$ and vanish at zero. It suffices to check $z=S$.

For $k\ge32$ a lower bound is
$$
 \tfrac12[1-(1-S/3)^{32}]-4(c+2S/3)^{32}-3(H_*+2S/3)^{32}>0.
$$
For $3\le k\le31$ the attached [anchor.py](anchor.py) computes every Bernstein coefficient in $u$ on $[1/3,2/3]$ at degree $k+1$. The least is $109/24696>0$. To see the calculation directly, an affine function with endpoint values $x,y$ raised to power $n$ has Bernstein coefficients $x^{n-i}y^i$ at degree $n$. Multiplying a degree $n-1$ polynomial with coefficients $a_i$ by that affine function gives coefficients $((n-i)xa_i+iy a_{i-1})/n$ with absent terms zero. The Bernstein basis is nonnegative and sums to one. This proves strict improvement for $H\le H_*$, with clipping if needed.

### Above balance

Divide (3) by $v^k$ and subtract $(1+H)^k f_k(3/7)$. At $H=H_*$ the result is strictly positive by the previous calculation at the same $z,u$. In the expansion in $H-H_*$, the coefficient of degree $k-t$ for $0\le t<k$, divided by $\binom kt$, is
$$
 4-3\mathbb E(H_*+X_0)^t-(1+H_*)^t f_k(3/7),
$$
where $X_0$ takes $uz,-(1-u)z$ with probabilities $1-u,u$. It has mean zero and modulus at most $2S/3$. The chord bound gives
$\mathbb E(H_*+X_0)^t\le M_t=((H_*+2S/3)^t+(H_*-2S/3)^t)/2$.
For $t=0,1$ positivity follows from $f_k(3/7)<1$. For $2\le t\le6$, failure is nonincreasing in the horizon, and the checker verifies
$$
 4-3M_t > (1+H_*)^t f_{t+1}(3/7)
 =\frac{5-3H_*^{t+1}-4c^{t+1}}{1+H_*}.
$$
For $t\ge7$ use $4-3M_t\ge4-3M_7>5/(1+H_*)$, also checked. This proves the theorem.
