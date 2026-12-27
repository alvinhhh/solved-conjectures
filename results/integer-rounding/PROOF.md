# Finding a scale for integer voting weights

Kawana and Matsui [Theorem 4.1 and the question on pp. 20–21](https://arxiv.org/pdf/2101.07621v2#page=13) give an interval containing a scale at which rounding down preserves a voting game. They ask how to find a suitable representation efficiently, including how to control the bit length of a rational scale. We construct one by integrating across many rounding jumps at once. A second construction, using nearest integers, improves the leading coefficient of the componentwise bound to $1/4$.

## Input and conclusions

There are $n\ge1$ players. The empty coalition loses, the grand coalition wins and winning is monotone. Suppose we have a rational solution $(q,w)$ of the relaxation in §4 of the paper. Thus $q,w_i\ge1$, winning coalitions have weight at least $q$, and losing coalitions have weight at most $q-1$. It suffices to impose these inequalities on the minimal winners and maximal losers. As in the paper, one may assume there are no null players.

Both algorithms below are deterministic and polynomial in the total binary length of the supplied rational point. They need no coalition queries.

The [input in §4, p. 12](https://arxiv.org/pdf/2101.07621v2#page=12) is the promised weighted game $(N,\mathcal W^m,\mathcal L^M)$ with both boundary lists explicit. Create one inequality for each listed coalition and the $n+1$ lower bounds. These are all the constraints needed by monotonicity and positive weights. Feasibility follows directly from the promise. In a real weighted representation each non-null player has positive weight, since that player changes the outcome for some coalition. The minimum winning sum exceeds the maximum losing sum. Multiply by a common positive factor large enough that this gap and every weight are at least one, and take the scaled minimum winning sum as quota. This proves existence without using the representation as input. Polynomial-time rational linear programming on the explicit system then supplies a point. A vertex of polynomial bit length exists as well. For instance, minimize the sum of all coordinates, whose sublevel sets on the feasible region are bounded, and use Cramer's rule on a basis with entries in $\{0,1,-1\}$, including the right-hand side.

We assume the input satisfies its promise. Given an arbitrary feasible point separately, our complexity claim uses binary rational coordinates. No irrational optimal point is required, and we optimize neither the scale nor an integer representation. Constraints implicit in a succinct voting description can be exponentially numerous relative to that description.

1. Put $d=\sqrt2-1$, $a=(1-d)n-d$, $b=(1-d)n+d$. We return a rational $t\in[a,b]$ of polynomial bit length for which
   \[
   W_i=\lfloor tw_i\rfloor,\qquad Q=\lfloor t(q-1)\rfloor+1
   \]
   are positive integers representing exactly the original game. Thus $(Q,W)\le b(q,w)$ componentwise. This uses the precise scale interval and rounding rule in Theorem 4.1.
2. Write $k=\max(1,\lceil\log_2 n\rceil)$. With a different rule we return a positive integral representation bounded componentwise by
   \[
   \left(\frac n4+\frac{k}{2}+\frac34\right)(q,w).
   \]
   This also gives the same factor for every nonnegative linear objective if the starting point minimizes that objective in the relaxation. Equal input weights remain equal.

One can use the better bound for each $n$ if the exact rounding rule is immaterial.

## 1. Preserving the prescribed floor rule

For $n=1$ take $t=1$. Then $w_1\ge q$ and $\lfloor w_1\rfloor\ge\lfloor q-1\rfloor+1\ge1$. Suppose now that $n\ge2$. Use the paper's sufficient test
\[
g(t)=t-\sum_{i=1}^n\{tw_i\}>0,\qquad \{y\}=y-\lfloor y\rfloor.
\]
Indeed $t>0$, and $W_i=0$ would give $\{tw_i\}=tw_i\ge t$. Rounding a winner costs less than $t$, so its new integer weight exceeds $t(q-1)$. A loser has new weight at most $t(q-1)$. This proves the representation claim. Since $b\ge1$ and $q\ge1$, also $Q\le b(q-1)+1\le bq$.

Here is an algebraic check of the numerical estimate near Figure 4 of the paper. Write $x=m+u$ with $m=\lfloor x\rfloor$ and $0\le u<1$. Over an arbitrary interval of length $x$, the average fractional part is at most
\[
\frac{m/2+u-u^2/2}{x}=\frac12+\frac{u(1-u)}{2x}.
\]
Each of the $m$ full periods integrates to $1/2$. The remaining arc, taken modulo one, has length $u$ and integral at most that over $[1-u,1]$. For $x\ge 2d$ the bound is at most $1-d$. If $m=0$ this follows from $1-x/2\le1-d$. Otherwise replace $x$ in the correction term by $1+u$ and use
\[
(1-2d)(1+u)-u(1-u)=(u-d)^2\ge0.
\]
Apply this with $x=(b-a)w_i$. The average of $t$ on $[a,b]$ is $(1-d)n$, so $\int_a^b g(t)\,dt\ge0$.

**Search.** For $y\in\mathbb R$ let $F(y)=(\lfloor y\rfloor+\{y\}^2)/2$. The integral of $\{tw_i\}$ from $s$ to $r$ equals $(F(rw_i)-F(sw_i))/w_i$. Bisect $[a,b]$, retaining a half with nonnegative integral of $g$. Repeat until the retained interval $[s,r]$ has length less than $1/P^2$, where $P$ is the largest numerator of a reduced $w_i$. This takes $O(1+\log P)$ steps.

Every jump lies at some $j/w_i$ with reduced denominator at most $P$. Distinct such rationals are separated by at least $1/P^2$. There is at most one distinct interior jump, found by testing $(\lfloor sw_i\rfloor+1)/w_i$ for each $i$. Between jumps $g$ has strictly negative slope $1-\sum_iw_i$ and at jumps it takes its right-hand value. Consequently $g$ must be strictly positive at $s$ or at the interior jump. Otherwise the integral would be strictly negative, even if the right endpoint itself were a jump.

A successful jump is rational already. If $g(s)>0$, take any rational
\[
s<t<s+\min\left(r-s,\frac{g(s)}{\sum_iw_i}\right).
\]
The inequality $g(t)\ge g(s)-(t-s)\sum_i w_i>0$ follows from monotonicity of the floors. In particular there is no need to find a gap between all the individual floors near $s$.

**Bit complexity.** Work exactly in $\mathbb Q(\sqrt2)$, comparing signs by rational squaring when the two terms have opposite signs. An integer floor can be found by binary search between the obvious bounds from the absolute values of the two coefficients and $\sqrt2<2$. Store endpoints as dyadic subdivisions of the original interval. At depth $h$ their coefficients have $O(h+\log(n+1))$ bits. Recompute the integrals directly from the endpoints. Each summand uses a bounded number of arithmetic operations and one floor at each endpoint. Even the product of the denominators in an entire sum has polynomial bit length. A nonzero $(A+B\sqrt2)/C$ with integral coefficients has absolute value at least $1/(|C|(|A|+2|B|))$, by multiplying by its conjugate. Thus the interval for the final rational has length at least $2^{-\mathrm{poly}(L)}$ for input length $L$. Try $t=2^{-h}(\lfloor2^h s\rfloor+1)$ for increasing $h$ until it is strictly below the upper endpoint. The search and output are polynomial in $L$.

## 2. A smaller factor by rounding to nearest integers

For $q<2$ each singleton must win, as its weight exceeds $q-1$. Returning all ones, including the quota, suffices. Assume $q\ge2$. Write
\[
V_i(t)=\lfloor tw_i+1/2\rfloor,\quad e_i=V_i(t)-tw_i,\quad
E(t)=\sum_i|e_i|,\quad H(t)=t-E(t).
\]
We seek $H(t)>0$. For such a $t$, put $P_+=\sum_i\max(e_i,0)$ and set
\[
R=\lfloor t(q-1)+P_+\rfloor+1.
\]
A loser has new weight at most $t(q-1)+P_+$. A winner has new weight at least $tq-E(t)+P_+>t(q-1)+P_+$. Also $t>0$ and no $V_i$ can vanish since then $|e_i|=tw_i\ge t$. As $P_+\le E(t)<t$,
\[
R<tq+1\le(t+1/2)q,\qquad V_i(t)\le tw_i+1/2\le(t+1/2)w_i.
\]

**Averaging.** Let $B=(n+1)/4$ and let $t=B-k/2+U_1+\cdots+U_k$ for independent uniform variables on $[0,1]$. In particular $t\le B+k/2$. For each fixed $w=w_i\ge1$, the law of $wU_j$ modulo one is a mixture of a uniform law with weight $\lfloor w\rfloor/w$ and a residual law with weight $\rho=\{w\}/w<1/2$. This follows by splitting the interval $[0,w]$ into full unit intervals and a remainder. If any one of the $k$ independent draws uses its uniform component, the sum modulo one is uniform, even after translation. Distance to the nearest integer has uniform mean $1/4$ and maximum $1/2$. It follows that
\[
\mathbb E|e_i|\le(1-\rho^k)/4+\rho^k/2<(1+2^{-k})/4.
\]
The different players need no independence. Summing gives $\mathbb E E(t)< n(1+2^{-k})/4\le B=\mathbb E t$. Thus the weighted integral of $H$ is strictly positive. A successful $t$ in this support gives the asserted factor $B+k/2+1/2$.

**Exact search.** Let $C=B-k/2$. The density on $[C,C+k]$, up to endpoint values, is
\[
D(t)=\frac{1}{(k-1)!}\sum_{j=0}^k(-1)^j\binom kj(t-C-j)_+^{k-1}.
\]
At exponent zero the last factor means the indicator of $t>C+j$. The formula follows by inclusion-exclusion on the unit cube, subtracting translates of the simplex of volume $v^k/k!$ for $v\ge0$, then differentiating. It has only $k$ polynomial pieces. We use this density as a fixed integration weight throughout bisection.

Bisect the support and retain a half with strictly positive integral of $H D$. Stop below length $1/(2P)^2$. The breakpoints of the continuous piecewise affine $H$ lie among $j/(2w_i)$ and have denominator at most $2P$. As before, there is at most one distinct interior breakpoint, located with $2w_i$ in place of $w_i$. Some endpoint of the retained interval or this breakpoint has $H>0$, since an affine function on a compact interval attains its maximum at an endpoint and $D$ is nonnegative. All candidates are rational.

For completeness, the integral test avoids enumerating periods even for exponentially large weights. Split at the $k-1$ internal density knots and expand each polynomial. Apart from powers alone, we need only
\[
\int_s^r t^h\operatorname{dist}(tw,\mathbb Z)\,dt
=w^{-h-1}\int_{ws}^{wr} y^h\operatorname{dist}(y,\mathbb Z)\,dy,\quad 0\le h<k.
\]
Split off at most two incomplete unit periods. Within any period write $y=m+v$ and integrate $(m+v)^h\min(v,1-v)$ by splitting at $1/2$. For a run of complete periods the resulting polynomial in $m$ has degree at most $h$. Sum its powers over an integer range $l\le m<r'$ by the triangular identities
\[
(r')^{j+1}-l^{j+1}
=\sum_{p=0}^j\binom{j+1}{p}\sum_{m=l}^{r'-1}m^p,\qquad 0\le j\le h.
\]
These also work for negative endpoints.

There are $O(1+\log k+\log P)$ bisections. All endpoints have polynomial bit length. The power sums are integers bounded in magnitude by the number of periods times the largest absolute endpoint (or one) to power $k$. Their triangular recurrence uses exact integer divisions. The density coefficients involve factorials and powers of rationals of degree at most $k$. The incomplete integrals and the single-period moments use powers of degree at most $k+1$ and denominators from integrating monomials. Thus each term in the expanded integral has polynomial bit length. There are only polynomially many terms, so adding them over a common product denominator and comparing signs is polynomial as well. Neither search depends linearly on the sizes of the weights.
