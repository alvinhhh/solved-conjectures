# Expected collection time with three omissions

[Seven coupons](README.md) · [Analytic argument](OMITTED.md) · [Lean theorem](../../lean/SevenExpectation.lean)

For every probability law $p$ on the 35 triples, omit an independent triple with law $p$ at each draw. Let $T$ be the time to collect all seven coupons. The theorem `SevenCoupons.minimum_expectation` identifies **every minimizing law**, including comparison against laws with infinite expectation.

There is a unique minimizer $a$ on $(0,1)$ of
$$
 M(a)=\frac1{1-a}+\frac{16}{3+a}+\frac{16}{1+3a}-\frac{12}{1+a}-2 .
$$
The minimum of $\mathbb E_p T$ is $M(a)$. Equality holds precisely when one triple has probability $a$, the four triples disjoint from it have probability $(1-a)/4$ each, and all other triples have zero probability. The theorem characterizes $a$ by this scalar minimization. The decimal approximations in the [analytic argument](OMITTED.md) are for orientation.

## Residual sets

If $S$ is the set still needed and the next omitted triple is $X$, the new set is $S\cap X$. Set $e(S)=\mathbf{1}_{S\ne\emptyset}$ and
$$
 (P V)(S)=\sum_X p(X)V(S\cap X).
$$
For the full set $D$, $(P^n e)(D)=\Pr_p(T>n)$. This follows by conditioning on the first draw. The [definition of expectation](../../lean/SevenExpectation.lean) sums these probabilities in the extended nonnegative reals, starting with $n=0$.

Write $p_i$ for the omission probability of point $i$. If $p_i=1$ for some $i$, every summand is one. Otherwise the [finite recursion](../../lean/SevenLevels.lean) constructs $R,G$ vanishing at the empty set with
$$
 (I-P)R=e,\qquad (I-P)G=R.
$$
At a nonempty set $S$ the coefficient retained on the diagonal of $P$ is $\Pr(S\subseteq X)\le p_i<1$ for any $i\in S$. Proceed by increasing cardinality. The [comparison principle](../../lean/SevenClock.lean) orders solutions whenever their right sides and empty-set values are ordered. It gives monotonicity of $R$ under inclusion by intersecting the argument with a fixed set. In particular $0\le R(S)\le R(D)$.

The [partial-sum bound](../../lean/SevenSeries.lean) is
$$
 0\le R(S)-\sum_{j=0}^{n-1}(P^j e)(S)
   \le R(D)(P^n e)(S).
$$
For $S=D$ the right side is at most $7R(D)(\max_i p_i)^n$, proving the expectation identity. A trial law of the indicated form at $49/100$ has mean less than $2.97$. By monotonicity all competitive solutions have every coordinate in $[0,2.97]$. The finite equations and simplex constraints are closed, so the [minimum is attained](../../lean/SevenCompact.lean).

## A finite transfer argument

For a fixed $S$, apply comparison to the functions $G(\,\cdot\,\cap S)$ and $R(S)R(\,\cdot\,\cap S)$. This gives $0\le G(S)\le R(S)^2$. At a minimum, move mass $t$ from a supported triple $Y$ to any triple $X$. Define
$$
 (\Delta V)(S)=V(S\cap X)-V(S\cap Y).
$$
Intersection commutes, hence $P\Delta=\Delta P$. For the new operator $P+t\Delta$ take the [trial upper bound](../../lean/SevenMove.lean)
$$
 U=R+t\Delta G+24t^2R.
$$
Expansion gives
$$
 (I-P-t\Delta)U=e+t^2(24e-\Delta^2G-24t\Delta R).
$$
For nonempty $S$, $\Delta^2G\le18$ and $\Delta R\le3$. For $0\le t\le\min(p(Y),1/12)$ this is at least $e$ on every set. Such a supersolution rules out a permanently omitted point by the singleton equation. Comparison gives $U(D)\ge R(D)$, so $G(Y)\le G(X)$ by taking $t$ sufficiently small. Averaging $R(X)$ over the first draw gives $R(D)-1\le1.97$. Consequently every supported $Y$ has $G(Y)\le1.97^2$.

## Why there must be an isolated triple

Choose a point $i$ of maximum omission probability $m$, write $q_j=\Pr(i,j\in X)$ for $j\ne i$, and set $q_i=0$. Put $u=1-m$, $c=100/197$, $r(z)=1/z^2$. A [singleton comparison](../../lean/SevenPointCost.lean) gives $c\le u\le4/7$. For $q_j>0$, compare on the pair $\{i,j\}$ inside a supported triple. The resulting bound is
$$
 r(u)+r(1-p_j)-r(1-q_j)\le r(c).
$$

A [rational chord estimate](../../lean/SevenSlope.lean) makes this linear in $q_j$. Set $v=4001/1000-2c-4u$. On $c\le u\le4/7$ one has $u<v<1$, $uv\le c$ and
$$
 r(c)-r(u)+1\le r(v).
$$
The last inequality follows by using the two tangents of $r$ at $107/200$ and $17/20$ for $r(u)$ and $r(v)$ respectively. Put $t=q_j/m$, $z=tu+1-t$ and $d=tc+(1-t)v$. Then $z=1-q_j$ and $d/z\le tc/u+(1-t)v$ by $uv\le c$. Convexity of the square gives
$$
 (r(c)-r(u))d^2+(d/z)^2\le1
$$
by interpolation between $t=0$ and $t=1$. The pair inequality gives the reverse weak inequality with $1-p_j$ in place of $d$. Thus $1-p_j\ge v-(v-c)q_j/m$ whenever $q_j>0$.

If there were at least three such partners, summing and using $1-p_j\ge u$ elsewhere and $\sum_j q_j=2m$ would give
$$
 4=\sum_j(1-p_j)\ge4u+v+2c=4.001 .
$$
So exactly two partners occur. Both must have marginal $m$, since every triple containing $i$ contains both. The three points always occur together.

## Equality and the scalar optimization

Label each of the four possible complementary triples by the point it omits from the four-set. A [missing label](../../lean/SevenFull.lean) would force a mean of at least three. With all labels positive, [exchanging two labels](../../lean/SevenExchange.lean) shows that unequal probabilities give unequal $G$ values on the corresponding supported triples. Thus [all four masses coincide](../../lean/SevenEqual.lean).

For the anchor triple $A$ with mass $a$, $R(A)=1/(1-a)$. For a residual set of $s$ complementary points and $y=(1-a)/4$, the remaining time satisfies $R_0=0$ and
$$
 R_s=(1+syR_{s-1})/(a+sy).
$$
Substituting in $1+aR(A)+(1-a)R_3$ gives exactly [the displayed function $M$](../../lean/SevenBlockTime.lean). The [strict midpoint inequality](../../lean/SevenConvex.lean) proves uniqueness of its minimizing argument. [SevenMean](../../lean/SevenMean.lean) gives the equality cases for the finite equations. [SevenExpectation](../../lean/SevenExpectation.lean) transfers them to the extended expectation.
