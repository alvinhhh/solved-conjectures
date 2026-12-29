# The exact three-draw optima on seven coupons

For three collected coupons, [TrureTuring #39299](https://github.com/the-omega-institute/trureturing/pull/39299) already gave the sharp three-draw bound and all equality cases. The argument here treats both omission counts.

In [§8, p. 38](https://arxiv.org/pdf/2611.38970v1#page=38), Zderzhikov and Shabanov ask for the optimal distributions beginning with three draws. We give all the equality cases at this horizon.

Let $X,Y,Z$ be independent random three-element subsets of a seven-element set, each with the same arbitrary law $p$. Call a triple with positive mass a support triple.

* **Omitted triples** $(7,3)$. The probability of completion by the third draw is at most $3/4$. All maximizers put mass $1/2$ on a triple $A$ and distribute the remaining half arbitrarily among the four triples of its complement.
* **Drawn triples** $(7,4)$. The probability of completion by the third draw is at most $1/3$. All maximizers put mass $1/3$ on a triple $A$ and $1/6$ on each of the four triples of its complement.

The first answer allows unequal weights and zeros on the four-point side. In the second answer uniformity there is mandatory.

For omitted triples the maximizing class also maximizes the two-draw success probability by [Theorem 3.1](https://arxiv.org/pdf/2611.38970v1#page=7). Here we show that at three draws no other law improves the value or ties it.

## A common certificate

Temporarily fix $X$ and write
$$
 a=|X\cap Y|,\qquad b=|X\cap Z|,\qquad
 c=|Y\cap Z|,\qquad h=|X\cap Y\cap Z|.
$$
Define $U=3h-ab$ and $V=4(c-h)-(3-a)(3-b)$. Both are inner products as functions of $Y,Z$ with $X$ held fixed. Indeed the vectors for $Y$ are
$$
 \sqrt3\big(\mathbf{1}_{i\in Y}-a/3\big)_{i\in X},
 \qquad
 2\big(\mathbf{1}_{j\in Y}-(3-a)/4\big)_{j\notin X}.
$$
The same formulas with $Z,b$ supply their partners. Also $h$ is the inner product of the two uncentered incidence vectors on $X$. Thus $hV$ is an inner product using all products of the respective coordinates.

Use these four lists indexed from zero.

| $a$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $\eta_a$ | $-1$ | $0$ | $1$ | $1$ |
| $A_a$ | $-9$ | $-2$ | $0$ | $18$ |
| $I_a$ | $0$ | $2$ | $3$ | $0$ |
| $J_a$ | $18$ | $13$ | $12$ | $0$ |

Set
$$
 \begin{aligned}
 K_o(X;Y,Z)&=2916\eta_a\eta_b+
 \mathbf{1}_{a=b=1}\big(2916 U+729 hV\big),\\
 K_d(X;Y,Z)&=4 A_a A_b+96I_a I_b U+5J_a J_b V .
 \end{aligned}
$$
For each kernel the expectation at fixed $X$ is a sum of nonnegative multiples of squares. Each scalar factor indexed by $a$ multiplies the vector for $Y$, and its counterpart indexed by $b$ multiplies the vector for $Z$. The indicator in $K_o$ factors the same way. Independence gives the squared norm of the mean vector in every term.

Write $\sum_{\rm cyc}K$ for the sum with each of the three arguments distinguished in turn. Define
$$
 \begin{aligned}
 D_o &= 3888(3\mathbf{1}_{h>0}-3/4)-\sum_{\rm cyc}K_o,\\
 D_d &= 3888(1-3\mathbf{1}_{9+h=7+a+b+c})-\sum_{\rm cyc}K_d.
 \end{aligned}
$$
These are symmetric. The table gives all values, including repeated triples. To reproduce it take $0\le a\le b\le c\le3$, $0\le h\le a$, $b+c\le3+h$ and $9+h\le7+a+b+c$. These are precisely the nonnegativity conditions on the eight regions of the Venn diagram. Each line follows by substituting the three cyclic permutations of $(a,b,c)$ into the two formulas.

| $abc$ | $h$ | $D_o$ | $D_d$ |
|:---:|---:|---:|---:|
| 002 | 0 | 0 | 0 |
| 003 | 0 | 0 | 0 |
| 011 | 0 | 0 | 508 |
| 012 | 0 | 0 | 3108 |
| 111 | 0 | 5832 | 4992 |
| 111 | 1 | 0 | 12 |
| 112 | 0 | 0 | 60 |
| 112 | 1 | 2916 | 5072 |
| 113 | 1 | 0 | 12 |
| 122 | 1 | 5832 | 1200 |
| 222 | 1 | 0 | 0 |
| 222 | 2 | 0 | 864 |
| 223 | 2 | 0 | 0 |
| 333 | 3 | 0 | 0 |

In particular both remainders are pointwise nonnegative. Taking expectations gives
$$
 \Pr(X\cap Y\cap Z\ne\varnothing)\ge1/4,\qquad
 \Pr(|X\cup Y\cup Z|=7)\le1/3.
$$
The first event is failure with omitted triples. The second is success with drawn triples.

## Removing overlaps of size one at equality

For equality in either bound the corresponding remainder must vanish on every ordered triple of support triples. Also every mean vector in that kernel must vanish at each support triple $X$.

For the drawn case, two support triples meeting at one point already contradict the row $113$ by repeating one of them.

For the omitted case, fix a support triple $X$. Among the triples $Y$ meeting $X$ in one point, group their masses according to that point. By the term involving $U$, the three groups have equal total mass. By the term involving $hV$, **within each group** each of the four outside points occurs with half that group's mass. Indeed the uncentered incidence vector on $X$ picks out the group and the centered outside coordinates subtract $1/2$.

Suppose a support triple meets $X$ at exactly one point. Relabel so that $X=123$ and this triple is $145$. In the group meeting $123$ at $2$, a pair of outside points meeting $45$ in exactly one point is forbidden by $111$ with $h=0$. Consequently the only possibilities are $45$ and $67$. Both must occur by positivity of the group and its balanced marginal counts. In particular $245$ is a support triple. Now use $145$ as the distinguished triple and $123$ as the triple meeting it at $1$. In the group meeting $145$ at $4$, the same reasoning forces the outside pairs $23$ and $67$. Thus $234$ is present. But $123,245,234$ give the forbidden row $122$ with $h=1$. This eliminates all overlaps of size one.

## Equality and attainment

In the omitted case the vanishing $\eta$ mean now says that every support triple has disjoint mass $1/2$. In the drawn case the vanishing $A$ mean says that every support triple $X$ has disjoint mass $2p(X)$. Hence in either case there are disjoint support triples $S,T$. Any third distinct support triple must use two points of one of them and the unique remaining point. There cannot be such triples on both sides, since two chosen on opposite sides would intersect in just the remaining point.

We therefore have one triple $A$ and a family inside its four-point complement. In the omitted case the single mass is $1/2$. In the drawn case the only triple disjoint from a given supported complement triple is $A$, so $1-p(A)=2p(A)$ and every supported complement triple has mass $p(A)/2=1/6$. All four must occur.

Conversely, three triples inside four points have a common point. Thus in the omitted case success occurs exactly when both sides are sampled, giving $3/4$. In the drawn case success requires one draw of $A$ and two distinct complement triples. The probability is $3(1/3)(2/3)^2(3/4)=1/3$. This proves both sharp bounds and the equality descriptions.
