# Seven coupons with omitted triples, draws 9 through 99

For [Zderzhikov and Shabanov, §8](https://arxiv.org/pdf/2611.38970v1#page=38), let
$$
 t=k-1,\qquad a=\frac{4\cdot3^k-6\cdot2^k+4}{4^k},
 \qquad U=1+a^{-1/t}.
$$
For every integer $9\le k\le99$, the maximum probability of completion by draw k is $1-U^{-t}$. Up to permutations, the unique maximizer puts probability $1/U$ on a triple and equal probabilities on the four triples in its complement.

The key estimate below bounds the loss on a three-point set by a constant times the $k$th power of its mass after half weighting two of its points.

## Normalization and stationarity

Multiply the law by U and work with product measures throughout. Let $p_i,q_{ij}$ be marginal and pair masses. For $S\subseteq[7]$ let $F_n(S)$ be the mass of n-tuples of omitted triples whose intersection hits S. Put $F=F_k([7])$. The failure probability is $F/U^k$.

A law supported on a triple A and triples in its four-point complement B has
$F\ge x^k+a(U-x)^k$, with x the mass of A. Indeed mixed tuples have empty intersection. For all-B draws, success requires all four labels (the excluded members of B) to appear. Inclusion-exclusion gives conditional failure a for uniform labels. At positive B mass uniform weights uniquely maximize the all-four probability. Any zero weight makes it impossible. For positive weights, averaging two unequal weights strictly helps by conditioning on positions and labels outside that pair. With at least two remaining positions the conditional probability to see both is strictly maximized by equal weights, and the case where both outside labels appear and at least two positions remain has positive probability. Differentiation gives the unique minimum U at $x=1$.

Take a global minimizer by compactness, so $F\le U$. Transferring mass between support triples shows that $F_t(T)$ is constant there, since the directional derivative is k times the difference. Averaging gives $F_t(T)=F/U\le1$ on the support. In particular
$$
 p_i\le1,\qquad p_i^t+p_j^t-q_{ij}^t\le1\quad(q_{ij}>0).
 \tag{1}
$$

Write $D=2^{1/t}$ and $G_j=(3U)^k/(jD+7-j)^t-U$. For a sum of kth powers with j half weights and the rest unit weights, Hölder gives a lower bound $U+G_j$ since $\sum p_i=3U$. In general, for positive weights $c_i$ the denominator is $(\sum_i c_i^{-1/t})^t$.

Let A be a largest atom, w its mass, B its complement. Put $r=.76,\ \ell=2r-1,\ h=1-2/k,\ T=2/3$. The scalar tests used below are certified at the end.

## Small atom, $w\le\ell$

Pairs above r form a matching, since two incident pairs sum to at most $1+w$. Take up to two of those edges, taking two whenever possible. Keep the higher marginal endpoint of each and all unpaired points. With j points paired the sum of kth powers kept is at least $U+G_j$, by charging half weights on each pair. Subtract the kth powers of retained pair masses for a Bonferroni lower bound on F.

With zero or one edge the subtractions are at most $3Ur^t$ and $(3U-2r)r^t$ respectively, since dropping a point removes twice its marginal from the total pair sum $3U$. Both are strictly below the corresponding $G_j$. With two edges each retained paired endpoint has remaining row sum at most $2-r$, each entry at most r. Its sum of kth powers is at most $r^k+(2-2r)^k$ by convexity. Each pair among the three unpaired points has mass at most $U-2r$ since a draw contains at most one of three disjoint pairs. Thus the subtraction is at most
$2[r^k+(2-2r)^k]+3(U-2r)^k<G_4$, again impossible.

## A three-point inequality

For any triple S of mass v, label the points so that their pair masses are $v+a',v+b',v+c'$ on 12, 13, 23 respectively, with $a'$ largest. Then for $C=13/10$,
$$
 F_k(S)\ \ge\ (p_1^k+p_2^k)/2+p_3^k-Cv^k. \tag{2}
$$
Indeed inclusion-exclusion says the loss from the weighted sum is
$$
 (v+a')^k+(v+b')^k+(v+c')^k-v^k-(p_1^k+p_2^k)/2.
$$
Use $p_1\ge v+a'+b'$, $p_2\ge v+a'+c'$. For either $x=b',c'$, convexity gives
$$
 (v+a'+x)^k-(v+a')^k\ge (v+2x)^k-(v+x)^k.
$$
Thus the loss is at most the average over those two x of
$3(v+x)^k-(v+2x)^k-v^k$. For $v=0$ this is nonpositive. Otherwise differentiation gives the maximum at $(v+2x)/(v+x)=\alpha=(3/2)^{1/t}$, of value
$$
 v^k\big[(3/2)(2-\alpha)^{-t}-1\big]<Cv^k.
$$

## Intermediate atom, $\ell\le w\le h$

Apply (2) on A. For the intersection to hit both A and B it must contain a cross pair. Each cross pair has mass at most $1-w$, and their sum is twice the mass of draws meeting both sides, at most $6(1-w)$ by the three marginal bounds on A. Thus
$$
 F\ge F_k(A)+F_k(B)-6(1-w)^k.
$$

Join two points of B when their pair mass exceeds T. Each connected component has at most three vertices. Three edges of a star have sum at most twice the center marginal, and three edges of a four-vertex path have sum at most the sum of the two internal marginals, by counting in each draw. A connected graph on four vertices would contain one of these trees.

**No path of length two.** The joined pairs form a matching. Take a largest pair in B and keep its higher marginal endpoint and both remaining points. Among the three retained edges at most one exceeds T, and such an edge is disjoint from the largest pair. Its mass is at most $(U-w)/2$ since the two disjoint pairs cannot appear together or in A. By Bonferroni on the three retained points and (2) we now have four half weights and three full weights. The test
$$
 G_4>Cw^k+6(1-w)^k+2T^k+\max(T,(U-w)/2)^k
$$
excludes this case. Convexity in w reduces it to the two endpoints.

**A path of length two.** Write S for its three points, v for their atom mass and m for the marginal of the fourth B point. The atoms A and S and the event of including this fourth point are disjoint, so $v\le\min(w,U-w-m)$. All three edges from that point into S have masses at most T. Apply (2) also to S, subtracting at most $3T^k$ for the overlap with the fourth point. After setting m aside the six remaining weights are exactly
$$
 (1/2,1/2,1)\quad\text{on A},\qquad
 (1/2,1/2,1)\quad\text{on S}.
$$
Consequently the sufficient test is
$$
 \frac{(3U-m)^k}{(4D+2)^t}+m^k-U
 > C[w^k+\min(w,U-w-m)^k]+3T^k+6(1-w)^k. \tag{3}
$$
For fixed m the right side is convex on each side of $w=(U-m)/2$, so only the endpoints and the clipped breakpoint need checking.

## Large atom, $w\ge h$

Let $u=\sum_{i\in A}p_i/3$. Project to mass u on A and $U-u-p_j$ on each $B\setminus\{j\}$. These B masses are positive since $U>2$, sum to $U-u$, and retain the B marginals. When no draw splits A this law is already the input, and the initial optimization applies. Otherwise denote the masses of draws containing exactly one or exactly two A points by $s_1,s_2$, and set
$$
 e=u-w=(s_1+2s_2)/3,\qquad
 \theta=s_1/(3e),\qquad z=e/u\in(0,1-h].
$$
We prove that projection strictly decreases F.

### Bounds on the A contribution

Take an interval $f\le\theta\le g$ in $[0,1]$, and put $M=(1+3g)/2$. For $n=t,k$ define
$$
 J_{1,n}(x)=[3-(1-x)^n+3fnx(1-x)^{n-1}]/2,\quad
 J_{2,n}(x)=3-(1-x)^n-(1-(3f-1)x/2)^n.
$$
Use $J_n=J_{1,n}$ for $f<1/3$, and $J_n=\max(J_{1,n},J_{2,n})$ otherwise. Then
$$
 F_n(A)\ge u^nJ_n(z). \tag{4}
$$
In fact for X common A points, the indicator of $X>0$ is $(X-\mathbf{1}_{X=3}+\mathbf{1}_{X=1})/2$. Jensen bounds the integrated X below by $3u^n$, and one type-1 draw and $n-1$ copies of A give mass $ns_1w^{n-1}$ with $X=1$. This gives the first bound. For the second, the three A pair masses equal w plus nonnegative increments summing to $s_2$. Their nth powers sum to at most $(w+s_2)^n+2w^n$ by convexity. Inclusion-exclusion gives (4) using $s_2=3(1-\theta)e/2$.

From stationarity $F_t(A)=F/U\le1$ and (4),
$$
 1\ge u^t J_t(z)\ge h^t J_t(z)/(1-z)^t.
$$
The last expression is increasing in z. For the first function this follows immediately on division. For the second, with $y=1/(1-z)$, the quotient is $3y^t-1-[1+3(1-f)(y-1)/2]^t$ and $0\le3(1-f)/2\le1$. Obtain $d\le1-h$ with $h^t J_t(d)>(1-d)^t$ by bisection, so $z<d$.

Two monotonicity facts will be used. Each individual function entering $J_n$ is positive and concave on $[0,2/k]$, with value one and slope $n(1+3f)/2$ at zero. For the first, its second derivative is
$$
 -n(n-1)(1-x)^{n-3}[1-x+3f(2-nx)]/2.
$$
The second is immediate by convexity of powers. Thus $(J_k(x)-1)/x$ is nonincreasing, as a maximum of nonincreasing quotients. Also $(1+Mx)/J_t(x)^{1/t}$ is nondecreasing. Indeed for each individual t-th root P, concavity gives $P-xP'\ge1$ and $P'\le P'(0)\le M$, so $(1+Mx)/P$ has nonnegative derivative. Take the minimum of the resulting ratios. In particular,
$$
 u+Me\le (1+Mz)/J_t(z)^{1/t}\le H:=(1+Md)/J_t(d)^{1/t}. \tag{5}
$$

### Bounds on the B contribution

Write differences as original minus projected. For one unit of split mass with i points in A, let E be its points in B and $c=1-i/3$. The contributions to the differences for a B pair P and for the B atom labelled j are respectively
$$
 c-\mathbf{1}_{P\cap E\ne\varnothing},\qquad
 \mathbf{1}_{j\in E}-c.
$$
These follow by subtracting the projected values $p_j+p_l-U+u$ for a pair and $U-u-p_j$ for a label. The positive pair coefficients, summed before cancellation, total $(2/3)s_1+s_2=(3+\theta)e/2$, with each at most $(2/3)s_1+s_2/3=(1+3\theta)e/2\le Me$.

If every original B pair mass is at most Q, each positive one has projected mass at most $ub$, where
$$
 b=1-U+2((1+Q^t)/2)^{1/t}.
$$
This follows from (1) and convexity, dividing the projected pair formula by $u\le1$ and using $p_j+p_l<U$. For zero original pair mass, $p_j+p_l\le U-w$ since neither point occurs on A, so its projected mass is at most $e\le ud$. We check $b\ge d$ for the final bound. For positive original masses we can improve Q starting from one by
$$
 Q\longleftarrow\min(Q,H+b-1)
$$
since original pair mass is at most $u+b-1+Me$, by the bound on the positive differences and $p_j+p_l-U+u\le b-1+u$. Use (5).

On the linear segment from projected to original, let $q_P(\lambda)$ and $v_j(\lambda)$ be the pair and labelled atom masses. The increase in B failure upon projection is the integral of the derivative of
$\sum_P q_P(\lambda)^k-\sum_j v_j(\lambda)^k$, by inclusion-exclusion with fixed singletons. In this derivative, negative atom differences can be canceled by negative pair differences since $q_P(\lambda)\ge v_j(\lambda)$ whenever P avoids j. Work per unit of split mass.

* For type 1, each of the two labels outside E uses the two pairs joining E to the other outside label, each with available coefficient $1/3$, covering $2/3$.
* For type 2, each of the three labels outside E uses a distinct pair joining E to a different outside label by a cyclic shift, with available coefficient $2/3$, covering $1/3$.

Dropping remaining nonpositive derivative terms leaves only positive pair coefficients. Since $q_P(\lambda)\le u(b+\lambda Mz)$, the derivative is at most $k(3+g)e\,u^t(b+\lambda Mz)^t/2$. Integrating gives
$$
 \frac{F_k^{\rm projected}(B)-F_k(B)}{u^k}
 \le\frac{3+g}{2M}[(b+Mz)^k-b^k].
$$

### Comparing the two sides

The original overlap between A and B has mass at most $6e(3e)^t$, since each cross pair has mass at most $s_1+s_2\le3e$ and their sum is twice this split mass. The projected overlap vanishes. By (4), the normalized A gain is at least $J_k(z)-1$. It suffices to check
$$
 \frac{3+g}{2M}[(b+Md)^k-b^k]+6d(3d)^t<J_k(d)-1.
$$
Indeed after division by d the left side is increasing by the binomial theorem and the right side is nonincreasing as shown above, so this implies the same strict inequality at z. This proves strict improvement in the split case and completes the proof.

## Exact verification

The [standalone checker](middle.py) verifies every numerical inequality by rational arithmetic. L and V enclose U, and the code uses D rounded upward. In (3) on a marginal interval from a to b, the left side is bounded below by minimizing the relaxed expression over all marginals from zero to b. The right side uses V and a, including in locating its breakpoint. For (5) the code rounds $J_t(d)^{-1/t}$ upward and similarly rounds the pair bounds upward. The function called root returns an upper bound within $10^{-8}$ by integer comparisons.
