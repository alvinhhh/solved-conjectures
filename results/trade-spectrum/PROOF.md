# Three profile coordinates suffice for the three-trade test

**Box theorem.** Give each lattice point of a finite axis-parallel integer box in three dimensions one of two colors, W and L. If their convex hulls intersect, then for some $k\in\{2,3\}$ the sum of $k$ points of W equals the sum of $k$ points of L, allowing repetitions.

Call such an equality a **trade of length $k$**. The theorem applies to arbitrary colorings. It gives the three-dimensional box case of [Kashimura, Numata and Takemura, Conjecture 5.1](https://arxiv.org/pdf/1002.2839#page=17). The last section applies it to [Freixas, Freixas and Kurz, Question 8.1](https://arxiv.org/pdf/1603.00329v2#page=21).

The proof first reduces the problem to two kinds of configurations. In a tetrahedron, four auxiliary lattice points would each have to leave the box along a different axis. In the five-vertex case, three excluded points exhaust the available axes and force a fourth point into the box.

Besides Pick's theorem, the lattice input is [Blanco and Santos, *Lattice 3-polytopes with few lattice points*, Theorem 3.3](https://arxiv.org/pdf/1409.6701#page=8), for the convex-position case.

## 1. Minimal witnesses

Assume there is no such short trade. Suppose the hulls meet. Choose a subconfiguration with meeting hulls minimizing first the affine dimension of its union, then the volume of the hull in that dimension, then the number of points. Write $K$ for that hull and $d$ for its affine dimension. By inclusion minimality there is a signed affine dependence, positive on W and negative on L, with no zero coefficients. Its space of affine dependences is one-dimensional. Otherwise perturb the signed relation along an independent dependence to the first zero coefficient, obtaining a smaller witness. Thus in dimension $d$ there are $d+2$ points, every proper subset affinely independent. Dimension zero is impossible.

If both colors have at least two points, all points are vertices of K. Indeed a nonvertex gives a dependence of singleton-versus-rest form. Moreover K contains no further lattice point. To see this, express an extra point z of W as a convex combination of the vertices. If all the mass is on L, use z against those L vertices, which yields smaller dimension or volume. Otherwise start with the original equality of positive weighted sums, add a positive multiple of z to the W side, and subtract the same multiple of its convex expression from that side. This increases L coefficients when moved across. Stop when the first original W coefficient vanishes. The new witness omits an extreme point of K, so has smaller dimension or volume. The same argument works for z of L.

If one color is a singleton, call it W and write the L vertices as $v_1,\ldots,v_{d+1}$. Then K is a simplex with an interior W point. No other lattice point of K can be L, by the same replacement argument applied to L. A nonvertex boundary point of W gives a lower-dimensional witness on a face. Hence the only boundary lattice points are the vertices, and all interior lattice points are W.

Here are two useful observations in this simplex case.

1. Let x be an interior lattice point with barycentric coordinates $x_i>0$. No L point $z$ in the box and the affine span of $K$ can have all its barycentric coordinates $\mu_i<1$ relative to K, even if some are negative. Indeed choose i minimizing $x_i/\mu_i$ over positive $\mu_i$. Subtract that multiple of the barycentric expression for z from that for x. This expresses x as a convex combination of z and the old vertices other than $v_i$. Replacing $v_i$ by z multiplies the volume by $\mu_i\in(0,1)$, a contradiction.
2. For $d\ge2$ there are two interior lattice points x,y, possibly equal, with $\alpha_i=x_i+y_i<1$ for every i. Equality to 1 in any coordinate is impossible, since then $x+y-v_i$ is a nonvertex boundary lattice point. Suppose instead that for each pair there is an index i with $x_i+y_i>1$. Then $x+y-v_i$ has strictly positive barycentric coordinates summing to one and is an interior lattice point. Consequently the finite nonempty set of interior barycentric vectors reduced modulo $\mathbb Z^{d+1}$ is closed under addition. It contains zero by taking successive multiples of one element, impossible for strictly interior barycentric vectors.

## 2. Dimensions one and two

The planar conclusion also follows from [Kashimura, Numata and Takemura, Theorem 4.2](https://arxiv.org/pdf/1002.2839#page=10) in the lattice of the affine span. We give a short proof to keep the reduction explicit.

In dimension one the endpoints of a minimal segment are L and all interior lattice points W. The first and last interior lattice points sum to the sum of the endpoints.

In dimension two an empty convex lattice quadrilateral is a parallelogram. In the affine plane lattice take one primitive diagonal to $(0,0),(1,0)$. The remaining points are $(a,1),(b,-1)$ by Pick's theorem on the two empty triangles. Crossing of the diagonals gives $0<(a+b)/2<1$, hence $a+b=1$. The two colors occupy the two diagonals. For a triangle in the singleton case take x,y from observation 2. Then $v_1+v_2+v_3-x-y$ has positive barycentric coordinates $1-\alpha_i$ summing to one, hence is a third W point giving a three-trade.

Thus every affine plane slice is strictly separable by color under the no-short-trade hypothesis, since the same minimality argument works inside the slice. Only lattice saturation in the hull was used here. In particular, if there is a nonconstant weak separating affine functional on a full-dimensional box, any common point of the hulls must come from the two colors on its tie plane. The preceding argument settles that case. The remaining proof covers full-dimensional witnesses.

## 3. A minimal tetrahedron with interior points is impossible

Take x,y and $\alpha$ from observation 2, now with four vertices. The following points **must all be outside the box**.

* $X_i=x+y-v_i$. If feasible, this is W by absence of a two-trade. Its i-th barycentric coordinate is $\alpha_i-1<0$, the others positive. The segment from x to $X_i$ therefore meets the opposite L facet. The hull of this facet with x and $X_i$ has volume $(x_i+1-\alpha_i)\operatorname{vol}K=(1-y_i)\operatorname{vol}K$, by adding the two pyramids over that facet. This contradicts minimality.
* $Y_i=\sum_{j\ne i}v_j-x-y$. If feasible, this is L by absence of a three-trade. Its barycentric coordinates are $-\alpha_i$ at i and $1-\alpha_j$ elsewhere, contradicting observation 1.

Here is why three coordinates cannot exclude all eight points. In fact, four suitably chosen points suffice. Permute the vertices so $\alpha_1\le\alpha_2\le\alpha_3\le\alpha_4$. The coefficients lie in $(0,1)$ and sum to two. If $\alpha_2+\alpha_3<1$, exchange the two lists $X,Y$, replace all $\alpha_i$ by $1-\alpha_i$ and reverse the indexing. This does exchange the lists, since their points are

$$
 X_i=\sum_j\alpha_jv_j-v_i,\qquad Y_i=\sum_j(1-\alpha_j)v_j-v_i.
$$

Thus we may assume that among $2,3,4$ every pair of coefficients sums to at least one.

Consider $X_2,X_3,X_4,Y_1$. Normalize a coordinate of the box affinely to $[0,1]$ and write $f_i$ for its value at $v_i$. Put $S=\sum\alpha_i f_i$. The normalized coordinate of $X_i$ is $S-f_i$. Suppose this coordinate excludes $X_i$ for some $i\in\{2,3,4\}$. By reflection we may take $S<f_i$. For the two other indices $j,k$ of that triple,

$$
 S\ \ge\ \alpha_i f_i+(1-\alpha_i)(f_j+f_k)
 \ >\ \alpha_i S+(1-\alpha_i)(f_j+f_k).
$$

Therefore $f_j+f_k<S<f_i\le1$. In this coordinate $X_j$ and $X_k$ both fit, and the value $f_i+f_j+f_k-S$ of $Y_1$ lies between zero and one. Consequently each coordinate excludes at most one of our four points. Three coordinates cannot suffice. This proves the contradiction, including when the two interior points coincide.

## 4. Five vertices in convex position are impossible

Here $K$ has exactly five lattice points by Section 1. The unique dependence has three terms of one sign and two of the other. Thus the circuit has signature $(3,2)$ and [Blanco and Santos, Theorem 3.3](https://arxiv.org/pdf/1409.6701#page=8) gives lattice width one. In other words, a primitive integral linear form assumes only two consecutive values on the five points. Its two parallel layers contain three and two points, since four coplanar points would contradict affine independence of every proper subset. Each layer has both colors, by applying the width functional to the signed relation.

Exchange the color names if necessary. The first layer consists of O of color L and $O+a,O+b$ of color W. The second has P of color W and Q of color L. The first triangle is empty, so a,b form a basis for the rank-two lattice of layer differences by Pick's theorem. The relation and the layer heights give

$$
 d=Q-P=p a+q b,\qquad p,q\in\mathbb Z_{>0}.
$$

Indeed the coefficients of P and Q have equal magnitude by the layer heights. Scaling these magnitudes to one, the relation becomes

$$
 p(O+a)+q(O+b)+P=(p+q)O+Q.
$$

The coefficients p,q are positive by the color signs and integral by the lattice basis property. The segment PQ is primitive, so $\gcd(p,q)=1$. Order the triangle points so $p\ge q$. If equal, both are 1 and $(O+a)+(O+b)+P=2O+Q$ is a three-trade. Hence $p>q$.

Use normalized volume (six times ordinary volume). The hull of the triangle and segment here has normalized volume $1+p+q$. Indeed use lattice coordinates with O at zero and $a,b,P-O$ the coordinate basis, which is unimodular by width one and the layer basis property. The tetrahedron on the triangle and P has volume 1. Q has barycentric coordinates $(-p-q,p,q,1)$ in that tetrahedron, so the only added pyramid is over the facet opposite O and has volume $p+q$. This calculation applies equally to any segment in the second layer with displacement a nonnegative integral combination of a,b. Translating its initial point within the layer has no effect. Whenever the initial point is W and the terminal point L, the displayed type of dependence gives meeting hulls, also if one coefficient vanishes.

First, $O+a+b$ cannot belong to the box. Otherwise it is W by absence of a two-trade. Using the new triangle directions a and $a+b$, a lattice basis, the same segment has coefficients $p-q,q$, giving meeting hulls with smaller volume $1+p$.

Choose integers r,s and $r',t$ such that

$$
 r+r'=p,\quad s+t=q,\quad rt-r's=1,\quad
 r>s\ge0,\qquad r'\ge t\ge1.
$$

For example take $1\le r\le p-1$ with $rq\equiv1\pmod p$ and $s=(rq-1)/p$. Then $s<q$, $r>s$ and $r'q=pt-1\ge qt$. Put

$$
 u=r a+s b,\qquad v=r'a+t b.
$$

Both $P+u$ and $P+v$ are outside the box. If the first belongs, either the segment from P to it or the segment from it to Q goes from W to L. Using that segment gives a smaller witness by the volume formula with coefficients $(r,s)$ or $(r',t)$. For the second point the same two displacements occur in reverse order.

Return to the **original box coordinates**, allowing only permutations, reflections and translations so the box has lower corner zero. No one coordinate excludes both $P+u$ and $P+v$. They cannot fail on the same side, since they sum to $P+Q$. If they fail on opposite sides in coordinate i, then $u_i,v_i$ have opposite signs and $|u_i-v_i|$ exceeds that side length. But

$$
 a=t u-s v,\qquad b=-r'u+r v,
$$

so $a_i,b_i$ have opposite signs and $|a_i-b_i|\ge |u_i-v_i|$, impossible because $O+a,O+b$ are in the box.

Choose coordinate 1 where $P+u$ fails, and coordinate 2 where $P+v$ fails. Reflect to make both failures below zero. Because $P,Q=P+u+v$ belong, we have

$$
 u_1<0<v_1,\qquad v_2<0<u_2.
$$

In these coordinates $a_i,b_i$ have opposite signs, so $O+a+b$ fits between $O+a$ and $O+b$ coordinatewise there. Its exclusion must be in coordinate 3. Reflect that coordinate to place the failure above its upper bound $n_3$. Then $a_3,b_3>0$.

Consider the point

$$
 Z=O+a+b-d=O-(p-1)a-(q-1)b.
$$

It belongs to the box. Indeed its displacement is

$$
 Z-O=-(r'+1-t)u+(r-s-1)v.
$$

The first unsigned coefficient lies in $[0,r']$, the second in $[0,r]$. In coordinates 1 and 2 this displacement therefore lies between zero and $b_i=-r'u_i+r v_i$, so Z fits there. In coordinate 3,

$$
 O_3>n_3-a_3-b_3\ge P_3+(p-1)a_3+(q-1)b_3
$$

because Q fits. Thus $P_3<Z_3\le O_3$.

Finally Z is L. Otherwise O would be in the convex hull of the three W points $Z,O+a,O+b$, since

$$
 (p+q-1)O=Z+(p-1)(O+a)+(q-1)(O+b),
$$

contradicting Section 2. Consequently

$$
 (O+a)+(O+b)+P=O+Z+Q
$$

is a three-trade. This exhausts all possible minimal witnesses and proves the claim.

## 5. From profiles to voters

A simple game declares each subset of the voters winning or losing. The empty set loses, the full set wins, and supersets of winners win. Two voters belong to the same type if interchanging them preserves all outcomes. A complete game orders its types by desirability, so replacement by a more desirable voter never turns a win into a loss. An ordinary trade balances occurrences of every voter on its two sides. Its winning coalitions may be arbitrary. This is the test in [Question 8.1](https://arxiv.org/pdf/1603.00329v2#page=21).

The following lift is the profile principle of [Freixas, Freixas and Kurz, Lemma 4.1](https://arxiv.org/pdf/1603.00329v2#page=8).

For three intrinsic types of sizes $n_1,n_2,n_3$, every integer profile in $\prod_i[0,n_i]$ occurs, and its color is well defined. A profile trade lifts to a coalition trade. For each class independently fix a cyclic ordering of its players and start at the same player on each side. On each side allocate the requested numbers in successive blocks along this cycle, continuing from the previous block. A block has size at most the class size, so no player repeats within a coalition. The equal totals on the two sides give the same individual multiplicities.

Thus a game with no trade of length at most three has disjoint profile hulls by the claim. Strict affine separation gives a weight per class with a positive gap between maximum losing score and minimum winning score. Any negative weight can be set to zero without closing this gap. For winners compare with the winning profile obtained by increasing that coordinate to its maximum, and for losers compare with the losing profile obtained by decreasing it to zero. In detail, if the old weight is $c<0$, the new winning score is at least the old minimum winning score minus $c n_i$, and the new losing score is at most the old maximum losing score. Repeat as needed. The empty coalition loses at score zero, so we can choose a positive quota in the gap and assign each player their class weight. Conversely weightedness precludes every trade by summing scores.

This proves the assertion for three types without restriction on the number of shift-minimal winning profiles. The same conclusion holds for fewer types by using degenerate intervals. In particular no such game can have shortest trade length four. Combined with [the four-type construction and its extensions](FOUR.md), this gives exactly $t\ge4$ in [Question 8.5](https://arxiv.org/pdf/1603.00329v2#page=22).
