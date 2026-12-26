# Four-index sums in Euclidean space

Let $n\ge3$ and let $F=(v_i)_{i=1}^m$ range over finite indexed families in the closed Euclidean unit ball of $\mathbb R^n$ with $m\ge4$ and $\sum_i v_i=0$. Vectors may repeat. In the notation of the [general theorem](PROOF.md), put

$$
M_4(F)=\min_{|A|=4}\left\|\sum_{i\in A}v_i\right\|^2,\qquad
T(4)^2=\sup_F M_4(F),\qquad
p=n+1,\qquad R(a,q)=\frac{q(a-q)}{a-1}\quad(a\ge2).
$$

Selections use distinct indices. The supremum is over all lengths, as in [Pinasco, §4](https://arxiv.org/pdf/2611.39059v1#page=8).

**Theorem.** The following table gives $T(4)^2$ and exactly the lengths at which $M_4(F)=T(4)^2$ is possible. In the length column $l$ ranges over positive integers. Sections 2, 4, 5 and 6 describe all attaining families up to permutation and orthogonal transformation.

$$
\begin{array}{c|c|l}
n&T(4)^2&\text{Lengths}\\ \hline
3&16/13&8l\\
4&11/8&13l,\ 13l-5\\
5&8/5&6l,\ 6l+1,\ 6l+2,\ 8l\\
6&2&7l,\ 7l+1\\
n\ge7&4(n-3)/n&(n+1)l
\end{array}
$$

At each other fixed length the maximum is strictly smaller, by compactness of the set of families of that length and continuity of the finite minimum. We do not compute those separate maxima.

For $n=3,4,5$ this answers [Pinasco, §7](https://arxiv.org/pdf/2611.39059v1#page=11) at $k=4$. The gaps from $L=R(p,\lfloor p/2\rfloor)$ are $4/39,1/8,1/5$, respectively. The value in dimension three also follows from [the dimension-three theorem, Part I](THREE.md). In dimension four we prove sharpness of Pinasco's eight-member example. In dimension five a single centered regular unit simplex attains the fixed-cardinality optimum, so the observation in §7 about a single simplex does not extend to every remaining fixed cardinality. For $n=6$ the value is already given by [Pinasco, Corollary 5.1](https://arxiv.org/pdf/2611.39059v1#page=9), and for $n\ge7$ by [Corollary 4.1](https://arxiv.org/pdf/2611.39059v1#page=8).

For context, Zixuan He's [*Uniform strict gaps for fixed-cardinality zero-sum subset sums*](https://api.datacite.org/dois/10.5281/zenodo.24914319) reports strictness for every noncentral cardinality in dimensions at least three and describes arbitrary-accuracy bounds. This account is limited to the abstract. We make no priority claim for strictness or approximation. The arguments concern $k=4$ and use no eventual threshold.

## 1. Preliminaries

In each dimension let $B$ denote the proposed value in the table. We assume $M_4(F)\ge B$ throughout the necessity arguments. We will obtain equality and determine the possible families, then check the converse.

### Reduction and rounding

We use the affine reduction of [Ambrus, Bárány and Grinberg](https://arxiv.org/abs/1502.04027v2) and the rounding inequality of [Tinarrage](https://arxiv.org/pdf/2606.25854v1#page=23) in the form of [Pinasco, Lemma 2.1 and Theorem 3.1](https://arxiv.org/pdf/2611.39059v1#page=4), including Pinasco's equality case.

Write $V$ for the matrix of vector columns. The polytope

$$
\{z\in[0,1]^m:\ \textstyle\sum_i z_i=4,\ Vz=0\}
$$

contains $(4/m)\mathbf1$. At each vertex the augmented columns $(v_i,1)$ of the fractional entries are independent, since a dependence permits small perturbations of both signs. Thus there are at most $p$ fractional entries. An integral point gives a zero four-sum and one fractional entry is impossible. If there are $a\ge2$ fractional entries $x_i$, their sum $q$ is an integer with $1\le q\le\min(4,a-1)$. Keep the $4-q$ ones and round the $x_i$ to binary entries $y_i$ of sum $q$. The selected sum is exactly $\sum_i(y_i-x_i)v_i$ on the fractional indices. The minimum squared error is at most $R(a,q)$. For $2\le q\le a-2$ equality requires a centered regular unit simplex and $x_i=q/a$ for all $i$. The rounding bound itself applies to any such list of vectors and coefficients, independently of the affine reduction.

For $q=1$ or $a-1$ the bound is one, also seen by selecting one index with probabilities $x_i$ or omitting one with probabilities $1-x_i$ and using the variance bound. For $a\le6$ the only larger costs are

$$
\begin{array}{c|c|c}
a&q&R(a,q)\\ \hline
4&2&4/3\\
5&2,3&3/2\\
6&2,4&8/5\\
6&3&9/5 .
\end{array}
$$

We may restrict to the positive support of a feasible point by fixing the other coordinates at zero. This gives a face, so its vertices satisfy the same tests. The restricted vectors need not sum to zero.

### Two geometric estimates

For positive weights $t_i<1/2$ of sum one on vectors $u_i$ in the ball set $c=\sum t_i u_i$. Suppose $\|u_i+u_j-2c\|^2\ge B$ for $i\ne j$. Fix $i$ and let $w$ be the mean of the other vectors with probabilities $t_j/(1-t_i)$. The mean of the error is $(1-2t_i)(u_i-w)$ and the variance is at most $1-\|w\|^2$. Thus

$$
B\le1-\|w\|^2+(1-2t_i)^2\|u_i-w\|^2
\le\frac1{1-(1-2t_i)^2}.
\tag{1}
$$

Indeed for $D=(1-2t_i)^2$ the middle expression is at most $1-z^2+D(1+z)^2=1/(1-D)-(1-D)(z-D/(1-D))^2$ at $z=\|w\|$.

For a centered regular unit simplex $u_1,\ldots,u_b$ write $U$ for its column matrix. Then $U^{\mathsf T}U=(b\,\mathrm{Id}-\mathbf1\mathbf1^{\mathsf T})/(b-1)$, $\ker U=\mathbb R\mathbf1$ and

$$
\|Ut\|^2=\frac{b\sum_i t_i^2-(\sum_i t_i)^2}{b-1}.
\tag{2}
$$

In particular, for nonnegative integer counts of sum $s\le b$, the squared norm is at least $R(b,s)$, attained by distinct labels. Following the polytope argument of [Pinasco, §5, equation (9)](https://arxiv.org/pdf/2611.39059v1#page=9), for $1\le s\le b/2$ and $z$ in the span,

$$
\min_{|T|=s}\langle z,u_T\rangle\le-\frac{s}{b-1}\|z\|,
\qquad u_T=\sum_{i\in T}u_i.
\tag{3}
$$

For $z\ne0$ equality requires $z/\|z\|$ to be a vertex, allowing either sign of a vertex when $2s=b$. Indeed the convex hull of the $u_T$ in the span is given by

$$
-\frac{s}{b-1}\le\langle u_i,y\rangle\le\frac{b-s}{b-1}.
$$

Write $y=Ut$ uniquely with $\sum t_i=s$. The inverse is $t_i=(s+(b-1)\langle u_i,y\rangle)/b$, so these inequalities say $0\le t_i\le1$. The coefficient polytope has only binary vertices by perturbing two fractional coordinates. The point $-sz/((b-1)\|z\|)$ belongs to the hull. Equality requires a boundary point since a nonzero linear functional cannot be minimized in the relative interior here. An active lower inequality forces a positive vertex direction for $z$, and an upper one requires $2s=b$ and a negative vertex direction.

## 2. Dimension three

Here $B=16/13$. We give the non-strict argument using the tetrahedra and notation of [Part I of the dimension-three proof](THREE.md). Up to the stated symmetries, after multiplying every member by $\sqrt{13}$, the attaining family consists of $3h$ copies of each $A$ type and $h$ copies of each $B$ type, $h\ge1$ integral, where

$$
A_\pm=(-1,\pm\sqrt{12},0),\qquad B_\pm=(3,0,\pm2).
$$

### Four groups

The reduction forces $a=4,q=2$. Keep the two ones and four fractional members, of total vector sum $2c$. Then $2c=\sum_{i\text{ fractional}}(1-x_i)v_i$, so $c$ has a convex representation with all weights below $1/2$. The complement of every pair gives

$$
\|v_i+v_j-2c\|^2\ge B\qquad(i\ne j).
\tag{4}
$$

Every convex representation on these six indices has all weights below $1/2$. Otherwise interpolation would give weight $1/2$ at some $i$, and $2c-v_i$ would be a convex combination of the others. The mean squared distance from that mean is at most one, contradicting (4). Support of size at most three is impossible by rounding twice the weights to a pair with squared error at most one. Hence any representation on four indices uses positive weights and affinely independent vectors, since a dependence would permit perturbation until a weight vanished.

Fix such a tetrahedron and write $c=\sum_{i=1}^4t_i v_i$. Apply (1) to these weights and to $t'_i=1/2-t_i$. For $c'=\sum_i t'_i v_i$ we have $2c'=\sum_i v_i-2c$, so each new pair error is the negative of the complementary error. Consequently

$$
\sqrt3/8\le t_i\le1/2-\sqrt3/8,\qquad |t_i-1/4|<0.0335.
$$

The strict decimal estimate uses $\sqrt3/8>433/2000$. For another member $v=\sum_i\alpha_i v_i$, $\sum_i\alpha_i=1$, increase its weight to $\tau=\min_{\alpha_i>0}t_i/\alpha_i$. The other weights become $t_i-\tau\alpha_i$. Exactly one vanishes by the support bound. If its label is $j$, the new tetrahedron satisfies the same weight bounds. Thus $\alpha_j=t_j/\tau$ lies between $433/567$ and $567/433$, and $|\alpha_i|<134/433$ for $i\ne j$. In particular

$$
0.76<\alpha_j<1.32,\qquad |\alpha_i|<0.31\quad(i\ne j).
$$

Assign $v$ to label $j$ and the original vertices to their own labels. After this replacement the coordinates of another member change from $\beta$ to $\beta'_j=\beta_j/\alpha_j$, $\beta'_i=\beta_i-\beta'_j\alpha_i$ for $i\ne j$. A member of label $j$ has $\beta'_j>0.76/1.32>0.31$, so retains its label. For a member of label $i\ne j$, $|\beta'_j|<0.31/0.76<0.41$ and the other coordinates except $i$ are below $0.31+0.41\cdot0.31<0.76$ in absolute value. Again the label persists. This includes the previous basis members. Successive replacements show that every transversal, one index per group, represents $c$.

### Equality on each transversal

Fix a transversal. Write $y_i=v_i-c$, $r_i=\|y_i\|^2$, $s_i=1-\|v_i\|^2$, $\delta_i=t_i-1/4$, $T=\sum_i y_i$, $A=\sum_i t_i r_i$ and

$$
a_{ij}=\|y_i+y_j\|^2-B\ge0\quad(i\ne j),\qquad D=\sum_{i<j}a_{ij}.
$$

Since $\sum t_i y_i=0$, summing against $t_j$ off the diagonal gives $A+(1-4t_i)r_i$ for the row of squared norms. Hence

$$
\delta_i(4r_i-B)=A-3B/4-\sum_{j\ne i}t_j a_{ij}.
$$

Using $\sum\delta_i=0$, expand the square and substitute this identity to obtain

$$
\begin{aligned}
2\left\|\sum_i\delta_i y_i\right\|^2
&=\sum_i\delta_i^2(4r_i-B)+2\sum_{i<j}\delta_i\delta_j a_{ij}\\
&=-\tfrac14\sum_{i<j}(\delta_i+\delta_j)a_{ij}.
\end{aligned}
$$

Indeed the coefficient on each edge is $2\delta_i\delta_j-\delta_i t_j-\delta_j t_i$. As $T=-4\sum\delta_i y_i$, this gives

$$
\|T\|^2=-2\sum_{i<j}(\delta_i+\delta_j)a_{ij}\le(67/500)D.
$$

The transversal itself is a four-set, so $\|4c+T\|^2\ge B$. Expanding $D=2\sum r_i+\|T\|^2-6B$ and using $13B=16$ gives

$$
0\ge B-\|4c+T\|^2
=2D+4\sum_i s_i-3\|T\|^2
\ge(799/500)D+4\sum_i s_i\ge0.
$$

Thus $D=0$, $T=0$, every norm is one and $\|c\|^2=1/13$, so $E=1/13-\|c\|^2=0$ in the notation of Part I. All six centered pairs on the transversal attain $B$, and affine independence gives uniform weights. All transversals sum to $4c$. Changing one index at a time shows that each group consists of identical vectors and has zero variance. If one type occurred three times, the full sum $2c$ would be $4c$ plus twice that unit vector, impossible. The sizes are therefore $2,2,1,1$.

Before scaling, the doubled types sum to $-2c$ and the single types to $6c$, by subtracting the sum without multiplicities from the full sum. Unit norms make each of the two differences perpendicular to $c$. Taking the alternating sum of the four mixed pair equalities makes the differences mutually perpendicular. The two half-differences therefore have lengths $\sqrt{12/13}$ and $2/\sqrt{13}$. Taking the first axis along $c$ and scaling by $\sqrt{13}$ gives the displayed coordinates.

### Additional members and converse

For an additional scaled member $x=(s,y,z)$ put $d=\|x\|^2\le13$. Test it against $A_++A_-+B_\pm$ and $A_++A_-+A_\pm$. These triples are available since both $A$ types occur twice. The squared norm threshold in scaled coordinates is $16$, giving

$$
d\ge11-2s+4|z|,\qquad d\ge6s-5+2\sqrt{12}|y|.
$$

It follows that $-1\le s\le3$, $|z|\le(1+s)/2$ and $|y|\le\sqrt3(3-s)/2$. Consequently

$$
d\le s^2+\tfrac14(1+s)^2+\tfrac34(3-s)^2=2s^2-4s+7.
$$

Comparing with $11-2s$ and $6s-5$ gives $(s+1)(s-2)\ge0$ and $(s-2)(s-3)\ge0$. At $s=2$ we must have $d=7$ and $y=z=0$, impossible. At $s=-1$ one has $d=13,z=0$, and at $s=3$ one has $d=13,y=0$. This gives just the four specified types. The last two coordinates balance the signs within each type, and the first balances the two types in ratio three to one. Thus there are $3h$ copies of each $A$ type and $h$ copies of each $B$ type, $h\ge1$.

Conversely, if a selection of four has $j$ members of type $B$, its first component is $4(j-1)$, of absolute value at least four unless $j=1$. In that case the other two components have absolute values at least $\sqrt{12}$ and $2$ respectively, and both minima are attainable simultaneously. This proves sufficiency and the value $16/13$ after rescaling.

## 3. Laws on lines of feasible coefficients

We record the construction common to dimensions four and five. Suppose a vertex has one full entry and $n+1$ fractional entries. Retain these $N=n+2$ indices. The independent fractional augmented columns give rank $n+1$, so

$$
\sum_i z_i=4,\qquad Vz=0
$$

define an affine line. Any nonzero direction moves the full coordinate, by independence of the remaining columns. Its inward sign gives a feasible move since the others are interior. Thus the intersection with the box is a nondegenerate segment. In the two applications we will show that every endpoint again has one full entry and the others fractional. The full labels then differ since the first full coordinate strictly decreases towards the other end. In particular all coordinates are interior between endpoints.

### Choosing the second moment

For a random point $Z$ on the line put

$$
u=\mathbb E\|Z\|^2,\qquad d_i=\mathbb E[Z_i(1-Z_i)],\qquad \sum_i d_i=4-u.
$$

We need $d_i\ge0$ and a lower bound on $u$. Parametrize the segment by $z(t)=a+tb$, $0\le t\le1$. For $b_i\ne0$ consider the continuous functions

$$
h_i(t)=z_i(t)(1-z_i(t))/b_i^2.
$$

The minimum is uniquely zero at each endpoint, with different minimizing labels. If the minimizer were everywhere unique it would be locally constant on a connected interval. Thus at an interior point at least two labels tie for the minimum $h>0$. Take the two points

$$
Z_+=z(t)\pm\sqrt h\,b
\tag{5}
$$

with equal probabilities. They may leave the box but obey the affine identities. For this law

$$
d_i=z_i(t)(1-z_i(t))-hb_i^2\in[0,1/4]
$$

even for constant coordinates, and at least two $d_i$ vanish. Hence $u_+=\mathbb E\|Z_+\|^2\ge4-(N-2)/4$, at least $3$ for $N=6$ and $11/4$ for $N=7$.

Take a target $U<u_+$ and an endpoint of squared norm $u_-$. If $u_-\ge U$ take that endpoint deterministically. Otherwise give (5) weight $(U-u_-)/(u_+-u_-)$ and the endpoint the rest. This mixture has $u=U$ and still has $d_i\ge0$. In particular $U\le u\le4$, and $u>U$ occurs only with a deterministic endpoint.

### Omission probabilities

Set

$$
\alpha=\frac{12}{16-u},\qquad \eta=\frac{4\alpha}3,\qquad
a_i=\alpha\mathbb E Z_i^2+\eta d_i,\qquad
p_{ij}=1-a_i-a_j+\alpha\mathbb E[Z_iZ_j]\quad(i\ne j).
\tag{6}
$$

We will construct nonnegative weights on omitted sets of size $N-4$ such that the total weight omitting both $i,j$ is $p_{ij}$. For $N=6$ these are the pair weights themselves. For $N=7$ we must construct triple weights. In both cases

$$
\sum_i a_i=\alpha(16-u)/3=4,\qquad
3a_i=\alpha\mathbb E[4Z_i-Z_i^2],
$$

so

$$
\sum_{j\ne i}p_{ij}=N-5-(N-2)a_i+3a_i=(N-5)(1-a_i).
$$

Each omitted set through $i$ contributes $N-5$ times to this row. Thus the omission marginal is $1-a_i$, and their sum $N-4$ gives total weight one. For the indicator $Y$ of the four remaining indices, inclusion-exclusion gives $\mathbb E[Y_iY_j]=a_i+a_j-1+p_{ij}=\alpha\mathbb E[Z_iZ_j]$ off the diagonal. Since $Y_i^2=Y_i$, we have

$$
\mathbb E[YY^{\mathsf T}]=\alpha\mathbb E[ZZ^{\mathsf T}]+\eta\operatorname{diag}(d).
$$

Using $VZ=0$ identically,

$$
B\le\mathbb E\|VY\|^2=\eta\sum_i d_i\|v_i\|^2
\le\frac{16(4-u)}{16-u}.
\tag{7}
$$

The last function has derivative $-192/(16-u)^2$. We choose $U$ so its value at $U$ is $B$. Thus once the weights are constructed we must have $u=U$, every positively weighted four-set has squared sum $B$, and every vector with $d_i>0$ has unit norm.

For later expansions, with $s=Z_i+Z_j$ the formula for $p_{ij}$ reads

$$
\begin{aligned}
p_{ij}&=1-\eta\mathbb E s+(\eta-\alpha)\mathbb E(Z_i^2+Z_j^2)+\alpha\mathbb E[Z_iZ_j],\\
6p_{ij}/\alpha&=8-u/2-8\mathbb E s+3\mathbb E s^2-\mathbb E(Z_i^2+Z_j^2).
\end{aligned}
\tag{8}
$$

## 4. Dimension four

Here $B=11/8$. Let $a$ be a unit vector and $u_1,\dots,u_4$ the vertices of a centered regular unit tetrahedron in $a^\perp$. Define

$$
t=\sqrt{39}/8,\qquad b_i=-\tfrac58a+t u_i.
$$

The extremizers consist of $h$ copies of each $b_i$, $(5h+\epsilon)/2$ copies of $a$, and $\epsilon$ copies of $-a/2$, where $h$ is a positive integer, $\epsilon\in\{0,1\}$ and $h+\epsilon$ is even.

### Reduction to six indices

First suppose five vectors $u_i$ in the ball satisfy the hypotheses of (1). Every $t_i<1/4$, since otherwise (1) gives $B\le4/3$. Put $r_i=\|u_i-c\|^2$, $A=\sum_i t_i r_i$, $H=\sum_i t_i/(1-4t_i)$. Summing the pair inequalities against $t_j$ for $j\ne i$ gives

$$
(1-4t_i)r_i+A\ge B(1-t_i),
$$

since the full row sums to $r_i+A$ and the diagonal contributes $4t_i r_i$. Multiply by $t_i/(1-4t_i)$ and sum. Using $\sum_i t_i^2/(1-4t_i)=(H-1)/4$ gives

$$
(1+H)A\ge B(3H+1)/4,\qquad
\|c\|^2+\sum_i t_i(1-\|u_i\|^2)=1-A
\le\frac{21-H}{32(H+1)}.
$$

Jensen for $x/(1-4x)$, convex on $[0,1/4)$, gives $H\ge5$. Applying it just to the other four weights gives $H\ge(1-t_i)/t_i$. The right side decreases with $H$, so

$$
\|c\|^2\le1/12,\qquad
1-\|u_i\|^2\le(22-1/t_i)/32<9/16.
\tag{9}
$$

By §1 every vertex has five fractional entries of mass two or three. Mass three gives the desired six indices. Otherwise restrict to the seven positive indices of a mass-two vertex. If a vertex of this face has fractional mass three, retain its six positive indices. Suppose instead that every vertex on the face has two ones and five fractional entries, with no zero.

Record the pair of full labels at each such vertex. No label belongs to every pair. Indeed at a vertex we can decrease both full coordinates slightly, solving for compensating changes in the five interior coordinates by invertibility of their augmented matrix. This gives a point strictly inside the box and the face is the convex hull of its vertices.

For a recorded pair $i,j$ take the other five vectors with weights half their fractional coordinates. Their mean is $c=-(v_i+v_j)/2$. Adjoining any two of the five to $i,j$ gives the hypotheses of (1), so (9) yields $\|v_i+v_j\|\le1/\sqrt3$. Disjoint recorded pairs would then give a four-sum of squared norm at most $4/3<B$. The pairs intersect pairwise and have no common label, hence form a triangle. Indeed for two meeting pairs a pair missing their common label must join the two other labels, and no other pair meets all three. Denote the labels by $1,2,3$. Each is fractional at the vertex for the opposite pair, so by (9) all three have squared norm greater than $7/16$. But

$$
1\ge\sum_{1\le i<j\le3}\|v_i+v_j\|^2
=\sum_{i=1}^3\|v_i\|^2+\|v_1+v_2+v_3\|^2>21/16.
$$

This proves the reduction. On the six indices the vertex test now forces one full entry and five fractional entries of sum three at both endpoints. The same reasoning applies to any feasible support of size at most six, since no smaller support survives the vertex test.

### The six indices

At an endpoint $z$ put $y=\mathbf1-z$, $S=V\mathbf1=Vy$. Then $\sum y_i=2$. The complementary four-sums give $\|v_i+v_j-S\|^2\ge B$ for distinct indices. Apply (1) on the five positive $y_i$ with $t_i=y_i/2$ and $c=S/2$. For $w=\sum_{j\ne i}y_j v_j/(2-y_i)$,

$$
B\le1-\|w\|^2+(1-y_i)^2\|v_i-w\|^2\le\frac1{1-(1-y_i)^2}.
$$

Thus $y_i\le1-\sqrt{3/11}<1/2$ and $\|z\|^2=2+\|y\|^2<3$. Apply §3 with $U=112/39$ and either endpoint. We have $U\le u<3$ after the choice of law.

With $\beta=\eta=4\alpha/3$, the proposed omission weights are $p_{ij}=1-\beta\mathbb E s+(\beta-\alpha)\mathbb E(Z_i^2+Z_j^2)+\alpha\mathbb E[Z_iZ_j]$, where $s=Z_i+Z_j$. For $u=U$, (8) and $\sum Z_i=4$ give

$$
\frac{6p_{ij}}\alpha
=\mathbb E\left[\frac{13}4\left(s-\frac{20}{13}\right)^2
+\sum_{l\notin\{i,j\}}\left(Z_l-\frac{4-s}4\right)^2\right]\ge0.
\tag{10}
$$

Indeed expansion gives the same expression as in (8) with constant $48/13+u=8-u/2$. For $u>U$ we have a deterministic endpoint, so $x=Z_i,y=Z_j$ lie in $[0,1]$. In this case

$$
\begin{aligned}
3p_{ij}/\alpha&=(16-u)/4-[4(x+y)-x^2-y^2-3xy],\\
(16-u)p_{ij}&=3-u+4(x+y-3/2)^2+4(1-x)(1-y)\ge0.
\end{aligned}
$$

Thus $p_{ij}$ are valid pair weights. Since $16(4-U)/(16-U)=11/8$, (7) forces $u=U$ and all the equality conclusions of §3.

### Rigidity of the six vectors

Let $S=V\mathbf1$, $w_i=v_i-S/2$, $r_i=\|w_i\|^2$. At each of the six indices choose an endpoint $z$ where $y_i=1-z_i>0$. This is possible because the two endpoint labels differ. With the weighted mean $w$ of the other vectors as above,

$$
B\le 1-\|w\|^2+(1-y_i)^2\|v_i-w\|^2,\qquad
r_i=(1-y_i/2)^2\|v_i-w\|^2\ge B-1>B/4.
$$

If every pair had positive probability, all $\|w_i+w_j\|^2=B$ for $i\ne j$. Pick a nonzero affine dependence $\sum c_i=0$, $\sum c_i w_i=0$ among the six vectors. Substitution of $2\langle w_i,w_j\rangle=B-r_i-r_j$ gives

$$
0=2\Big\|\sum_i c_i w_i\Big\|^2=\sum_i (4r_i-B)c_i^2>0.
$$

Consequently some pair, say $1,2$, has zero probability. Equation (10) then gives

$$
Z_1+Z_2=20/13,\qquad Z_3=Z_4=Z_5=Z_6=8/13
$$

almost surely. The law cannot be deterministic since in that case the proof chooses an endpoint and its norm squared would be $1+(7/13)^2+4(8/13)^2=474/169<112/39$. Taking the difference of two distinct sampled points on the line $VZ=0$ now gives $v_1=v_2=:a$. Every other pair has positive probability since its complement contains at least one of these varying coordinates. Moreover $d_i=40/169$ for $3\le i\le6$, and $d_1+d_2=44/39-160/169=92/507>0$. Thus all six vectors have unit norm, since the first two are identical and at least one of $d_1,d_2$ is positive.

Relabel $v_3,\dots,v_6$ as $b_1,\dots,b_4$. The relation $VZ=0$ gives $\sum b_i=-5a/2$, so $S=-a/2$. The equalities $\|S-a-b_i\|^2=B$ and $\|S-b_i-b_j\|^2=B$ give

$$
\langle a,b_i\rangle=-5/8,\qquad
\langle b_i,b_j\rangle=3/16\quad(i\ne j).
$$

Subtracting the axial components and dividing the residual vectors by $t$ gives Gram matrix $(4\,\mathrm{Id}-\mathbf1\mathbf1^{\mathsf T})/3$. Hence the six vectors have the stated form.

### Additional members

Write an additional member as $x=sa+z$, with $z\perp a$, and put $r=\|z\|$, $R=\sqrt{1-s^2}$ and $d=2t/3=\sqrt{39}/12$. Thus $0\le r\le R$. Two support estimates for the tetrahedron are

$$
\min_i\langle z,u_i\rangle\le-r/3,\qquad
\min_{i<j}\langle z,u_i+u_j\rangle\le-2r/3.
$$

For the first, $\langle z,u_i\rangle$ sum to zero and their squares sum to $4r^2/3$. If all are at least $-r/3$, then the four nonnegative quantities $\langle z,u_i\rangle+r/3$ have sum $4r/3$ and sum of squares $(4r/3)^2$, so at most one is positive. For $r>0$ this forces $z=r u_i$ for some $i$ and gives equality. For the second estimate, the six pair sums are the two signs of three orthogonal vectors of length $2/\sqrt3$.

Test $x$ against the triples $2a+b_i$ and $a+b_i+b_j$ respectively. These use distinct indices from the six, even when $x$ repeats a vector. Expanding and using the estimates to bound the respective minima from above gives

$$
(s+1/2)(s+9/4)+r^2-dr\ge0,\tag{A}
$$

$$
(s+1/2)(s-1)+r^2-2dr\ge0.\tag{B}
$$

At $r=R$ the left side of (B) is $(1-s)/2-2d\sqrt{1-s^2}$, negative for $-5/8<s<1$, and zero for $s=-5/8$ or $s=1$. By convexity in $r$, (B) on $-1/2\le s\le1$ allows only $r=0$ and $s=-1/2$ or $s=1$.

Suppose $s<-1/2$. Then (A) forces $r>d$. Its left side is increasing for $r\ge d$, so

$$
0\le 17/8+11s/4-d\sqrt{1-s^2}.
$$

In particular $s\ge-17/22$. On $[-17/22,-1/2]$ the right side is strictly increasing, since its derivative is at least $11/4-17/(12\sqrt5)>0$. Its unique zero there is $s=-5/8$, so $s\ge-5/8$. But on $[-5/8,-1/2)$ the left side of (B) at $r=d$ is at most $13/64-d^2<0$, and at $r=R$ is nonpositive. Convexity now forces $s=-5/8$, $r=R=t$. Equality holds in (A), hence also in the first support estimate, giving $x=b_i$.

Therefore every additional member is among $a,b_1,\dots,b_4,-a/2$. Two copies of $-a/2$ together with two copies of $a$ would sum to $a$, so at most one is present. The zero-sum condition on $a^\perp$ makes the four multiplicities of the $b_i$ equal, and its component along $a$ gives the asserted count of $a$. Thus $m=(13h+3\epsilon)/2$, yielding $13l$ for $h=2l$ and $13l-5$ for $h=2l-1$.

### Sufficiency

The count conditions give zero sum. For a selection of four with $j$ copies of $a$, $e\in\{0,1\}$ copies of $-a/2$, and $l=4-j-e$ tetrahedral members, its squared norm is at least

$$
(j-e/2-5l/8)^2+\frac{39}{64}\frac{l(4-l)}3.
$$

Indeed the squared norm of a tetrahedral sum with nonnegative integer counts $m_i$ is $(4\sum m_i^2-l^2)/3\ge l(4-l)/3$. As $j$ runs from zero to $4-e$, the displayed lower bounds for $e=0$ are $25/4,11/8,11/8,25/4,16$. For $e=1$ they are $25/4,11/8,11/8,25/4$. A selection of one $a$ and three distinct $b_i$ attains $11/8$.

For $h=\epsilon=1$ this is [Pinasco's example in §7](https://arxiv.org/pdf/2611.39059v1#page=11). In its coordinates $a=-\mathbf1/2$ and

$$
b_i=\frac5{16}\mathbf1+\frac{\sqrt{13}}4(e_i-\mathbf1/4).
$$

The transverse Gram matrix is $(13/16)(\mathrm{Id}-\mathbf1\mathbf1^{\mathsf T}/4)$, giving exactly the products above. The four $b_i$ sum to $-5a/2$, balanced by three copies of $a$ and one $-a/2$. This is also the example in [§4 of the general proof](PROOF.md).

## 5. Dimension five

Here $B=8/5$. There are two forms of maximizing family. In both cases $h$ is a positive integer.

**Regular simplex.** Take $h$ copies of each vertex $a_1,\ldots,a_6$ of a centered regular unit simplex in $\mathbb R^5$. Optionally adjoin either a single zero or a pair $x,-x$. The pair may be $a_i,-a_i$ for any $i$. Alternatively $\|x\|\le1/5$ and

$$
2|\langle x,a_i+a_j+a_l\rangle|\le 1/5+\|x\|^2
\quad\text{for all distinct }i,j,l.\tag{11}
$$

The choice $x=0$ allows two zeros.

**Five vertices at one latitude.** Take $3h$ copies of a unit vector $a$ and $h$ copies of each of

$$
b_i=-\tfrac35 a+\tfrac45u_i,\qquad 1\le i\le5,
$$

where the $u_i$ form a centered regular unit simplex in $a^\perp$.

We first treat necessity in the absence of a centered regular unit simplex on six vertices. The reduction in §1 requires six fractional entries. If their mass is two or four, the rounding bound is $8/5$, so equality forces the excluded simplex. Thus every vertex has fractional mass three. Retain its seven positive indices, one full and six fractional. Both endpoints of the segment in §3 have this pattern.

### A constraint on triple rounding

Let $v_1,\dots,v_6$ be vectors of norm at most one, $0<x_i<1$, $\sum x_i=3$, and $T=\sum x_i v_i$. Suppose

$$
\|v_i+v_j+v_l-T\|^2\ge B
$$

for every triple of distinct indices. We claim

$$
1/4\le x_i\le3/4\quad\text{for every }i.\tag{12}
$$

First, $x_i+x_j\le2-\sqrt{3/8}$ for every pair. Indeed if $L=x_i+x_j>1$, put $u=v_i+v_j-T$ and $b=(1-x_i)v_i+(1-x_j)v_j$. The weighted mean of the other four vectors with weights $x_l/(3-L)$ is $(b-u)/(3-L)$. Averaging the triple inequalities with these weights gives

$$
(3-L)(B-1)\le(1-L)\|u\|^2+2\langle u,b\rangle
\le \frac{(2-L)^2}{L-1}.
$$

The last step completes the square in $u$ and uses $\|b\|\le2-L$. Since $(3-L)(L-1)=1-(2-L)^2$, the bound follows, and it is automatic for $L\le1$.

The same argument applied to complementary triples and coefficients also gives $x_i+x_j\ge\sqrt{3/8}$. Thus for $\delta_i=x_i-1/2$,

$$
|\delta_i+\delta_j|\le1-\sqrt{3/8}<39/100.\tag{13}
$$

Suppose $x_i=1-f\ge3/4$. Write $v=v_i$, and use indices $j,l$ for the remaining five. The positive weights $t_j=x_j/(2+f)$ sum to one. By (13) and monotonicity in $f$,

$$
t_j<\frac{39/100+f}{2+f}\le\frac{39/100+1/4}{2+1/4}=64/225<2/7.
$$

Set

$$
w=\sum t_jv_j,\qquad y_j=v_j-w,\qquad
A=\sum t_j\|y_j\|^2,\qquad D=1-\|w\|^2,\qquad e=f(v-w).
$$

Thus $A\le D$ and $\sum t_j y_j=0$. Our hypothesis gives $\|y_j+y_l+e\|^2\ge B$ for every distinct $j,l$. Fix $j$, multiply by $t_l$, and sum over $l\ne j$. The unrestricted average is $A+\|y_j+e\|^2$, from which we subtract $t_j\|2y_j+e\|^2$. Thus

$$
(1-t_j)(B-\|e\|^2)\le A+(1-4t_j)\|y_j\|^2+2(1-2t_j)\langle y_j,e\rangle.
$$

Multiply by $t_jh_j$ where $h_j=1/(1-2t_j)$, and sum over $j$. Writing $H=\sum t_jh_j$ and $U=\sum t_jh_j y_j$ gives

$$
\frac{H+1}2(B-\|e\|^2)\le(H+2)A-\sum t_jh_j\|y_j\|^2
\le2D+2\langle U,w\rangle.\tag{14}
$$

The mixed term cancels by centering. The first step uses $h_j(1-t_j)=(h_j+1)/2$ and $h_j(1-4t_j)=2-h_j$. For the second, substitute $\|y_j\|^2=D-2\langle w,y_j\rangle-s_j$ and $A=D-\sum t_js_j$, where $s_j=1-\|v_j\|^2\ge0$. The discarded terms are $-\sum t_js_j(H+2-h_j)\le0$ since $H\ge1$ and $h_j<7/3$.

Let $g=H-5/3$. The identities $h_j-5/3=(10/3)(t_j-1/5)h_j$ and $t_jh_j-1/3=(5/3)(t_j-1/5)h_j$ yield

$$
g=\frac{50}9\sum_j(t_j-1/5)^2 h_j\ge0,\qquad
\sum_j t_j(h_j-5/3)^2\le\frac43g,
$$

using $\sum(t_j-1/5)=0$ and $t_jh_j<2/3$. Cauchy gives $\|U\|=\|\sum t_j(h_j-5/3)y_j\|\le\sqrt{4Dg/3}$. Consequently (14) implies

$$
\frac{H+1}2(B-\|e\|^2-3D/2)
\le-\frac34Dg+2\|w\|\sqrt{4Dg/3}\le\frac{16}9\|w\|^2.
$$

The last step maximizes the quadratic in $\sqrt{Dg}$, with no division by $D$ or $g$. Dividing the nonnegative upper bound by $(H+1)/2\ge4/3$ gives at most $4\|w\|^2/3$. As $f\le1/4$,

$$
B\le\frac32-\frac16\|w\|^2+f^2\|v-w\|^2
\le\frac32-\frac16\|w\|^2+\frac1{16}\|v-w\|^2
=\frac32+\frac1{10}\|v\|^2-\frac5{48}\|w+3v/5\|^2\le\frac85.
$$

If $f<1/4$ the second inequality is strict unless $v=w$, when the first right side is at most $3/2$. This proves the upper bound in (12). Complementing all six coefficients and all triples reverses the signs of the errors, so it proves the lower bound as well.

### Omitting triples

Apply §3 with $N=7$ and $U=8/3$ to either endpoint. For an omitted triple $D$ write

$$
s_D=\sum_{l\notin D}(Z_l-1/2),\qquad c=3u/2-4\ge0.
$$

We claim that for every pair

$$
\sum_{D\supset\{i,j\}}\mathbb E s_D^2=6p_{ij}/\alpha+c.
\tag{15}
$$

Indeed set $x=Z_i+Z_j$ and let $R$ be the remaining five labels. Their centered entries sum to $S=3/2-x$. The left side sums the expected squares of $S-(Z_l-1/2)$ for $l\in R$, giving

$$
\mathbb E\left[3(3/2-x)^2+\sum_{l\in R}(Z_l-1/2)^2\right]
=u+4-8\mathbb E x+3\mathbb E x^2-\mathbb E(Z_i^2+Z_j^2).
$$

By (8) the only change in $6p_{ij}/\alpha$ is that $u+4$ becomes $8-u/2$.

For $c=0$, take $P_D=(\alpha/6)\mathbb E s_D^2$. For $c>0$, $Z$ is the deterministic endpoint. Label its full coordinate $0$ and write $Z_i=1/2+\delta_i$ for $1\le i\le6$. Estimates (12) and (13) apply since any three of these six together with $v_0$ form a four-sum, and $T=-v_0$. Thus $|\delta_i|\le1/4$, $|\delta_i+\delta_j|<39/100$ for distinct indices, $\sum\delta_i=0$, and

$$
\sigma=\sum\delta_i^2=u-5/2>1/6,\qquad c=3(\sigma-1/6)/2.
$$

On either sign, the largest magnitude is at most $1/4$ and the largest two sum to at most $39/100$. Put

$$
K=(1/4)^2+(14/100)^2<1/12.
$$

If some sign occurred at most twice, the total magnitude on either sign would be at most $39/100$. On each side its sum of squares would then be at most $K$ by transferring mass from smaller to larger entries up to the cap $1/4$, leaving at most $14/100$ after filling the first entry. This contradicts $\sigma>1/6$. Thus there are exactly three of either sign.

Put $r=\min_i|\delta_i|$. On the side containing a member of magnitude $r$, the total magnitude is at most $39/100+r$. This also bounds the opposite side. On each side the three magnitudes have sum of squares at most $K+r^2$. Indeed their largest term is at most $1/4$, their largest two sum to at most $39/100$, and their total is at most $39/100+r$. All three partial sums are bounded by the corresponding partial sums of $(1/4,14/100,r)$ sorted in decreasing order. Sorting only increases the partial sums, including when $r>14/100$. Indeed, for decreasing nonnegative triples $a,b$ with these partial sum inequalities, summation by parts gives $\sum a_i^2\le\sum a_i b_i$, and Cauchy then gives $\sum a_i^2\le\sum b_i^2$. Consequently

$$
\sigma\le2K+2r^2,\qquad r^2>(\sigma-1/6)/2=c/3.
$$

For each triple $D$ define a correction $C_D$ by

$$
\begin{array}{c|c}
D&C_D\\ \hline
0,i,j\text{ with equal signs}&c/2\\
0,i,j\text{ with opposite signs}&0\\
i,j,l\text{ all of one sign}&-c/4\\
i,j,l\text{ of both signs}&c/4.
\end{array}
$$

Here $i,j,l$ are ordinary indices from $1$ through $6$. In all cases $\sum_{D\supset\{i,j\}}C_D=c$ for every pair, by counting third indices. The totals are $2(c/2)$ for a pair through $0$, $c/2-c/4+3c/4$ for equal ordinary signs and $4c/4$ for opposite ordinary signs. Furthermore $s_D^2\ge C_D$. For $0,i,j$ of equal signs one has $|s_D|=|\delta_i+\delta_j|\ge2r$. For an ordinary triple of both signs the complementary three ordinary indices have both signs too, so their positive mass is at least $r$ and negative magnitude at most $39/100$. Thus $s_D\ge1/2-39/100+r>r$. In particular the two positive corrections are covered since $4r^2>c/2$ and $r^2>c/3>c/4$. The two remaining cases have nonpositive corrections.

Thus $P_D=(\alpha/6)(s_D^2-C_D)$ works for $c>0$, and (15) proves the pair identities in both cases. Section 3 now gives normalization, the selection moments and (7). Since $16(4-U)/(16-U)=8/5$, a deterministic endpoint with squared norm above $8/3$ would give a strict contradiction. Thus both endpoints have squared norm at most $8/3$.

### Equality on the seven indices

Let $z_0$ be the midpoint of the segment. All its coordinates are strictly fractional and $u_0=\|z_0\|^2<8/3$ by strict convexity. Use the **two-point law (5) before any mixing**, with $u_+\ge11/4$. Give it weight

$$
\frac{8/3-u_0}{u_+-u_0}
$$

and give the midpoint the rest. Both weights are strictly positive, even if both endpoints have squared norm $8/3$. The resulting law has $u=8/3$, so (15) with $c=0$ and (7) apply again. The midpoint contributes strictly positively to every $d_i$ and (5) contributes nonnegatively. Thus all $d_i>0$ and the law has at least two distinct points of support. Equality in the averaging proof forces every vector to have unit norm and every four-set $A$ of positive probability to have squared sum $B$. Since $\alpha/6=3/20$, the probability of $A$ is

$$
\frac3{20}\mathbb E\left(\sum_{i\in A}(Z_i-1/2)\right)^2.
$$

A zero probability forces the affine function in parentheses to vanish on at least two distinct points, hence identically on the solution line.

Fix either endpoint and label its full coordinate $0$. The remaining six are $1/2+\delta_i$ with $\sum\delta_i=0$ and $\sum\delta_i^2\le1/6$. A zero-probability four-set containing $0$ must have three further labels forming a triple $T$ with $\sum_{i\in T}\delta_i=-1/2$. The complementary deviation sum is $1/2$. By Cauchy on the two triples the squared deviations sum to at least $2(1/2)^2/3=1/6$, with equality only when $\delta_i=-1/6$ on $T$ and $1/6$ outside. So at most one of the twenty four-sets containing $0$ has zero probability.

In fact the squared sums of all twenty are $B$. For the possible exceptional triple, match its three labels bijectively to the three other labels. Over the eight triples choosing one from each matched pair, the alternating sum of the squared norms after adjoining $v_0$ is zero. This holds because the squared norm is quadratic in three binary choices, and each monomial omits at least one choice. The seven known equalities force the eighth.

For this endpoint write $d=\sum_{i=1}^6\delta_i v_i$ and $r_T=\sum_{i\in T}v_i-\tfrac12\sum_{i=1}^6v_i$. The four-sums of the preceding paragraph are $r_T-d$. Since complementary triples have opposite $r_T$, equal squared norms force $\langle r_T,d\rangle=0$ for all $T$. Swapping one label gives all differences $v_i-v_j$ among the differences of the $r_T$. These span $\mathbb R^5$ by affine independence of the fractional columns. Hence $d=0$, and that independence with $\sum\delta_i=0$ gives $\delta_i=0$ for all six labels.

Both endpoints therefore have one entry equal to one and the others $1/2$. Subtracting the two relations $Vz=0$ shows that the two full labels give equal vectors $a$. Write the five other vectors as $b_i$. Then $\sum b_i=-3a$, and $\|2a+b_i+b_j\|^2=8/5$ for $i\ne j$. If $c_i=\langle a,b_i\rangle$, expansion gives

$$
\langle b_i,b_j\rangle=-11/5-2(c_i+c_j).
$$

Summing over $j\ne i$ and using $\sum c_i=-3$ gives $-3c_i-1=-14/5-6c_i$. Thus $c_i=-3/5$ and $\langle b_i,b_j\rangle=1/5$, so the vectors $(b_i+3a/5)/(4/5)$ have unit norm and mutual products $-1/4$, as required.

### Five vertices at one latitude

For an additional member $x=sa+z$, set $r=\|z\|$, $z\perp a$, $0\le r\le R=\sqrt{1-s^2}$. Test the four-sums obtained by adjoining $x$ to $2a+b_i$ and $a+b_i+b_j$ respectively. Estimate (3) for the five $u_i$ with subset sizes one and two gives

$$
s^2+14s/5+1+r^2-2r/5\ge0,\qquad
(s-1)(s+3/5)+r^2-4r/5\ge0.\tag{16}
$$

Both expressions in (16) are convex in $r$. For $-3/5<s<1$ the second is negative at both endpoints $0,R$, since at $R$ it is $2(1-s)/5-4R/5$ and $1-s<4(1+s)$. For $s<-3/5$ the first is negative at both endpoints. Indeed at $0$ it is increasing in $s$ and negative at $-3/5$. At $R$ it is $2+14s/5-2R/5$, clearly negative for $s<-5/7$ and increasing on $[-5/7,-3/5]$ up to zero, with derivative at least $14/5-1/\sqrt6>0$. At $s=-3/5$ the first inequality thus forces $r=R=4/5$, and its equality forces $z=r u_i$. The only other possibility is $s=1$. Thus additional members are all copies of $a$ or of the $b_i$. The simplex kernel described before (2) forces equal multiplicities $h$ of the $b_i$ by perpendicular balance. Axial balance then gives $3h$ copies of $a$, hence length $8h$.

Conversely, for a choice of $j$ copies of $a$ and $l=4-j$ of the $b_i$ the squared norm is at least

$$
(j-3l/5)^2+\frac{16}{25}\frac{l(5-l)}4,
$$

by the integer count identity for regular simplices. For $j=0,1,2,3,4$ this is $32/5,8/5,8/5,32/5,16$, respectively. Equality at $8/5$ is attained by taking distinct $b_i$ for $j=1$.

### Families containing the regular six-vertex simplex

Suppose the family contains $a_1,\dots,a_6$. By (2) and (3) with $b=6,s=3$, each distinct triple has squared norm $9/5$ and the least inner product with $x$ is at most $-3\|x\|/5$. For an additional member $x$ of norm $r$, testing $x$ with three distinct simplex vertices gives

$$
8/5\le9/5+r^2-6r/5.
$$

Thus $r\le1/5$, or $r=1$ and the support estimate forces $x=\pm a_i$. Call members of norm at most $1/5$ small. There can be at most two small members. Three would have sum $y$ with $\|y\|\le3/5$, and some simplex vertex has $\langle y,a_i\rangle\le0$, giving squared norm at most $1+9/25<8/5$.

If a negative vertex $-a_i$ occurs, there can be no small member, since a cancelling pair $a_i,-a_i$, another simplex vertex and a small member would give norm at most $6/5<\sqrt{8/5}$. Two different negative labels likewise give two cancelling pairs. All net multiplicities of the $a_i$ must be equal by zero sum. This common count is positive since the other five positive labels occur. Thus if there are two or more copies of $-a_i$ there are also two copies of $a_i$, again impossible. This leaves the stated opposite pair $a_i,-a_i$.

With no negative vertex, the small members have sum of norm at most $2/5$. If an integer combination of the regular vertices is a nonzero vector, it has norm at least one. In fact

$$
\left\|\sum n_i a_i\right\|^2=\frac15\sum_{i<j}(n_i-n_j)^2,
$$

and nonconstant integer counts have at least five unequal pairs, by separating the labels of minimum count from the rest. Thus all six simplex counts are equal and the small members sum to zero. The possibilities are none, one zero, or an opposite pair. For a small opposite pair, the triples of distinct simplex vertices give precisely the triple test (11) in the statement of this case.

For sufficiency, four positive simplex vertices counted with repetitions have squared sum at least $8/5$ by the same Gram calculation, with equality for four distinct labels. A cancelling pair leaves a positive pair of squared norm at least $8/5$. A negative vertex together with three positives either has a cancelling partner or has positive inner product with each of the three. Three positive vertices alone have squared norm at least $9/5$ and at least $21/5$ when a label repeats, by the regular simplex Gram matrix. Thus a single zero is allowed, and a small member with three positive vertices obeys the bound by the triple test for distinct labels and the triangle inequality for repeated labels, since $\sqrt{21/5}-1/5>\sqrt{8/5}$. When both small members are selected they cancel and leave a positive pair. The lengths are $6h,6h+1,6h+2$. This completes the classification.

## 6. Dimensions at least six

Put $p=n+1\ge7$. The rounding bound at cardinality four is $R(p,4)=4(p-4)/(p-1)$, attained by a centered regular unit simplex. For $q\ge2$ the bound increases strictly with the fractional size at fixed $q$, and $R(p,4)-R(p,3)=(p-7)/(p-1)$, while $R(p,3)>R(p,2)>1$. Among choices of fractional size $a\le p$ and mass $q\le4$, equality requires $(a,q)=(p,4)$ or $(7,3)$ with $p=7$. Thus every maximizer contains that simplex by the equality case of the rounding theorem.

Let $x$ be any extra member and $r=\|x\|$. Testing $x$ against all simplex triples and using the simplex support estimate (3) gives

$$
R(p,4)\le r^2+R(p,3)-6r/(p-1),\qquad
(1-r)(1+r-6/(p-1))\le0.
$$

Hence $r=1$ and equality in the support estimate forces a simplex vertex, except that $r=0$ is also possible for $p=7$. Two zeros together with a distinct simplex pair would give $R(7,2)=5/3<2$. Thus all simplex multiplicities agree by zero sum, with at most one optional zero when $p=7$.

The converse follows from $\|\sum t_i u_i\|^2=(p\sum t_i^2-(\sum t_i)^2)/(p-1)$ for the simplex columns $u_i$ and nonnegative integer counts $t_i$. With four members this gives at least $R(p,4)$, attained on distinct labels. For $p=7$ a selection using the zero has three simplex members, and $R(7,3)=R(7,4)$. This yields lengths $ph$ for positive integral $h$, with $7h+1$ also possible for $p=7$. $\square$
