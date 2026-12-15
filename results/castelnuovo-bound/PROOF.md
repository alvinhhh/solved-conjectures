# The boundary count of a lattice polytope of minimal volume

[Statement and checks](README.md) · [Hamano, Sainose and Hibi, Conjecture 4.3](https://ajc.maths.uq.edu.au/pdf/90/ajc_v90_p357.pdf#page=6)

Let $P$ be a full-dimensional lattice polytope of dimension $d\ge3$, with $b$ boundary and $c\ge2$ interior lattice points. Normalize volume in dimension $r$ as $r!$ times volume measured in fundamental lattice cells. Suppose

$$
V=\operatorname{Vol}(P)=dc+(d-1)b-d^2+2.
$$

We prove $b\le dc+2d+2$. The lower bound $b\ge d+1$ follows from the vertex count. The authors' Theorem 4.2 gives existence throughout this interval, completing the equivalence.

The proof first lifts the lattice points one dimension using quadrics. The lift forces a cover by parallel lines. The volume assumption then determines the relative positions of the lines well enough to count the boundary points.

## 1. A variety one dimension higher

Put $A=P\cap\mathbb Z^d$ and $a=b+c-d-1$. Then $a\ge c$, $V=1+(d-1)a+c$ and the desired bound is $a\le(d+1)(c+1)$. We may suppose $a>4$.

The Ehrhart numerator $h^*$ is defined by
$$
\sum_{k\ge0}\#(kP\cap\mathbb Z^d)t^k
=\frac{\sum_{j=0}^d h_j^* t^j}{(1-t)^{d+1}}.
$$
Its first two coefficients are $1,a$, its last is $c$ by reciprocity, and their sum is $V$. [Hibi's coefficient inequalities, as stated in Tsuchiya, Theorem 1.2](https://arxiv.org/pdf/2010.13617#page=2) give $h_j^*\ge a$ for $1\le j<d$. Our volume forces equality in every one of those inequalities. By [Tsuchiya, Lemma 3.6](https://arxiv.org/pdf/2010.13617#page=7), the lattice points affinely generate the full lattice and every lattice point of $2P$ is a sum of two in $A$.

Translate so $0\in A$. Work over $\mathbb C$. Let $X\subset\mathbb P^{d+a}$ be the closure of the monomial image $t\mapsto[t^v]_{v\in A}$ of the $d$-dimensional torus. It is irreducible and nondegenerate by independence of distinct characters. Its dimension is $d$ and its degree is $V$ by the [toric degree formula, Sturmfels, Theorem 1.4](https://arxiv.org/pdf/alg-geom/9610018#page=3), using the spanning property. Products of two coordinates restrict to characters indexed by $A+A$. Therefore the dimension of the vector space of homogeneous quadrics vanishing on $X$ is

$$
\begin{aligned}
\dim I(X)_2
 &=\binom{d+a+2}{2}-\#(2P\cap\mathbb Z^d)\\
 &=\binom{d+a+2}{2}-\binom{d+2}2-(d+1)a-a
 =\binom a2 .
\end{aligned}
$$

Apply [Park, Theorem 1.4](https://arxiv.org/pdf/1909.04859#page=3) with parameter $k=0$ and codimension $a$. The degree hypothesis holds even when $d=3$ and $c=2$, since
$$
V-2a-3=(d-3)a+c-2\ge0.
$$
We obtain an irreducible variety $Y$ of dimension $d+1$ containing $X$ with the same number of quadrics. Containment therefore gives $I(Y)_2=I(X)_2$. As $Y$ has codimension $a-1$, [Park, Theorem 1.1(1)](https://arxiv.org/pdf/1909.04859#page=1) gives $\deg Y=a$.

## 2. Why the lift is toric in these coordinates

Let $U$ be the projective coordinate torus where all coordinates are nonzero. Grouping quadratic monomials by their exponent sums shows that $I(X)_2$ is spanned by binomials
$$
x_i x_j-x_k x_l,\qquad i+j=k+l,\quad i,j,k,l\in A.
$$
On $U$ each such equation sets a character equal to one. Their common zero set in $U$ is an algebraic subgroup, possibly disconnected. Its identity component $H$ is a subtorus, as one also sees by putting the integer character equations in Smith normal form.

The irreducible open set $Y\cap U$ contains the identity since $X$ does. It therefore lies in $H$. The closure $Z$ of $H$ contains $Y$ and satisfies all the same quadrics, so $I(Z)_2=I(Y)_2$. It is nondegenerate because it contains $X$. For codimension $e$ its number of quadrics is at most $\binom{e+1}2$ by Park's Theorem 1.1(1). This requires $e\ge a-1$, whereas $Y\subseteq Z$ implies $e\le a-1$. Both varieties are irreducible, so $Z=Y$.

Restrict all coordinate ratios $x_v/x_0$ to $H$. Their characters form a set $B$ in the character lattice of $H$, of rank $d+1$. They generate this lattice, since $H$ is a closed subtorus of $U$. In detail, the character equations of the identity component correspond to a saturated sublattice, and the ambient characters map onto its quotient. Further restriction to the original torus sends these characters to $v\in A$. They are thus distinct and map bijectively to $A$. In particular the resulting lattice homomorphism is surjective.

Let $R=\operatorname{conv}(B)$. The same toric degree formula gives $\operatorname{Vol}(R)=a$. It contains at least $d+a+1$ lattice points, so $h_1^*(R)\ge a-1$. Nonnegativity of the Ehrhart numerator, together with $h_0^*(R)=1$ and total $a$, forces equality and makes all later coefficients zero. Thus $R$ has degree one and $B$ is its entire lattice-point set.

## 3. The interior points lie on one line

By [Batyrev and Nill, Definition 2.1 and Theorem 2.5](https://arxiv.org/pdf/math/0602336#page=5), $R$ is a Lawrence prism or an exceptional simplex. The latter has normalized volume four, excluded above. The lattice points of a Lawrence prism of dimension $d+1$ form $d+1$ parallel strings over the vertices of a unimodular $d$-simplex. Lengths can be zero. At least one string has positive length, so the common step has nonzero image under restriction, by injectivity on $B$.

Take the primitive lattice vector $u$ along the image direction and project onto the quotient lattice $\mathbb Z^d/\mathbb Zu$. Using the primitive vector keeps the quotient torsion free. Write $Q$ for the image of $P$. The projected set $A$ has at most $d+1$ members. It contains every vertex of the $(d-1)$-dimensional $Q$ and also an interior point, since projection takes interior to interior. There are therefore exactly $d$ vertices $q_1,\ldots,q_d$ forming a simplex, and one other point $q_0$ in its interior. All $c$ interior lattice points of $P$ lie on the line above $q_0$.

## 4. The central projection is the barycenter

Write $S_F$ for the normalized $(d-1)$-volume of each facet $F$ in its own affine lattice. The second coefficient of the Ehrhart polynomial gives
$$
\sum_F S_F=\sum_{j=0}^d(d+1-2j)h_j^*.
$$
Indeed, by reciprocity twice the coefficient of $k^{d-1}$ is the leading coefficient of the boundary count, namely $\sum_F S_F/(d-1)!$. Expand $\sum_j h_j^*\binom{k+d-j}d$ to get the formula. Pairing the equal middle coefficients gives
$$
V-\sum_F S_F=d(c-1).
$$

Along the central line the interior lattice points are consecutive. Denote their extremes by $p,p'=p+(c-1)u$. Write the facet inequalities as $n_F\cdot x\le\beta_F$ with primitive outward normals. The lattice heights $H_F(x)=\beta_F-n_F\cdot x$ at $p,p'$ are positive integers. Hence
$$
H_F(p)-1\ge(c-1)\max(n_F\cdot u,0).
$$
Decomposing $P$ into pyramids from $p$ now gives
$$
d(c-1)=\sum_F S_F(H_F(p)-1)
\ge(c-1)\sum_F S_F\max(n_F\cdot u,0)
=(c-1)\operatorname{Vol}(Q).
$$
For the last equality the facets facing along $u$ project onto $Q$ once except on lower-dimensional boundaries. The determinant of projection on a facet lattice is $|n_F\cdot u|$. Indeed append $u$ to a basis of the lattice in the direction of $F$ and compute the absolute determinant in the ambient lattice. Since $u$ is primitive this is also the determinant in the quotient of the projected basis.

Since $c\ge2$, the projected volume is at most $d$. Subdivide $Q$ from $q_0$ into $d$ lattice simplices. Their normalized volumes $w_i$ are positive integers summing to at most $d$, so all are one. Barycentric coordinates are proportional to these volumes. Thus $q_0$ is the average of the outer vertices.

## 5. Count the boundary points

Choose a linear height coordinate increasing by one along $u$ and integral on the lattice. Over the $q_i$ take the **full** intervals of $P$, writing $[L_i,U_i]$ for the outer intervals and $[L,U]$ for the central one. Each outer interval is a face and has integral endpoints, possibly coincident. The open central interval is interior to $P$, since it contains an interior point and every other open point is between that point and an endpoint. Its endpoints are on the boundary. Its open part therefore contains precisely $c$ lattice points, giving $U-L\le c+1$.

By convexity the average of the lower endpoints and the average of the upper endpoints both lie in the central interval. Hence
$$
\sum_{i=1}^d(U_i-L_i)\le d(U-L).
$$
At most two boundary points lie above $q_0$. Every other lattice point lies above one of the $d$ outer vertices. Consequently
$$
b\le2+\sum_{i=1}^d(U_i-L_i+1)\le2+d+d(c+1)=dc+2d+2,
$$
as required.
