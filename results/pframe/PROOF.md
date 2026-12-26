# Equality for the projective 600-cell

[Bilyk, Glazyrin, Matzke, Park and Vlasiuk, §9, p. 33](https://arxiv.org/pdf/1908.00885v3#page=33) ask whether the 600-cell is the unique projective minimizer in the open interval below. Their [Theorem 4.2](https://arxiv.org/pdf/1908.00885v3#page=24) proves optimality. Here is an affirmative answer, together with the analogous result for a family of rational kernels.

For $8<p<10$, the minimizers of the $p$-frame energy over Borel probability measures on $\mathbb{RP}^3$ are exactly the orthogonal images of the uniform measure $\lambda$ on the 60 lines of the regular 600-cell. On $S^3$ each line's mass may be split arbitrarily between its two representatives.

The first proof needs only the nonnegative coefficients stated in [Bilyk, Glazyrin, Matzke, Park and Vlasiuk, §4, Lemma 4.1 and (4.1)](https://arxiv.org/pdf/1908.00885v3#page=23) and the classical design classification. Two optional arguments below remove those dependencies separately. The last section gives the minimum degree of a polynomial certificate of this form.

## A short consequence of the published interpolation bound

Put $q=p/2$, $z=4|\langle x,y\rangle|^2$ for unit representatives, $f(z)=z^q$, and $E_g(\mu)=\iint g(z)\,d\mu(x)d\mu(y)$. Rescaling the energy by $4^q$ leaves minimizers unchanged. Write
$$
 a=(3-\sqrt5)/2,\quad b=(3+\sqrt5)/2,\quad A=\{0,a,1,b,4\}.
$$
For a fixed line of $\lambda$, the counts in this order are $15,12,20,12,1$. They follow by taking a coordinate axis in the usual vertex list consisting of the signed axes, the sign choices of $(1,1,1,1)/2$, and the even permutations of $(0,\pm1,\pm\varphi,\pm\varphi^{-1})/2$, with $\varphi=(1+\sqrt5)/2$, then pairing antipodes and using vertex transitivity.

Let $W_k(z)=U_{2k}(\sqrt z/2)$, with $U_j$ the second-kind Chebyshev polynomial. Then $W_0=1,\ W_1=z-1,\ W_{k+1}=(z-2)W_k-W_{k-1}$ for $k\ge1$. These are $2k+1$ times the normalized projective Jacobi polynomials with parameters $(1/2,-1/2)$ at $\tau=z/2-1$. Indeed $\tau=2t^2-1$ sends the weight $\sqrt{1-t^2}\,dt$ to a constant multiple of $(1-\tau)^{1/2}(1+\tau)^{-1/2}\,d\tau$, and $W_k(4)=2k+1$. Equivalently the [spherical addition formula](https://arxiv.org/pdf/1908.00885v3#page=8) gives
$$
 W_k(z)=\frac1{2k+1}\sum_j Y_{2k,j}(x)Y_{2k,j}(y),
$$
for real harmonics orthonormal with respect to normalized area on $S^3$. Thus $E_{W_k}\ge0$, and vanishing means every degree-$2k$ harmonic has zero mean, hence also $\int W_k(z)\,d\mu(y)=0$ for every fixed $x$. Substituting the five counts into the recurrence gives $E_{W_k}(\lambda)=0$ for $1\le k\le9$ except $k=6$, where it equals 1.

**Normalization in the source.** The sentence immediately before [(4.1)](https://arxiv.org/pdf/1908.00885v3#page=23) lists the Jacobi parameters in the reverse order. We use the order $(1/2,-1/2)$ determined by the weight above, as in [equations (2.2)–(2.3)](https://arxiv.org/pdf/1908.00885v3#page=8) and the accompanying notebook. If $h_0$ denotes the interpolant in the paper's coordinate, put $h(z)=4^q h_0(z/2-1)$. The coefficient of $W_k$ is $4^q/(2k+1)$ times the coefficient of the Jacobi polynomial normalized to value one at $1$. The interior derivative data transform to $qz^{q-1}$ by the chain rule.

**Contact.** In these variables [Lemma 4.1](https://arxiv.org/pdf/1908.00885v3#page=23) gives a polynomial $h$ of degree at most eight with nonnegative $W$-coefficients, sixth coefficient zero, matching $f$ on $A$ and matching its derivative at the three interior nodes. For
$$
 Q(z)=z(z-4)(z-1)^2(z^2-3z+1)^2
$$
and any $z\in[0,4]\setminus A$, apply Rolle's theorem eight times to $f-h-cQ$, with $c=(f(z)-h(z))/Q(z)$. There are nine zeros counting multiplicities, and the endpoints are simple interpolation nodes, so all derivative evaluations occur in $(0,4)$. Thus
$$
 c=(f^{(8)}(\xi)-h^{(8)}(\xi))/8!<0.
$$
Indeed $q\in(4,5)$ gives three negative factors in $f^{(8)}$, and $W_8$ is monic. Since $Q(z)<0$, the gap is strictly positive off $A$. It follows that
$$
 E_f(\mu)\ge E_h(\mu)\ge [W_0]h=E_h(\lambda)=E_f(\lambda).
$$
For any minimizer every support pair has $z\in A$, by continuity and positivity of the product measure on products of support neighborhoods. Distinct support lines are uniformly separated, hence the support is finite.

**A second interpolation only on the contact set.** Let $T$ interpolate $f$ in degree at most four at $0,a,1,b,4$. The Newton coefficients of orders 1 through 4 for $T$ are strictly positive by the divided-difference mean value theorem, since $f^{(j)}>0$ on $(0,4)$ for these $j$. Its first three nonconstant Newton products are $z,\ z(z-a),\ z(z-a)(z-1)$. Each has nonnegative $W$-coefficients because $z=1+W_1,\ z-a=1-a+W_1,\ z-1=W_1$, and $W_1W_k=W_{k+1}+W_k+W_{k-1}$ for $k\ge1$. The last product is
$$
 B(z)=z(z-1)(z^2-3z+1)=W_0+3W_1+4W_2+3W_3+W_4.
$$
Consequently $[W_k]T>0$ for $1\le k\le4$. No global bound on $T$ is needed. On the two supports we have
$$
 E_T(\mu)=E_f(\mu)=E_f(\lambda)=E_T(\lambda)=[W_0]T,
$$
forcing $E_{W_k}(\mu)=0$ for $1\le k\le4$.

**Weights and rigidity.** With $x$ any support line, integrate $B$ in $y$. Its expansion gives 1 and its values on $A$ give $60\mu(\{x\})$. Hence there are 60 equally weighted lines. Also
$$
 (z-4)B(z)=W_5+W_4-W_3-2W_2-W_1
$$
vanishes on every support pair. Integration yields $E_{W_5}(\mu)=0$. Here is the classification step for any 60-line set $D$ satisfying the first five unweighted zonal equations. For each $1\le k\le5$, sum the zero row sums over the first argument in $D$. The addition formula gives
$$
0=(2k+1)\sum_{x,y\in D}W_k(z(x,y))
=\sum_j\left(\sum_{x\in D}Y_{2k,j}(x)\right)^2.
$$
Even harmonics are independent of the choice of representatives. Each sum inside a square vanishes. Lifting each line to both unit representatives doubles those zero sums and cancels every odd harmonic through degree 11. Thus the 120 points form a spherical 11-design. This argument needs only the five equations, so it also applies to the reference lines. [Boyvalenkov and Danev, Arch. Math. 77 (2001), 360–368](https://doi.org/10.1007/PL00000504) identify this design on $S^3$ up to isometry. A sphere isometry preserves inner products and extends orthogonally by its action on an orthonormal basis. The spherical assertion follows since the energy depends only on the projection to lines. $\square$

## Optional geometric proof of rigidity without design classification

After the first four moments vanish, each support line has exactly the reference distribution on $A$. Indeed the degree-four Lagrange polynomial for each node integrates in the second variable to the same constant for $\mu$ and $\lambda$. The diagonal gives equal masses as before. In the antipodal lift $X$, every point $x$ therefore has exactly 12 neighbors $y$ with $x\cdot y=r=\varphi/2$. This is the largest inner product of distinct points.

Write $y=rx+\sqrt{1-r^2}\,u_y$ for those neighbors. For distinct neighbors $y,y'$ the possible inner products are $2r^2-1=1/(2\varphi),\,1/2,\,r$, since the first is the geometric lower bound and all values come from $A$. Hence $u_y\cdot u_{y'}$ is $-1,-1/\sqrt5$ or $1/\sqrt5$. The 12 tangent vectors lie on at most six lines in $x^\perp\cong\mathbb R^3$. Indeed, choosing one unit vector $u$ per line, the matrices $uu^\top$ have Gram matrix $(4I+J)/5$, with $J$ all ones, so they are independent in the six-dimensional space of symmetric matrices. Thus there are six antipodal pairs.

This tangent configuration is unique up to isometry. Fix one vector and choose the positive-dot representative from each other pair. After orthogonal projection perpendicular to the fixed vector and normalization, the five resulting directions on a circle have pairwise dot products $(\pm\sqrt5-1)/4$. Relative to any one of them the other four must occupy the four distinct nontrivial fifth roots of unity. This determines the configuration and shows that adjacent $x,y$ have five common neighbors.

Align one point and its neighbors with the reference 600-cell. Across an edge $xy$, the five common neighbors are already determined from the neighbors of $x$ by testing their dot product with $y$. At $y$ the tangent vectors to these five all have positive dot product with the tangent vector to $x$. Thus these five and $x$ represent all six tangent lines. Their partners are forced by $v\mapsto2ry-v$, determining all neighbors of $y$. This propagates along the connected edge graph of the reference polytope. Indeed a nearest pair $x,y$ is exposed by $x+y$, since $2r<1+r$, and regularity makes all polytope edges nearest pairs. The two sets of 120 points therefore coincide.

## Optional analytic certificate without the published computer bound

Fix $w>0$, put $D=Q(-w)>0$, and $F_w(z)=z^5/(z+w)$. Define
$$
 H_w(z)=\frac{z^5D+w^5Q(z)}{D(z+w)}
       +\frac{w^5(7w+4z-20)Q(z)}{28D}.
$$
The first quotient is polynomial by evaluation at $-w$. The gap is
$$
 28D(F_w-H_w)=-w^5Q(z)\left(\frac{28}{z+w}+4(z+w)+3w-20\right).
$$
The parenthesis is positive since $8\sqrt7>20$. Contacts are precisely $A$.

Write $DH_w=\sum_{j=1}^7 w^j R_j$. Division by $z+w$ gives
$$
\begin{aligned}
 R_1&=4z^4,\\
 R_2&=29z^4+4z^3(z-1),\\
 R_3&=71z^4+33z^3(z-1)+4z^2,\\
 R_4&=56z^4+104z^3(z-1)+29z^2+4z(z-1),\\
 7R_5&=7z^5(z^2-12z+56)+(z-5)Q,\\
 4R_6&=4z^5(12-z)+Q,\\
 R_7&=z^5.
\end{aligned}
$$
The first four and the last have nonnegative coefficients by the $W_1$ product rule. For the other two, the recurrence gives the following vectors in increasing $W_k$ order starting at $k=0$.
$$
 \begin{aligned}
 7R_5&\longleftrightarrow(8386,17353,13319,5250,905,3,0,3,0,1),\\
 4R_6&\longleftrightarrow(1484,3123,2491,1058,214,6,0,3,1).
 \end{aligned}
$$
Thus $H_w$ has nonnegative coefficients, sixth coefficient zero and positive coefficients 1 through 5, the latter already supplied by $R_7$. The same energy inequalities force contact and the required five harmonic moments for each $F_w$. The weights and rigidity argument proves uniqueness for each such kernel.

Finally
$$
 z^q=\frac{\int_0^\infty w^{q-5} F_w(z)\,dw}
 {\int_0^\infty u^{q-5}/(1+u)\,du}
$$
by scaling for $z>0$, and directly for $z=0$. Both integrals are finite for $4<q<5$. Tonelli's theorem and strict inequality for every $w>0$ outside the minimizing orbit give the power result. This argument can be combined with the geometric proof above to avoid both the computer bound and the classification.

## Why degree nine is needed for some rational kernels

For clarity, restrict to polynomials $G$ in $z$ such that $G\le F_w$ on $[0,4]$, $[W_k]G\ge0$ for $k\ge1$, and $[W_0]G=E_{F_w}(\lambda)$. In this class the minimum degree is **9 for $0<w<1$, 7 for $w=1$, and 8 for $w>1$**.

Indeed, equality for $\lambda$ requires contact at every node, matching derivatives at the three interior nodes, and $[W_6]G=0$ because $E_{W_6}(\lambda)=1$. Any two polynomials of degree at most eight satisfying the interpolation conditions differ by a multiple of $Q$. Since $[W_6]Q=4$, there is at most one candidate of degree at most eight. It is
$$
 G_w=H_w-\frac{w^5}{28D}(4z-13)Q.
$$
The recurrence gives the $W$-coefficients of $(4z-13)Q$ as
$$
 (0,-7,-15,-14,-6,-2,0,5,7,4).
$$
Thus $G_w$ has degree at most eight, its coefficients through 5 are positive, the sixth vanishes, and
$$
 [W_7]G_w=\frac{w^5(1+3w)}{4D},\qquad
 [W_8]G_w=\frac{w^5(w-1)}{4D}.
$$
Also
$$
 4D(F_w-G_w)=-w^5Q(z)\left(\frac4{z+w}+w-1\right)\ge0
$$
because the bracket is at least $w(w+3)/(w+4)$. This proves the trichotomy, using $H_w$ when $w<1$. It is a statement about this polynomial bound alone.

For $z^q$ the analogous minimum is **eight** for every $4<q<5$. To see this without using the published bound, integrate $G_w$ against the same normalized weight $w^{q-5}\,dw$ as above. Each coefficient of $G_w$ is bounded near zero and $O(w^{-1})$ at infinity by the formulas for $R_j$ and $D$. The integral preserves contact, minorization and all required coefficient signs through degree seven. For degree eight, split at 1 and invert the variable of integration on the lower interval. The coefficient has the sign of
$$
 \int_0^\infty \frac{w^q(w-1)}{Q(-w)}\,dw
 =\int_1^\infty
 \frac{w-1}{(w+1)^2(w^2+3w+1)^2}
 \left(\frac{w^{q-1}}{w+4}-\frac{w^{5-q}}{1+4w}\right)\,dw>0,
$$
where the part below 1 was inverted. Both $q-1>5-q$ and $w+4<1+4w$ hold on the stated ranges. Thus the unique polynomial of degree at most eight meeting the contact and sixth-coefficient conditions has strictly positive leading coefficient.


## Context and checks

The [source archive](https://arxiv.org/src/1908.00885v3) includes a notebook that already considers strict signs for the low-degree coefficients. The second interpolation above only needs the published nonnegativity result. The degree-nine argument verifies the required signs by direct polynomial identities. Related rigidity arguments include [Cohn and Kumar, §7.3](https://arxiv.org/pdf/math/0607446#page=31) for spherical codes and [Zhang](https://doi.org/10.5281/zenodo.24827691) for a cutoff potential. The condition here allows arbitrary Borel probability measures and uses the stated power or rational kernels.

Run `python3 -IB verify.py` and `python3 -IBO verify.py` with Python 3.9 or newer. The [exact checker](verify.py) verifies the polynomial identities by evaluation at 11 integer values of $z$ and nine of $w$, enough for the cleared bidegree $(10,8)$. It also enumerates the doubled 600-cell coordinates in $\mathbb Z[\varphi]$, checks each distance profile and all ten required moments, and checks the degree, links, tangent antipodes and connectivity of the reference graph.
