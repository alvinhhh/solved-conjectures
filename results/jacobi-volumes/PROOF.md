# The signed-coordinate region

[Statement and sources](README.md) · [Other representations](COMPANIONS.md)

Fix $a,b>-1$, $t\ge1$, $u=(t+1)/2$ and $v=(t-1)/2$. Write $x^+_i=\max(x_i,0)$, $x^-_i=\max(-x_i,0)$ and, for $y\ge0$,

$$
h_c(y)=\sum_i y_i+c\max_i y_i.
$$

In dimension zero take $h_c=0$ and volume one for the singleton. We use $(z)_m=\prod_{j=0}^{m-1}(z+j)$, with the empty product equal to one.

## 1. Keeping the original region

Set $p=h_b(x^+)$ and $q=h_a(x^-)$. The identity

$$
p+q+|1-p+q|=\max(2p-1,2q+1)
$$

shows that the single inequality on the left with bound $t$ defines exactly

$$
K_{n,t}^{a,b}=\{x:p\le u,\ q\le v\}.
$$

When $a=b=0$, we have $p+q=\sum_i |x_i|$ and $p-q=\sum_i x_i$. Thus this is precisely Nevskii's $E_{n,t}$, including its boundary.

## 2. The volume of a nonnegative sector

Let $A_c^m(r)=\{y\in\mathbb R^m:y\ge0,\ h_c(y)\le r\}$ for $c>-1$ and $r\ge0$. Then

$$
\operatorname{vol}_m A_c^m(r)=\frac{r^m}{(1+c)_m}.
$$

For $m>0$ sort the coordinates in decreasing order and put $y_{m+1}=0$. The gaps $d_j=y_j-y_{j+1}$ are nonnegative, with unit Jacobian. The constraint reads $\sum_{j=1}^m(j+c)d_j\le r$. Every factor is positive. The resulting simplex has volume $r^m/(m!(1+c)_m)$. All $m!$ chambers have that volume, and the hyperplanes of ties have measure zero. For $m=0$ the formula reads one, also when $r=0$.

The [formal proof](../../lean/JacobiSector.lean) uses the same triangular change of variables in cumulative form. Set $z_j=(j+c)y_j+\sum_{k>j}y_k$ for $1\le j\le m$. Then $z_1=h_c(y)$ on the sorted chamber, and $z_j-z_{j+1}=(j+c)d_j$ with $z_{m+1}=0$. This maps the chamber onto the sorted part of the cube $[0,r]^m$ and has determinant $(1+c)_m$.

This calculation uses the sorted-coordinate method of [Doležalová and Vybíral, Theorem 5](https://arxiv.org/pdf/1906.04997#page=8) for Lorentz balls. Here the sorted weights are $1+c,1,\ldots,1$, so their initial sums are $j+c$.

## 3. Split by signs

Choose the $k$ coordinates that are nonpositive, reflecting them in the origin. On this orthant the constraints split into a product of $A_a^k(v)$ and $A_b^{n-k}(u)$. Only coordinate hyperplanes can belong to two different orthants, hence the [volume sum](../../lean/JacobiSigns.lean) is

$$
\operatorname{vol}_n K_{n,t}^{a,b}=
\sum_{k=0}^n\binom nk
\frac{v^k}{(1+a)_k}\frac{u^{n-k}}{(1+b)_{n-k}}. \tag{1}
$$

At $t=1$ only $k=0$ contributes. At that endpoint the region is exactly $A_b^n(1)$.

To see the connection with anti-blocking bodies, observe that $h_c$ is coordinatewise nondecreasing even for $-1<c<0$. On increasing coordinates, the increase in their maximum is bounded by the increase in their sum. Consequently $K_{n,t}^{a,b}=A_b^n(u)+(-A_a^n(v))$. Inclusion from left to right uses $x=x^+-x^-$, and the reverse follows from $(y-z)^+\le y$, $(y-z)^-\le z$ for $y,z\ge0$. For $a,b\ge0$ and $t>1$ this is the convex anti-blocking decomposition of [Artstein-Avidan, Sadovsky and Sanyal, Lemma 2.4](https://arxiv.org/pdf/2008.10394#page=8). The direct split above also works in the nonconvex and degenerate cases.

## 4. Match the coefficients

Multiply (1) by $(1+a)_n(1+b)_n/n!$. The coefficient of $u^{n-k}v^k$ becomes

$$
\frac{(1+a)_n}{(n-k)!(1+a)_k}
\frac{(1+b)_n}{k!(1+b)_{n-k}}
=\binom{n+a}{n-k}\binom{n+b}{k}.
$$

The sum is exactly the Jacobi polynomial by [DLMF 18.5.8](https://dlmf.nist.gov/18.5.E8). This proves the claim. In [JacobiVolume.lean](../../lean/JacobiVolume.lean), `binom` uses a falling product divided by a factorial, `jacobi` uses that finite expansion, and `jacobi_volume` relates it to real Lebesgue volume. The declarations `legendre_region` and `legendre_volume` give the special case from Section 1.

## 5. Shape and Chebyshev specializations

For $a,b\ge0$ the two constraints are maxima of finitely many linear forms. Boundedness follows from $h_c(y)\ge\min(1,1+c)\sum y_i$ for $y\ge0$. Thus $K$ is a convex polytope in this range. For $t>1$ and arbitrary $a,b>-1$ the function $\max(p/u,q/v)$ is continuous, positively homogeneous and positive off the origin, so $K$ is a star body.

In dimension one the set is the interval $[-v/(1+a),u/(1+b)]$. In dimension zero it is a point.

If $n\ge2$ and $b<0$, each of $u e_1/(1+b)$ and $u e_2/(1+b)$ belongs to $K$, but their midpoint gives $p=u(2+b)/(2(1+b))>u$. The negative side gives the same obstruction for $a<0$ when $v>0$. For $t=1$ the parameter $a$ has no effect on the set. Thus, for $n\ge2$ convexity is equivalent to $b\ge0$ and either $a\ge0$ or $t=1$.

By [DLMF 18.7.3](https://dlmf.nist.gov/18.7.E3) and [18.7.4](https://dlmf.nist.gov/18.7.E4), with $P_n^{(a,b)}(1)=(1+a)_n/n!$, the identities become

$$
T_n(t)=(1/2)_n\operatorname{vol}_n K_{n,t}^{-1/2,-1/2},
\qquad
U_n(t)=(n+1)(3/2)_n\operatorname{vol}_n K_{n,t}^{1/2,1/2}.
$$

The [diagonal-simplex construction](COMPANIONS.md) gives a convex model even for $T_n$.
