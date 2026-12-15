# How to make a singleton ratio superexponential

[Statement and sources](README.md) · [Lean reproduction](../../lean/README.md)

We construct a normalized extreme polymatroid from a system of binary linear equations. A family of systems with growing gain then answers [Newton's finiteness question, §6](https://doi.org/10.5281/zenodo.24517251).

## From equations to tight subsets

Let $I$ have $d$ elements and take a real vector $y$ on $I$. Adjoin an element $a$ and put $x_a=-1$, $x_i=y_i$ for $i\in I$. Suppose the only real vectors $z$ obeying

$$
x(R)=0\ \Longrightarrow\ z(R)=0\quad(R\subseteq I\cup\{a\})
$$

are multiples of $x$. Here $x(R)$ is the sum of the coordinates in $R$.

This hypothesis holds if $My=v$ for a binary matrix $M$ with trivial kernel and a binary right hand side $v$. For each row take its support and include $a$ precisely when the corresponding entry of $v$ is one. Each resulting set has $x$-sum zero, so $M z_I=-z_a v$. Injectivity gives $z=-z_a x$.

Set $w_i=|x_i|$, $B=\{i:x_i<0\}$, $C=w(B)$ and

$$
f(S)=\min\{C,w(S)\}.
$$

Since $a\in B$, we have $C\ge1$ and $f(a)=1$. This is a polymatroid. Indeed, the marginal gain at an unused element $i$ is $\min(w_i,\max(0,C-w(S)))$, which is nonnegative and decreases weakly as $S$ increases.

Consider a decomposition $f=g+h$ into polymatroids. Write $u_i=h(i)$. Each summand inherits two types of equality.

* If $w(S)\le C$, every singleton in $S$ has value $w_i$ under $f$. Hence $f(S)$ is the sum of its singleton values. Singleton subadditivity for both summands forces $h(S)=u(S)$.
* If $w(S)\ge C$, then $f(S)=f(N)$, where $N=I\cup\{a\}$. Monotonicity of both summands forces $h(S)=h(N)$.

In particular $u(S)=h(N)$ on every tight set $w(S)=C$. The set $B$ is tight. For every $R$ with $x(R)=0$, the symmetric difference $B\triangle R$ is tight too, since the change of weight is $x(R)$. Subtracting the two tight equations gives $z(R)=0$, where $z_i=-u_i$ on $B$ and $z_i=u_i$ elsewhere. The hypothesis forces $z=-z_a x=u_a x$. Hence $u_i=u_a w_i$, including when $x_i=0$.

Taking $h=f$ shows $f(i)=w_i$ for every singleton. For general $h$, the equality on $B$ gives $h(N)=u_a C$. Applying the two cases above to every $S$ gives $h=u_a f$ with $0\le u_a\le1$. This proves extremality and $a$-reduction. A polymatroid with $h(a)=0$ has zero marginal gain at $a$ on every set by submodularity, and conversely its gain at the empty set equals $h(a)$. Thus this reduction property is exactly the one in [Csirmaz's definition](https://www.mdpi.com/2227-7390/14/12/2223).

In particular, every invertible binary matrix $M$ of order $d$ and every binary $v$ yield a single extreme rank on $d+1$ elements with ratios $|(M^{-1}v)_i|$ for all $i$. This is [`inverse_vector`](../../lean/SingletonInverse.lean). The preceding steps are in [SingletonToggle](../../lean/SingletonToggle.lean), [SingletonRay](../../lean/SingletonRay.lean) and [SingletonRows](../../lean/SingletonRows.lean).

## A chain with growing gain

Take $m=2^s\ge4$, put $q=m/4$ and $k=m-3$. Start with $(1)$ and repeatedly replace $H$ by the block table

$$
\begin{pmatrix}H&H\\ H&-H\end{pmatrix}
$$

until the order is $m$. The columns are orthogonal with squared length $m$ and the first is all ones. For each other column $h$ take $c=(\mathbf1-h)/2$. Index these $m-1$ binary columns by $\ast,0,\ldots,k$. Orthogonality to the first column gives

$$
c_i^\mathsf{T} c_j=q(1+\mathbf1_{i=j}).
$$

Use the following system in $Y\in\mathbb R^m$, $t\in\mathbb R$ and $X_0,\ldots,X_k$.

$$
\begin{aligned}
Y+\sum_{j=0}^{k} c_j X_j&=0,\\
t+c_\ast^\mathsf{T}Y&=0,\\
X_0&=1,\\
X_{j+1}+t+c_j^\mathsf{T}Y&=0\qquad(0\le j<k).
\end{aligned}
$$

All coefficients and right hand sides are zero or one. The first two equations imply

$$
t+c_j^\mathsf{T}Y
=(c_j-c_\ast)^\mathsf{T}Y=-qX_j.
$$

Consequently $X_{j+1}=qX_j$. The solution is obtained by taking $X_j=q^j$ and then recovering $Y$ and $t$ in that order. With $X_0=0$ in the homogeneous system, all coordinates vanish. Thus the $m+1+(m-2)=2m-1$ variables are uniquely determined.

The transfer adds just the marked element. This gives a ratio $q^{m-3}$ on $2m$ elements. One may append zero coordinates. Each added singleton is itself a zero-sum set and forces the corresponding coordinate of any test vector $z$ to vanish.

The sign tables and their column products are proved in [SingletonSigns](../../lean/SingletonSigns.lean) and [SingletonIncidence](../../lean/SingletonIncidence.lean). [SingletonChain](../../lean/SingletonChain.lean), [SingletonPack](../../lean/SingletonPack.lean) and [SingletonForce](../../lean/SingletonForce.lean) verify the recurrence and encode its rows as actual subsets. [SingletonBlock](../../lean/SingletonBlock.lean) counts elements and proves padding.

## All sizes and both limits

For $n\ge16$ take the largest power of two $m\le n/2$. Then $m>n/4$ and the resulting bound is

$$
\lambda_n\ \ge\ (m/4)^{m-3}
\ \ge\ (n/16)^{\lfloor n/4\rfloor-3}.
$$

For any real $b\ge1$ and $n\ge\max(32,16b^8)$, the right side is at least $b^n$ because $8(\lfloor n/4\rfloor-3)\ge n$. The bound holds for all larger sizes at once. Given any positive target for the $(n-1)$st root, choose $b$ larger. The root therefore tends to infinity. Taking its natural logarithm yields the second limit. [SingletonGrowth](../../lean/SingletonGrowth.lean) and [SingletonLimit](../../lean/SingletonLimit.lean) prove these conclusions directly, with no dependence on asymptotic matrix estimates or supermultiplicativity.

## Sharper bounds and the truncated class

The rest of this note gives additional written results beyond the formal proof.

**An exact restricted maximum.** Let $\beta_n$ restrict $\lambda_n$ to truncations of nonnegative modular weights. For $n\ge2$,

$$
\beta_n=\max_{M,v}\|M^{-1}v\|_\infty
=\max_A\|A^{-1}\|_{\infty\to\infty},
$$

where $M$ ranges over nonsingular binary matrices of order $n-1$, $v$ over binary vectors of that length, and $A$ over nonsingular sign matrices of order $n$.

The transfer gives the lower bound for the first equality. Conversely, scale the total rank to one and use the singleton values $w_i=f(i)$ as weights. This preserves every value because clipping a weight at the cap cannot change a truncated sum. If the original cap exceeded the total weight one first lowers it to that total.

Consider the polytope of $u\ge0$ with $u(S)\le1$ whenever $w(S)\le1$ and $u(S)\ge1$ whenever $w(S)\ge1$. It contains $w$, is bounded by the singleton constraints, and the rank map $u\mapsto\min(1,u(S))$ is affine on it for each $S$. Express $w$ as a convex combination of vertices. Every used vertex has positive marked weight by reduction, since otherwise it would give a nonzero summand vanishing at $a$ and every vertex has total rank one. The ratio is a weighted average of the vertex ratios, with coefficients proportional to the convex weights times the marked weights.

At any used vertex $u$, the incidence rows of sets $S$ with $u(S)=1$ span the whole space. Indeed, the active constraints span by the vertex property, and besides such rows they can include only coordinates with $u_i=0$. Without a tight row, only zero-coordinate constraints could be active. Their normals cannot span because $u(N)\ge1$ forces at least one positive coordinate. Toggling a zero coordinate in it gives another tight row and recovers the missing unit vector by subtraction.

Take $n$ independent tight rows and fix one of them, indexed by $B$. From each of the others subtract the row of $B$, then negate all columns indexed by $B$. This gives $n-1$ independent binary rows with a null vector equal to $u$ with signs reversed on $B$. Its $a$-coordinate is nonzero. Deleting column $a$ therefore leaves an invertible matrix $M$. Writing $v$ for the deleted column gives the other singleton ratios as the absolute values of $M^{-1}v$. Ratio one at the marker is covered too, by taking the identity matrix. This proves the first equality.

For the second equality the maximum inverse norm can be tested on sign vectors by convexity of the cube. Choose the output coordinate being tested. Permute it away from the first column, normalize the first column and first row of $A$ to ones by sign changes, and apply the corresponding row signs to the right hand side. Column signs only change signs of the unknowns. Negate the right hand side if necessary to make its first entry one. Subtract the first equation from all others and divide by $-2$. This leaves exactly $Mz=v$ on the last $n-1$ coordinates, with binary $M,v$. Conversely any such system is obtained by bordering the sign block $\mathbf1\mathbf1^\mathsf{T}-2M$ by a first row and column of ones and using $(1,\mathbf1-2v)$ as right hand side. Invertibility follows by the same elimination.

**Growth within the class.** Cramer's rule bounds each ratio by $n^{n/2}/2^{n-1}$ since the denominator determinant of $M$ is a nonzero integer and the numerator is a binary determinant of order $n-1$. Bordering as above multiplies its absolute value by $2^{n-1}$, and the bordered sign determinant is at most $n^{n/2}$ by Hadamard's inequality.

For a lower bound apply the transfer to a unit vector $v$. It gives $\lambda_n\ge\beta_n\ge\chi(n-1)$, where $\chi(d)$ is the largest absolute entry in the inverse of a nonsingular binary matrix of order $d$. The [main theorem of Alon and Vũ](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf) gives $\log_2\chi(d)\ge \tfrac12 d\log_2 d-(2+o(1))d$. Thus

$$
\log_2\beta_n=\tfrac12 n\log_2 n+O(n),\qquad
\log_2\lambda_n\ge\tfrac12 n\log_2 n-O(n).
$$

The restriction matters already for $n=5$. The integral determinant bound gives $\beta_5\le3$. Weights $(1,1,1,2,3)$ with cap three attain it. The five tight sets $123,14,24,34,5$ have independent incidence rows, which force every summand's singleton vector to be proportional to the weights. The two cases in the first section then force proportionality of the entire rank. In contrast, Csirmaz reports $\lambda_5=4$.

**An elementary route to the same leading term.** Write $\lfloor n/2\rfloor$ as a sum of distinct powers of two and discard terms below four. Use a block for each remaining $m$. In each block after the first replace $X_0=1$ by $X_0+t_{\rm prev}+c_{k,\rm prev}^{\mathsf T}Y_{\rm prev}=0$, using the last data column of the preceding block. The feedback identity applies also at the last column. Thus the new starting value is the preceding terminal value times $q_{\rm prev}$. The system stays binary and is solved in block order. Its homogeneous system still has only the zero solution. Including one common marker takes $1+\sum_m(2m-1)\le n$ elements for $n\ge8$. With $D=\sum_m m=n/2-O(1)$ the logarithm of the last value is at least

$$
\sum_m(m-3)(\log_2 m-2)=D\log_2 D-O(D).
$$

Indeed if $2^r$ is the largest term, then $\sum_m m\log_2(D/m)\le 2^r\sum_{j\ge0}2^{-j}(j+1)=O(D)$, and $\sum_m\log_2 m=O(\log^2 D)$. Padding completes the construction.

## Relation to earlier methods

Tight-row extremality is classical. Under the complement transformation $g(S)=f(N)-f(N\setminus S)$ a capped sum becomes the positive part of an affine modular function. See [Rosenmüller and Weidner (1973)](https://doi.org/10.1016/0001-8708%2873%2990095-9) and the convex measure game criterion reviewed by [Studený and Kroupa, §7.1](https://arxiv.org/pdf/1410.8395#page=25). The argument above checks proportionality directly in the polymatroid cone.

The proof of [Alon and Vũ, Theorem 3.5.1, pp. 20–21](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=20) already constructs a nonsingular binary matrix $D$ with $u=D^{-1}\mathbf1\ge0$ and a superexponential ratio between positive coordinates in the study of indecomposable hypergraphs. This gives another route. Truncate $u$ at one. Every coordinate belongs to some row, so $u_i\le1$. Any summand $h$ has singleton vector $z$ satisfying $Dz=h(N)\mathbf1$ by the tight rows. Thus $z=h(N)u$ and the same two cases give proportionality everywhere. The large coordinate ratio survives unchanged.

An explicit related construction using Hadamard matrices of order $m$ to produce binary matrices of order $2m+6$ for threshold functions appears in [Cslib Frontier, AntiHadamard](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/BooleanAnalysis/PTFIntegerWeight/AntiHadamard.html). The $2m-1$ system above uses a reference column to cancel the common term. The contribution here is the application to the open growth question, with a direct realization and an independently checkable proof.
