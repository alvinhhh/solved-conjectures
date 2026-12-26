# Exact values for zero-sum subset selection in Euclidean space

Let $n\ge3$, $p=n+1$, $r=\lfloor p/2\rfloor$, $Q=\{r,p-r\}$, and put

$$
R(a,j)=\frac{j(a-j)}{a-1}\quad(a\ge2),\qquad L=R(p,r).
$$

For a finite indexed family $F$ of $m\ge k$ vectors in the closed Euclidean unit ball in $\mathbb R^n$ with sum zero, let $M_k(F)$ be the minimum squared norm of a sum of $k$ distinct indices. Write $T(k)^2=\sup_F M_k(F)$, allowing all lengths $m\ge k$ and all repetitions.

[Pinasco, §4 and §5](https://arxiv.org/pdf/2611.39059v1#page=8) gives $T(k)^2=R(p,k)$ for $1\le k\le r$ and $T(k)^2=L$ when $k\bmod p\in Q$. For the remaining cardinalities, [§7](https://arxiv.org/pdf/2611.39059v1#page=11) asks whether the supremum is strictly below $L$ and what its value is. We determine the value for every $n\ge3$ and every positive $k$. We also classify all attaining families for sufficiently large $k$ in each fixed dimension.

**All cardinalities.** For $1\le k\le r$ use $R(p,k)$ as above. For $(n,k)=(3,3)$ the squared value is $1$. For $(n,k)=(4,3)$ the central residue rule gives $3/2$. For every remaining pair use (1) below. The [uniform upper bound](UNIFORM.md) proves (1) for $p\ge6$ and $k\ge\max(4,\lceil p/2\rceil)$. Its finite range uses exact rational calculations. The matching examples in §1 are valid throughout this range. For $p=4,5$ and $k\ge4$, substituting the possible remainders in (1) gives the formulas in the two chapters below.

The [dimension-three](THREE.md) and [dimension-four](FOUR.md) chapters give the value for every positive $k$ in those dimensions. The [four-index chapter](FOUR-SUBSETS.md) gives all values, maximizing families and possible attaining lengths for $k=4$ and $n\ge3$.

**Value formula.** For $n\ge3$ and $k\ge\max(4,\lceil p/2\rceil)$ define, for $q\in Q$,

$$
a_q=\lfloor (k-q)/p\rfloor,\qquad j_q=k-q-pa_q,
\qquad c_q=k-2a_q-1.
$$

Then $c_q>2$ for all $q\in Q$ and

$$
\boxed{\displaystyle T(k)^2=\max_{q\in Q}
\left(1+\frac{L-1}{1+R(p,j_q)/[c_q(c_q-2)]}\right).}
\tag{1}
$$

For every maximizing $q$, there exists an attaining family of length $(p-2)k+2q-p$. For sufficiently large $k$ in each fixed dimension, §4 describes all possibilities.

Along any residue class $k\equiv h\pmod p$,

$$
\boxed{\displaystyle
\lim_{k\to\infty} k^2(L-T(k)^2)=
\frac{p^2(L-1)}{(p-2)^2}\min_{q\in Q} R(p,(h-q)\bmod p).}
\tag{2}
$$

Here the remainder belongs to $\{0,\ldots,p-1\}$. The limit is positive precisely off the central classes $Q$. In fact the error in replacing the scaled difference by its limit is $O_n(1/k)$ by (1).

Sections 2–4 give a second argument for sufficiently large $k$ at fixed $n$, including the classification. [Computing a sufficient threshold](EFFECTIVE.md) makes the value part of that argument effective. [Dimension three](THREE.md) treats every positive integer $k$ in that dimension.

## 1. Equalizing the sums of a prescribed type

Take nonnegative integers $b_1,\ldots,b_p$ with $\sum b_i=k-q$, $q\in Q$, and assume

$$
d_i=k-2b_i-1>0,\qquad D=\sum d_i=(p-2)k+2q-p,\qquad H=D\sum_i\frac1{d_i}.
$$

By Cauchy, $H\ge p^2$. Define

$$
\theta_i=\frac12\left(1-\frac{(p-2)d_i}{D}\right)
=\frac{(p-2)b_i+q-1}{D},\qquad
x_i=k\theta_i-b_i=\frac12\left(1-\frac{(p-2q)d_i}{D}\right).
$$

Thus $\theta$ is a positive probability vector and $\sum x_i=q$. Since $|p-2q|\le1$ and $0<d_i<D$, we have $0<x_i<1$. Let

$$
A_i=\frac{4D}{d_i[H-(p-2)^2]},\qquad
G_{ij}=A_i\mathbf1_{i=j}+1-\tfrac12(A_i+A_j).
$$

The diagonal is one. Also $G\theta=0$ since

$$
A_i(1-2\theta_i)=\frac{4(p-2)}{H-(p-2)^2},\qquad
\sum_j A_j\theta_j=2-\frac{4(p-2)}{H-(p-2)^2}.
$$

On the sum-zero hyperplane $f^{\mathsf T}Gf=\sum A_i f_i^2$ is positive definite. The hyperplane and $\mathbb R\theta$ are complementary, hence $G$ is positive semidefinite of rank $p-1$. Realize it by unit columns $v_i$ of a matrix $V$ in $\mathbb R^n$. Then $\ker V=\mathbb R\theta$. The columns are affinely independent, and $G=G(b,q)$ determines them up to an orthogonal map.

This is an orthocentric simplex. Indeed, $\langle v_i-v_l,v_j-v_l\rangle=A_l$ for distinct $i,j,l$. The orthocenter has barycentric weights $d_i/D$ and the circumcenter has weights $\theta_i$. See Edmonds, Hajja and Martini, [*Orthocentric simplices and their centers*, Theorems 3.1 and 3.3](https://arxiv.org/pdf/math/0508080#page=6) and [Theorem 4.9, (28)–(29)](https://arxiv.org/pdf/math/0508080#page=16). In particular, writing $d=(d_i)$,

$$
O=Vd/D=V\mathbf1/(p-2),
$$

where the second equality follows from $V\theta=0$. To see the altitude property directly, for distinct $i,j,l$ one has $\langle O-v_l,v_i-v_j\rangle=(d_i A_i-d_j A_j)/D=0$. We use the arithmetic of the weights to compare all integer selections.

For any integer vector $t$ (even with negative entries) of sum $k$, put $y=t-b$, so $\sum y_i=q$. Since $Vt=V(y-x)$, $\sum_i(y_i-x_i)=0$ and $A_i(1-2x_i)=4(p-2q)/[H-(p-2)^2]$ is independent of $i$,

$$
\begin{aligned}
\|Vt\|^2
&=\sum_i A_i(y_i-x_i)^2\\
&=B(b,q)+\sum_i A_i y_i(y_i-1),\\
B(b,q)&=\sum_i A_i x_i(1-x_i)
=\frac{H-(p-2q)^2}{H-(p-2)^2}.
\end{aligned}
\tag{3}
$$

Every integer $y_i$ has $y_i(y_i-1)\ge0$. Exactly the binary choices $y$ give equality. The family with $D\theta_i=(p-2)b_i+q-1\ge b_i+1$ copies of $v_i$ sums to zero and allows every binary choice, giving minimum $B(b,q)$.

For fixed $k,q$, the value $B$ decreases strictly with $H$ since $2\le q\le p-2$. Strict convexity of $1/d$ gives the minimum $H$ when the $b_i$ differ by at most one. Indeed, moving a unit from a larger count to a smaller count differing by at least two strictly lowers the sum of reciprocals while keeping $d_i>0$. For balanced counts, $j_q$ values of $d_i$ equal $c_q-2$ and the others equal $c_q$. In the range of (1), $c_q>2$ since $a_q=0$ gives $k-1\ge3$ and $a_q\ge1$ gives $(p-2)a_q+q+j_q-1\ge3$. Hence

$$
H-p^2=\sum_{i<j}\frac{(d_i-d_j)^2}{d_i d_j}
=\frac{4 j_q(p-j_q)}{c_q(c_q-2)}.
$$

Substitution into (3) gives precisely the term in (1) for $q$, proving the lower bound. Denote the right side of (1) by $B_k$. Writing $B_q$ for the branch indexed by $q$ at this $k$, we have

$$
L-B_q=\frac{(L-1)R(p,j_q)}{c_q(c_q-2)+R(p,j_q)}.
$$

In particular $B_k\to L$.

## 2. Locating a collection of $k-q+p$ indices

We use the affine reduction of [Ambrus, Bárány and Grinberg](https://arxiv.org/abs/1502.04027v2) and the rounding bound of [Tinarrage](https://arxiv.org/pdf/2606.25854v1#page=23) in the form of [Pinasco, Lemma 2.1 and Theorem 3.1](https://arxiv.org/pdf/2611.39059v1#page=4), including Pinasco's equality case.

* Write $F=(w_i)_{i=1}^m$. There are disjoint index sets $I,J$ with $|J|\le p$ and coefficients $0<\lambda_i<1$ on $J$ such that $\sum_{i\in I}w_i+\sum_{i\in J}\lambda_i w_i=0$ and $|I|+\sum_{i\in J}\lambda_i=k$. Take an extreme point of the box $[0,1]^m$ subject to the vector and cardinality constraints, feasible by the constant vector $k/m$. Use its ones for $I$ and fractional entries for $J$. A dependence among $(w_i,1)$ for $i\in J$ would permit opposite small perturbations.
* Relabel the members on $J$ as $v_1,\ldots,v_a$ with corresponding coefficients $\lambda_i$. For $a\ge2$ and $q_0=\sum_i\lambda_i$, the minimum of $\|\sum_i(y_i-\lambda_i)v_i\|^2$ over binary $y$ of sum $q_0$ is at most $R(a,q_0)$. For $2\le q_0\le a-2$ equality requires a centered regular unit simplex and $\lambda_i=q_0/a$. The rounding statement holds also for $\lambda_i\in[0,1]$ with integral sum $1\le q_0<a$.

In particular, a limit on the boundary of the coefficient box cannot have rounding cost $L$. Fix any integral coordinates at their given values. If none remain the cost is zero. Otherwise the remaining fractional coordinates have integral total and there are fewer than $p$ of them. The bound for this smaller number is strictly below $L$.

Consider any sequence $k\to\infty$ with $M_k(F)\ge B_k$. We extract subsequences only of data of bounded size. In particular, if the supremum exceeds $B_k$ for arbitrarily large $k$, we can choose one violating finite family for each such $k$ without assuming attainment or bounding its length.

Adjoining $q_0$ indices of $J$ to $I$ gives the rounding error as a $k$-sum. An empty $J$ would give zero and $|J|=1$ is impossible. Thus

$$
B_k\le M_k(F)\le R(a,q_0)\le L.
$$

The endpoints $q_0=1,a-1$ give $1<L$. For fixed $q_0\ge2$, $R(a,q_0)$ increases strictly with $a$. Maximizing the quadratic in $q_0$ at $a=p$ gives equality only on $Q$. Since the list of pairs is finite and $B_k\to L$, eventually $a=p$ and $q_0\in Q$. Pass to a subsequence with $q_0$ fixed. By compactness, continuity of the minimum over finitely many choices and the closed-box equality case, along a further subsequence

$$
v_i\to u_i,\qquad \lambda_i\to q_0/p,\qquad \sum_{i\in I} w_i\to0,
$$

where $U=(u_i)$ is a centered regular unit simplex. Its Gram matrix is $(p\,\mathrm{Id}-\mathbf1\mathbf1^{\mathsf T})/(p-1)$, so $\ker U=\mathbb R\mathbf1$ and $\|u_E\|^2=R(p,|E|)$ for $u_E=\sum_{i\in E}u_i$.

We apply the polytope and complementary selection argument of [Pinasco, §5, equation (9) and the proof following it](https://arxiv.org/pdf/2611.39059v1#page=9) to this limiting simplex. Let $s$ be a positive integer with $s\le(p-1)/2$ and $R(p,s+1)=L$. If $\|w\|\le1$ and $\|w+u_E\|^2\ge L$ for every $s$-set $E$, then $w$ is one of the $u_i$, or $w=0$ and $s=(p-1)/2$. To see this, set $h=s/(p-1)$. The convex hull $P$ of the $u_E$ is given by

$$
-h\le\langle z,u_i\rangle\le (p-s)/(p-1).
$$

Indeed write $z=Uc$ uniquely with $\sum c_i=s$. Since $\langle z,u_i\rangle=(pc_i-s)/(p-1)$, these inequalities say $0\le c_i\le1$, and the vertices of this slice of the cube are binary by perturbing any two fractional entries. Thus $P$ contains the radius-$h$ ball. Using $R(p,s+1)-R(p,s)=1-2h$ and $\sigma=\max_{z\in P}\langle -w,z\rangle\ge h\|w\|$, we have

$$
0\ge 1-2h-\|w\|^2+2\sigma\ge(1-\|w\|)(1+\|w\|-2h)\ge0.
$$

Except for the stated zero case, $\|w\|=1$ and $-hw$ must be on the boundary of $P$. Only a lower facet can be active, forcing $w=u_i$.

For any member $w$ indexed by $I$, remove it and adjoin $J\setminus E$ with $|E|=p-q_0-1$. The resulting $k$-sum is $-(w+u_E)+o(1)$ uniformly, since the error is at most $\|\sum_{i\in I}w_i\|+\sum_{i\in J}\|v_i-u_i\|$. The observation applies with $s=p-q_0-1$. Every member of $I$ tends uniformly in distance to the vertex set, allowing also zero only if $p=2r+1$ and $q_0=r$. Otherwise one could extract a convergent subsequence of violating members. At most one member can be near zero for large $k$, since removing two and adjoining $r+2$ elements of $J$ would give squared norm tending to $R(p,r+2)<L$.

If there is such a member, drop it from $I$ and put $q=q_0+1=r+1\in Q$. Otherwise put $q=q_0$. Pass to a subsequence with $q$ fixed. We use only $|I|=k-q$ and $\sum_{i\in I}w_i=o(1)$ from the adjusted selection. The original coefficients still satisfy $\lambda_i\to q_0/p$.

Group each remaining member of $I$ by its nearest $u_i$, and adjoin $v_i$ to the corresponding group. Write the group sizes as $b_i+1$. Every member of group $i$ is uniformly $u_i+o(1)$, and $\sum b_i=k-q$. Summing the group errors over $I$ and dividing by $k$ gives $U(b/k)=o(1)$. Since $\sum_i b_i/k\to1$, the kernel description yields $b_i/k\to1/p$. Thus the parameters of §1 are defined for these $b_i$ for all large $k$ and

$$
\theta_i\to1/p,\qquad x_i\to q/p,\qquad G\to U^{\mathsf T}U.
$$

Let $W_i$ be the mean vector in group $i$, and write $W$ for the matrix of these columns. An essential control on translation is

$$
z=kW\theta=W(b+x)=\sum_{i\in I}w_i+\sum_i(v_i-W_i)+Wx=o(1).
\tag{4}
$$

This identity uses one additional member per group. It avoids accumulating the individual approximation errors across $k$ indices.

## 3. Exact comparison near the simplex

We prove that the groups found in §2 eventually consist of identical copies within each group and that $W^{\mathsf T}W=G$. The proof uses only $b_i/k\to1/p$, uniform convergence of group $i$ to $u_i$, (4), and the lower bound $B(b,q)$ on the squared norms of the $k$-sums in these groups. This lower bound holds since $M_k(F)\ge B_k\ge B(b,q)$ by §1.

The uniform subset average and index exchanges below follow the approach of [Pinasco, §3.5](https://arxiv.org/pdf/2611.39059v1#page=7). We also need to control translation and individual deviations within groups.

Write each group member as $W_i+e_{i,l}$, where $\sum_l e_{i,l}=0$. For a binary vector $y$ of sum $q$, let $Y$ be its support, $f=y-x$, and select all group members except one arbitrary member $l_i$ in each group $i\notin Y$. The number selected is $k$ and their sum is

$$
W f+z-E,\qquad E=\sum_{i\notin Y}e_{i,l_i}.
$$

Set $P=W^{\mathsf T}W-G$. By (3),

$$
0\le f^{\mathsf T}P f+2\langle W f,z-E\rangle+\|z-E\|^2
\tag{5}
$$

for every choice of omissions. The diagonal entries of $P$ are nonpositive since $\|W_i\|\le1$.

Suppose along a subsequence

$$
\delta=\max\{\|P\|_{\mathrm F},\|z\|,\max_{i,l}\|e_{i,l}\|\}>0.
$$

Then $\delta\to0$. Pass to limits $P/\delta\to P_0$, $z/\delta\to z_0$. The exact relation $P\theta=W^{\mathsf T}z/k$ gives $P_0\mathbf1=0$. Average (5) over independent uniform omissions for a fixed $Y$. As $\mathbb E E=0$ and $\|z-E\|^2\le(p+1)^2\delta^2$, division by $\delta$ and passage to the limit give

$$
y^{\mathsf T}P_0 y+2\langle u_Y,z_0\rangle\ge0.
\tag{6}
$$

Using the single and pair inclusion probabilities $q/p$ and $q(q-1)/(p(p-1))$, the uniform average of the left side over all $Y$ is

$$
\frac{q(p-q)}{p(p-1)}\operatorname{tr} P_0\le0
$$

by $P_0\mathbf1=0$ and $\sum u_i=0$. Thus $P_0$ has zero diagonal, and (6) is equality for every $Y$.

For four distinct indices $i,j,l,m$, fix $q-2$ other indices (possible since $0\le q-2\le p-4$) and take the alternating sum of the equalities for the additions $il,jm,im,jl$. This gives

$$
(P_0)_{il}-(P_0)_{jl}=(P_0)_{im}-(P_0)_{jm}.
$$

For each fixed $i,j$ the difference is therefore constant over $l\notin\{i,j\}$. Its sum is zero by symmetry, the zero diagonal and zero row sums. Hence in every column all off-diagonal entries agree and they vanish by the column sum. Consequently $P_0=0$. Now (6) forces $z_0=0$ because the $u_Y$ span $\mathbb R^n$. Their differences include every $u_i-u_j$.

It follows that, after a further subsequence, a fixed group $i$ contains a residual $e_{i,l}$ with $e_{i,l}/\delta\to e$ of norm one. The unit ball constraint

$$
P_{ii}+2\langle W_i,e_{i,l}\rangle+\|e_{i,l}\|^2\le0
$$

gives $\langle u_i,e\rangle\le0$. For any $Y$ avoiding $i$, omit this member and average (5) only over the other omissions. Division by $\delta$ now gives $\langle u_Y,e\rangle\le0$. Averaging over these $Y$ gives $-q\langle u_i,e\rangle/(p-1)\le0$. All the inequalities are thus equalities. The $q$-sums avoiding $i$ span $\mathbb R^n$ as well. Deleting $u_i$ leaves a basis. In that basis the incidence vectors of the $q$-sets span by their differences and their nonzero constant average, since $1\le q\le p-2$. This contradicts $\|e\|=1$.

Therefore $\delta=0$ eventually. This proves the exact comparison. The groups allow a $k$-sum with squared norm $B(b,q)$, so

$$
B_k\le M_k(F)\le B(b,q)\le B_k.
$$

In particular the counts $b_i$ must be balanced. If a family exceeded $B_k$ for arbitrarily large $k$, the preceding argument applied to such a sequence would be a contradiction. This establishes the uniform upper bound for all sufficiently large $k$, without any restriction on the original family length. The construction in §1 completes (1). Formula (2) follows from $c_q=(p-2)k/p+O_n(1)$ and the finite maximum. $\square$

## 4. Structure of all eventual maximizers

For each fixed $n\ge3$ and all sufficiently large $k$, every maximizing family contains, up to an orthogonal map and relabeling, at least $b_i+1$ copies of each vertex $v_i$ of a simplex with Gram matrix $G(b,q)$, for some maximizing $q$ and balanced $b$. All additional members are copies of the same vertices with at most one exception. An exception is possible only for odd $p$ and $q=(p+1)/2$. Writing $V$ for the matrix of distinct vertices, the exception then equals $V\mathbf1/(p-2)$ and has norm $O_n(1/k)$. Both forms are sufficient, subject to the original zero-sum requirement and containment of the specified groups.

To prove the statement, take any sequence of maximizers. Along a subsequence the core groups are exact by §§2–3. Write $V$ for their matrix of distinct vertices. A member $w$ outside these groups can be adjoined to the counts $b$ and $q-1$ distinct vertex additions. Since $Vb=-Vx=o(1)$, the observation in §2 with $s=q-1$ applies in the limit. Thus every additional member approaches the vertex set uniformly, allowing zero only for the stated exceptional case. If an additional member approaches $u_i$ but differs from $v_i$, replace a single copy in group $i$ by this member. The new groups still have $b_i/k\to1/p$ and uniform convergence to $u_i$. Their $z$ changes by $k\theta_i(w-v_i)/(b_i+1)=o(1)$, and all their $k$-sums come from the same family. The comparison of §3 forces equality of the group members. Since $b_i/k\to1/p$, an original copy remains, forcing $w=v_i$, a contradiction. Two members near zero would allow the counts $b$ plus these two and $q-2$ distinct additions, with squared norm tending to $R(p,q-2)<L$.

Suppose now $p=2r+1$ and $q=r+1$. Put

$$
w_{\ast} = V(2x-\mathbf1)=V(d_i/D)_{i=1}^p=\frac1{p-2}V\mathbf1.
$$

This is the orthocenter $O$ of §1. Since $x_i=q/p+O_n(1/k)$ and $\theta_i=1/p+O_n(1/k)$ for balanced counts, $\|w_{\ast}\|=O_n(1/k)$. For any integer vector $y$ of sum $q-1$,

$$
V(b+y)+w_{\ast} =V(y-(\mathbf1-x))=-V((\mathbf1-y)-x).
$$

Here $\mathbf1-y$ has sum $p-q+1=q$, so by (3), applied to the possibly signed vector $b+\mathbf1-y$, the squared norm is at least $B_k$ and equals $B_k$ for all binary $y$. This proves sufficiency for selections using $w_{\ast}$. All other selections are covered by (3).

Conversely, if an additional member $w=o(1)$ exists, put $a=w-w_{\ast}$. For all binary $y$ of sum $q-1$, write $s_y=V(b+y)+w_{\ast}$. The inequalities $\|s_y+a\|^2\ge B_k=\|s_y\|^2$ give

$$
2\langle s_y,a\rangle+\|a\|^2\ge0.
$$

As $s_y\to u_Y$ for finitely many $Y$, the error in each inner product is at most $\max_y\|s_y-u_Y\|\|a\|$. The support bound in §2 yields $\min_y\langle s_y,a\rangle\le -(q-1)\|a\|/(2(p-1))$ eventually, uniformly in $a$. Since $a=o(1)$ this forces $a=0$. This completes necessity. The subsequence arguments give uniform statements for large $k$ by applying them to any hypothetical sequence of counterexamples.

**Multiplicities.** Put $h_i=(p-2)b_i+q-1$ and let $N_i$ count copies of $v_i$. For constant $b_i=a$, all $N_i$ equal a common integer at least $a+1$, with a single zero allowed when $p=2r+1$ and $q=r+1$. Otherwise $b$ takes two consecutive values, so $g=\gcd_i h_i=\gcd(p-2,q-1)$. The integer kernel of $V$ is generated by the primitive vector $h/g$, by Bézout's identity.

* For nonconstant $b$ with vertices alone, $N=t h/g$ for any integer $t\ge1$. Indeed $h/g=2b+\mathbf1$ for even $p$ and $h/g=h$ for odd $p$, so these counts always contain the required groups.
* With an exception and nonconstant $b$, $p=2r+1$ and $q=r+1$. Then $N=2b+\mathbf1+t h$ for any integer $t\ge0$. The construction below supplies the particular solution, and $t<0$ is impossible since $(2b_i+1)-h_i=(4-p)b_i+2-q<0$.

**Example with an exception.** Suppose $p=2r+1$ and $q=r+1$ maximizes (1). Take $2b_i+1$ copies of each vertex and one copy of $w_{\ast}$. The vector $w_{\ast}$ is in the ball even without an asymptotic estimate, since the $d_i/D$ are positive and sum to one. The family has length $2k$ and total sum $V(2b+\mathbf1)+w_{\ast}=2kV\theta=0$. In the central case $b$ is constant and $w_{\ast}=0$. In the noncentral case $b$ is nonconstant and $w_{\ast}\ne0$ by the kernel description. In particular, the same construction at $n=k=4$, $q=3$, $b=(1,0,0,0,0)$ has $d_i=1,3,3,3,3$, $D=13$, $H=91/3$ and $B=11/8$. It has three copies of the first vertex $v_1$, one copy of each other vertex and $w_{\ast}=-v_1/2$, recovering [Pinasco's lower-bound example](https://arxiv.org/pdf/2611.39059v1#page=11). The matching upper bound at $n=k=4$ is proved separately in the [four-index chapter](FOUR-SUBSETS.md).

## Scope and prior work

In [*Uniform strict gaps for fixed-cardinality zero-sum subset sums*, DOI 10.5281/zenodo.24914319](https://api.datacite.org/dois/10.5281/zenodo.24914319), Zixuan He reports strictness for every noncentral $k$ in dimension $n\ge3$. The preserved abstract describes the limit superior over family lengths at fixed $n,k$ as a compact maximum over $n+1$ weighted points. It also describes a return to distinct indices for long families and arbitrary-accuracy bounds of width $3k\varepsilon$ by combining this estimate with finitely many shorter lengths. This account is limited to the abstract. We make no claim of priority for strictness or approximation.

Equation (1) concerns exact values as $k$ varies with $n$ fixed. Equation (2) and the classification in §4 are further conclusions. The [uniform proof](UNIFORM.md) removes the threshold for the values in (1). The classification argument here still needs $k$ sufficiently large in each fixed dimension. The classification in [dimension four](FOUR.md) holds for every $k\ge4$.
