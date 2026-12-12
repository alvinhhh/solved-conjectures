# Affine rank of Krotov’s perfect codes under equivalence

[Result and checks](README.md) · [Formal proof](../../lean/Equivalence.lean)

This page treats the first tiling. The [second proof](THEOREM2.md) handles both orientations of the projective tiling. See also the [switching proof](SWITCHING.md) for Schönheim and Phelps–Villanueva, and the [sharp bound on the translation kernel](TRADEOFF.md) for rank loss under relabeling.

**Theorem.** Let $F=\mathbb F_q$, where $q=p^s$ for a prime $p$ and an integer $s\ge1$. Suppose $q\ge4$ and $m\ge3$. Construct $C$ by applying Proposition 1 to the explicit tiling in the proof of Theorem 1 of [Krotov](https://arxiv.org/pdf/2207.00105v2), with any allowed column representatives. Write $J$ for its coordinate set. For every permutation $\sigma$ of $J$ and every family of bijections $\pi_j:F\to F$, put

$$
R(w)_{\sigma(j)}=\pi_j(w_j).
$$

Then

$$
\operatorname{aff}_F R(C)=F^J,\qquad
\operatorname{rank}_F R(C)=|J|=\frac{q^m-1}{q-1}.
$$

Moreover the space of normalized, prime-field-valued coordinate checks on $C$, defined below, has dimension $m(s-1)$ over $\mathbb F_p$.

Rank here is the dimension over $F$ of the direction of the affine span, as on p. 3 of the paper. The maps $R$ include symbol permutations that move zero. They are closed under composition and inversion, so the assertion covers arbitrary sequences of the indicated equivalence operations.

## 1. The two tiles and the code

Write the syndrome space as $X\oplus Y=F^m\oplus F^m$. Use $e_i$ for the standard basis in either copy, with indices cyclic modulo $m$. In Krotov’s notation $\bar x_i=(e_i,0)$ and $\bar y_i=(0,e_i)$. Define

$$
B(y)_i=\mathbf 1_{y_i=1},\qquad
g(x)_i=
\begin{cases}
x_{i+1} & x_{i+1}\ne0,\quad x_k=0\text{ for all }k\notin\{i,i+1\},\\
0 & \text{otherwise}.
\end{cases}
$$

The indicator takes the values $0,1$ in $F$. The tiles are

$$
U=\{(x,g(x)):x\in X\},\qquad
V=\{(B(y),y):y\in Y\}.
$$

To see the correspondence with [Theorem 1, pp. 5–6](https://arxiv.org/pdf/2207.00105v2#page=5), start with $X\oplus0$. For each $i$ and $\gamma\ne0$ replace the strip

$$
H_{i,\gamma}=\{(t e_i+\gamma e_{i+1},0):t\in F\}
\quad\text{by}\quad
U_{i,\gamma}=H_{i,\gamma}+(0,\gamma e_i).
$$

The horizontal coordinates determine the strip uniquely whenever there is one. Indeed, if strips for $i\ne j$ both applied, the nonzero entry at $i+1$ would force $j=i+1$. The second strip would require a nonzero entry at $i+2$, outside $\{i,i+1\}$ even for $m=3$. For fixed $i$ the value of $\gamma$ is forced. Thus the replacements give exactly the graph of $g$, including the case $t=0$. For $V$, the paper replaces the single point $\bar y_i$ of each vertical axis by $\bar y_i+\bar x_i$ and adds the resulting sets. This adds $e_i$ horizontally exactly when $y_i=1$.

For completeness, $X\oplus0$ and $V$ tile the syndrome space uniquely since the vertical coordinate determines the summand in $V$. Each strip replacement preserves this property. For fixed target vertical coordinate $y$, the old horizontal sums from the strip form $F e_i+\gamma e_{i+1}+B(y)$. The new sums replace $B(y)$ by $B(y-\gamma e_i)$, changing only coordinate $i$ and hence leaving this coset unchanged. Each sum in the coset still occurs once, since the vertical summand now fixes the vector in $V$ and the remaining scalar $t$ is unique.

The map $g$ satisfies $g(a x)=a g(x)$ for all $a\in F$, by preservation of support for $a\ne0$ and by $g(0)=0$. Thus $U$ is a union of lines through zero. Choose one nonzero vector $M_j=(u_j,v_j)$ on each such line. Equivalently,

$$
J\times F^\times\longrightarrow U\setminus\{0\},\qquad
(j,a)\longmapsto aM_j
$$

is bijective. Since $|U|=q^m$, the length is $(q^m-1)/(q-1)$. Define the syndrome

$$
S(w)=\sum_{j\in J}w_j M_j=(x(w),y(w)).
$$

By [Proposition 1, equation (1), p. 4](https://arxiv.org/pdf/2207.00105v2#page=4), the code is exactly

$$
C=\{w:S(w)\in V\}=\{w:x(w)=B(y(w))\}.
$$

In fact the words of Hamming weight at most one map bijectively to $U$. Decomposing $S(w)$ uniquely in $U+V$ therefore specifies the unique error of weight at most one whose subtraction puts $w$ in $C$. This proves perfection. The line immediately before [Corollary 1, p. 7](https://arxiv.org/pdf/2207.00105v2#page=7) specifies the combination of Theorem 1 and Proposition 1. The result here concerns that construction, with every ordering and scaling of its columns.

## 2. Three disjoint ways to realize horizontal syndromes

For the remainder, it suffices that each nonzero point of $U$ be a scalar multiple of some column. Neither multiplicity one nor the absence of extra columns is used.

Call a column plain if $v_j=0$, and let $P$ be the set of plain indices. Every $(x,0)$ is the syndrome of a word supported in $P$. Indeed, if all entries of $x$ are nonzero, then $g(x)=0$ because $m\ge3$. Such $x$ span $X$. Changing one entry of the all-ones vector to a fixed $a\notin\{0,1\}$ gives, by subtraction, $(a-1)e_i$ for each $i$.

For each $i$ and $t\in F$, the point

$$
L_i(t)=(t e_i+e_{i+1},e_i)
$$

lies in $U$. Select a column and nonzero multiplier realizing this point. Different pairs $(i,t)$ use different columns, since the vertical support specifies $i$ and the ratio of the horizontal and vertical entries at $i$ specifies $t$. All these columns are outside $P$.

Choose four distinct elements $t_1,t_2,t_3,t_4$ of $F$. Let $D_1$ consist of the selected indices for the first two slopes over all $i$, and $D_2$ those for the last two. Each of these sets realizes every horizontal syndrome, since for distinct slopes

$$
L_i(t)-L_i(t')=((t-t')e_i,0).
$$

Thus $P,D_1,D_2$ are pairwise disjoint, and each supports a word with any prescribed syndrome $(x,0)$. Four slopes suffice also in the smallest case $q=4$.

## 3. Classifying all normalized checks

Let $G$ be any abelian group, written additively. A normalized check consists of functions $f_j:F\to G$ such that $f_j(0)=0$ for each $j$ and

$$
T(w):=\sum_{j\in J}f_j(w_j)=0\quad\text{for all }w\in C.
$$

The functions are arbitrary. Initially, $T(u+v)=T(u)+T(v)$ is available only when the supports are disjoint.

**Claim.** These checks correspond bijectively to additive maps $A:X\to G$ satisfying $A(e_i)=0$ for every $i$. The correspondence is

$$
f_j(b)=A(bu_j).
$$

For each $z\in X$, choose a word $d(z)$ supported in $P$ with syndrome $(-z,0)$, and define $A(z)=-T(d(z))$. If $w$ is supported outside $P$ and has syndrome $(x,y)$, then $w+d(x-B(y))$ belongs to $C$. Disjointness yields

$$
T(w)=A(x-B(y)). \tag{1}
$$

Take words on $D_1,D_2$ of syndromes $(x,0),(z,0)$ respectively. Applying (1) to both and to their sum proves $A(x+z)=A(x)+A(z)$. For any word $w$ on $P$ of syndrome $(x,0)$, add a word on $D_1$ of syndrome $(-x,0)$. The sum belongs to $C$, so $T(w)=-A(-x)=A(x)$.

Now fix $i$ and choose $a\notin\{0,1\}$. Use two distinct selected columns at $i$ to form single-coordinate words with syndromes $aL_i(t_1)$ and $(1-a)L_i(t_2)$. Call their horizontal parts $x,z$. The vertical parts have zero image under $B$ separately, since neither $a$ nor $1-a$ is $1$. Their sum is $e_i$, with $B(e_i)=e_i$. Equation (1) and disjointness give

$$
A(x+z-e_i)=A(x)+A(z).
$$

Hence $A(e_i)=0$, in every characteristic. Each $B(y)$ is a sum of these basis vectors, so $A(B(y))=0$. Formula (1) now yields $T(w)=A(x(w))$ on words supported outside $P$. The same holds on $P$, and splitting any word into these two parts proves the formula everywhere. Single-coordinate words give the claimed $f_j$. Every $x$ is reached horizontally, so $T$ determines $A$ uniquely.

Conversely, given such an additive map, summing the displayed formula for $f_j$ gives $T(w)=A(x(w))$. This vanishes on $C$ and each $f_j$ vanishes at zero, proving the claim.

## 4. Why no equivalence lowers rank

First note a consequence of the claim. Suppose each $f_j$ that vanishes at some nonzero symbol vanishes identically. For each $i$, coverage of $(e_i,g(e_i))$ gives $j$ and $a\ne0$ with $a u_j=e_i$. Thus $f_j(a)=A(e_i)=0$, forcing $f_j$ to vanish on $F$. In particular

$$
A(t e_i)=f_j(ta)=0\quad(t\in F).
$$

Additivity across the axes forces $A=0$, and every $f_j$ is zero. This step is essential over extension fields, where additivity alone does not extend a zero at $e_i$ to its entire $F$-line.

Let $W$ be the direction of $\operatorname{aff}_F R(C)$, and let $Q:F^J\to F^J/W$ be the quotient map. Write $\delta_k$ for the coordinate unit vector in $F^J$. Define

$$
f_j(b)=(\pi_j(b)-\pi_j(0))\,Q(\delta_{\sigma(j)}).
$$

Their sum at $w$ is $Q(R(w)-R(0))$. Since $0\in C$, this sum vanishes on $C$, and the functions are normalized. A nonzero root forces $Q(\delta_{\sigma(j)})=0$ because $\pi_j$ is injective. The preceding consequence applies to the additive group of the quotient, so every summand vanishes. As $R$ is bijective, the differences $R(w)-R(0)$ for **all** words $w$ cover $F^J$. Thus $Q=0$, $W=F^J$, and the nonempty affine span is the whole space.

## 5. Exact dimension over the prime field

For $G=(\mathbb F_p,+)$ an additive $A$ is $\mathbb F_p$-linear by repeated addition. The check correspondence is linear over $\mathbb F_p$. Its parameter space is the kernel of

$$
\operatorname{Hom}_{\mathbb F_p}(X,\mathbb F_p)\longrightarrow\mathbb F_p^m,
\qquad A\longmapsto(A(e_i))_i.
$$

This map is onto. Extend $1$ to a basis of $F$ over $\mathbb F_p$ and take the coefficient functional $\lambda$ at $1$. Given $(c_i)_i$, use $A(x)=\sum_i c_i\lambda(x_i)$. The domain has dimension $ms$, so the kernel has dimension $ms-m=m(s-1)$. This gives no nonzero normalized checks for prime $q$ and a positive dimension for proper extensions. The latter checks are compatible with full affine rank by Section 4. $\square$

## Boundary and scope

Corollary 1 also includes $q=3$. Its rank conclusion under equivalence is immediate because the six maps $b\mapsto ab+c$, $a\ne0$, exhaust all permutations of $\mathbb F_3$. For a direct verification of the starting rank, the plain columns span $X\oplus0$ as above and $L_i(0)$ supplies each missing vertical direction. Thus $S$ is onto. The set $V$ spans $X\oplus Y$ since it contains $(0,2e_i)$ and $(e_i,e_i)$ for each $i$. As $C=S^{-1}(V)$ contains $\ker S$ and maps onto $V$, it spans $F^J$ and contains zero. Every ternary equivalence is affine and preserves this rank. This observation is separate from the $q\ge4$ check classification and formal theorem.

[Remark 1, p. 2](https://arxiv.org/pdf/2207.00105v2#page=2) also mentions other switching constructions. The argument uses the specific tiles of Theorem 1. See the [two-block proof](THEOREM2.md) for the distinct tiling of Theorem 2. Numerical parameters alone do not give this argument.
