# A sharp bound on translation kernels for rank loss in conic perfect codes

**Abstract.** Let $C$ be a scalar-closed $1$-perfect code of full affine rank over $\mathbb F_q$, of length $n=N_m=(q^m-1)/(q-1)$. For $1\le r\le m$, suppose that a permutation of coordinates and independent permutations of the alphabet give an image of affine rank at most $n-r$. We prove that the translation kernel of $C$ has dimension at most $N_{m-r}-(m-r)$ when $q^{m-1}\ge 3$. For every $q>4$, $m\ge 2$ and $1\le r\le m$, we construct a code attaining the bound together with a relabeling of rank exactly $n-r$. The key step is local. Each coordinate used by an affine equation on the image must vanish on every translation symmetry of the original code. A count of these coordinates leaves just $N_{m-r}$ positions in which the kernel can be supported.

## 1. The extremal problem

Write $F=\mathbb F_q$ and $N_a=1+q+\cdots+q^{a-1}$ for $a\ge 1$, with $N_0=0$. A code $C\subseteq F^J$, $|J|=n$, is **$1$-perfect** if every word lies within Hamming distance one of a unique codeword. It is **conic** if $ac\in C$ for every $c\in C$ and $a\in F$. A perfect code is nonempty, so applying the scalar zero to any word in a conic perfect code gives $0\in C$. Its **translation kernel** is
$$
K(C)=\{h\in F^J:C+h=C\}.
$$
Its elements are the periods of $C$. Composing translations and taking their inverses shows that $K(C)$ is an additive subgroup. For $a\ne 0$, conicity gives $aC=C$ by applying both $a$ and $a^{-1}$. Multiplying $C+h=C$ by $a$ proves $ah\in K(C)$. Thus $K(C)$ is an $F$-subspace and translating zero gives $K(C)\subseteq C$. In general the group of periods of a code need only be linear over the prime field. Conicity identifies it here with the largest $F$-subspace of periods.

The **rank** $\rho(D)$ of a nonempty code $D$ is the dimension over $F$ of its affine span, equivalently the dimension of the span of all $u-v$ with $u,v\in D$. Its **defect** is $n-\rho(D)$. A **relabeling** $g$ is given by a permutation $\sigma$ of $J$ and arbitrary permutations $\pi_i$ of $F$ via
$$
(gx)_{\sigma(i)}=\pi_i(x_i).
$$
It preserves Hamming distances. Even if $0\in C$, the image $gC$ may omit zero, so affine rank matters. We measure the kernel on $C$ throughout.

For positive length the Hamming parameters follow from perfectness. The balls give
$$
|C|\bigl(1+n(q-1)\bigr)=q^n.
$$
Writing $q=p^e$ for a prime $p$, we have $1+n(q-1)=p^b$ for some $b>0$. If $b=em+u$ with $0\le u<e$, then $p^e-1$ divides $p^u-1$ by reduction modulo $p^e-1$. Hence $u=0$, giving
$$
n=N_m,\qquad |C|=q^{n-m}.
$$
Length one forces a singleton, so a full-rank perfect code of positive length has $m\ge 2$. Every relabeled code has affine rank at least $n-m$, since an affine space of dimension $a$ contains $q^a$ points. Consequently every defect is at most $m$.

**Theorem 1 (kernel bound and attainment).** Let $m\ge 2$, $n=N_m$, $1\le r\le m$ and $s=m-r$.

1. Suppose $q^{m-1}\ge 3$ and $C\subseteq F^n$ is conic, $1$-perfect and of rank $n$. If some relabeling $g$ satisfies $\rho(gC)\le n-r$, then
   $$
   \dim_F K(C)\le N_s-s.
   $$
2. For $q>4$ there exist a conic $1$-perfect code $C\subseteq F^n$ of rank $n$ and a relabeling $g$ with
   $$
   \rho(gC)=n-r,\qquad \dim_F K(C)=N_s-s.
   $$

Thus for $q>4$ the largest original kernel dimension is the same whether one asks for a relabeling witnessing defect **at least** $r$ or **exactly** $r$. The examples may depend on $r$. The specified relabeling need not exhaust the possible drop. For $s=1$ the example has another relabeling with defect $r+1$.

### Context

In [Remark 1 of *Projective tilings and full-rank perfect codes*](https://arxiv.org/pdf/2207.00105v2), D. S. Krotov asks about lowering rank for particular switching and tiling constructions. Theorem 1 concerns a class defined by scalar closure and full rank. Applying the bound to a given family requires checking these hypotheses and the size or support of its kernel. Section 4 gives the application to both choices of the column tile in Krotov's Theorem 2. Section 5 constructs the witnesses to sharpness directly. The [switching arguments](SWITCHING.md) treat the Schönheim and Phelps–Villanueva families separately.

Over $\mathbb F_5$, [O. H. Fraser and B. Gordon, p. 116](https://doi.org/10.1017/S0017089500003803) already obtained a full-rank code by permuting letters of a length-six Hamming code. [K. T. Phelps and M. Villanueva](https://www.academia.edu/74107887/Ranks_of_q_ary_1_perfect_codes) studied the rank spectrum using translations and monomial maps as their equivalences. [K. T. Phelps, J. Rifà and M. Villanueva](https://link.springer.com/article/10.1007/s10623-004-3989-x) studied relations between rank and kernel dimension over the field and its prime subfield. Our two quantities refer to different labelings of the same code. The argument below relates linear equations on the image to translations in the original coordinates.

## 2. One equation on the image

Fix a conic $1$-perfect code $C\subseteq F^J$ of full rank, where $|J|=N_m$, $m\ge 2$. Let $g$ be any relabeling, put $D=gC$ and let $\varphi:F^J\to F$ be a nonzero linear functional constant on $D$. Write $e_i$ for the coordinate units. Pull the coefficients back to the original coordinate order by setting
$$
a_i=\varphi(e_{\sigma(i)}),\qquad I=\{i:a_i\ne 0\}.
$$
The set $I$ is nonempty. Subtract $\varphi(g0)$ from $\varphi(gx)$ for $x\in C$. With $f_i(u)=a_i(\pi_i(u)-\pi_i(0))$ for $i\in I$, we obtain
$$
T(x):=\sum_{i\in I}f_i(x_i)=0\qquad(x\in C). \tag{1}
$$
Each $f_i$ is a permutation of $F$ fixing zero. We call (1) a check and $I$ its support.

**Lemma 2 (projection and weight).** The projection of $C$ to $I$ is the whole solution set of (1) in $F^I$, and $|I|=q^{m-1}$.

**Proof.** Extend any solution on $I$ to an arbitrary ambient word. Its unique covering codeword cannot differ in a coordinate of $I$, since changing exactly one checked letter changes the sum by injectivity. It therefore realizes the prescribed solution.

For a fixed $i\in I$, arbitrary letters at the other $n-1$ positions determine exactly one letter at $i$ giving $T(x)=1$. There are $q^{n-1}$ such words. They are also in bijection with $C\times I$. Given $(c,i)$, replace $c_i$ by $f_i^{-1}(f_i(c_i)+1)$. Conversely a word of value $1$ is outside $C$ and differs from its unique covering codeword in exactly one position, necessarily in $I$. The change in that summand is $1$, recovering the given replacement. Hence
$$
|C|\,|I|=q^{n-1},\qquad |I|=q^{m-1}.
$$
$\square$

The weight agrees with the constant weight of nonzero dual words of a perfect code in [A. M. Romanov, Theorem 1](https://arxiv.org/pdf/1704.02627). One can apply that result after translating $D$ by $-g0$. The direct argument also provides the projection statement needed next.

**Lemma 3 (fixed coordinates).** If $|I|\ge 3$, every $h\in K(C)$ satisfies $h_i=0$ at every $i\in I$.

**Proof.** Suppose $h_i\ne 0$ for some $i\in I$ and $h\in K(C)$. Let $Z\subseteq F^I$ be the zero set of $T$ on the checked coordinates. By Lemma 2, each tuple in $Z$ extends to a codeword. Scaling that word or adding $th$ to it shows that $Z$ is closed both under scalars and under translation by $t h|_I$ for every $t\in F$.

*An additive relation in one coordinate.* Let $g_j:F\to F$, $j\in I$, be maps fixing zero such that $\sum_{j\in I}g_j(w_j)=0$ on $Z$. Then $g_i\circ f_i^{-1}$ is additive. Indeed, take $x,y\in F$ and let $z$ satisfy $f_i(z)=f_i(x)+f_i(y)$. Choose two distinct indices $j,k\in I\setminus\{i\}$ and solve
$$
f_j(b)=-f_i(x),\qquad f_k(c)=-f_i(y).
$$
Consider the three tuples with entries at $(i,j,k)$ given by
$$
(x,b,0),\qquad (y,0,c),\qquad (z,b,c),
$$
with all other letters zero. All three tuples belong to $Z$. Adding the first two $g$-equations and subtracting the third gives $g_i(x)+g_i(y)=g_i(z)$. Since $f_i$ is onto, this tests every pair of arguments of $g_i\circ f_i^{-1}$.

*Centered translations.* Put $f=f_i$. First take $g_j(u)=f_j(\lambda u)$ for $\lambda\in F$, using closure of $Z$ under scaling. Then take $g_j(u)=f_j(u+t h_j)-f_j(t h_j)$ for $t\in F$. In the second case both sums being subtracted vanish because $w+t h|_I$ and $t h|_I$ belong to $Z$. Since $h_i\ne 0$, each $a\in F$ is $t h_i$ for $t=a/h_i$. It follows that the maps
$$
L_\lambda(u)=f\bigl(\lambda f^{-1}(u)\bigr),\qquad
B_a(u)=f\bigl(f^{-1}(u)+a\bigr)-f(a)
$$
are additive. For $u=f(x)$, additivity of $B_b$ gives
$$
\begin{aligned}
B_b(B_a(u))
 &=B_b(f(x+a))-B_b(f(a))\\
 &=f(x+a+b)-f(a+b)=B_{a+b}(u).
\end{aligned}
$$
Also $B_0$ is the identity, so the $B_a$ define an action of $(F,+)$ on $F$, with $B_{-a}$ inverse to $B_a$.

*From a common fixed point to additivity of $f$.* Every orbit size divides $q=p^e$ by the orbit-stabilizer formula. All orbits of size greater than one therefore have size divisible by $p$. The number of common fixed points is divisible by $p$ as well. Zero is fixed, so there is a fixed point $f(x)\ne 0$. For this $x\ne 0$ we have
$$
f(x+a)=f(x)+f(a)\qquad(a\in F).
$$
Applying the additive map $L_\lambda$ gives $f(\lambda x+\lambda a)=f(\lambda x)+f(\lambda a)$. Given $u\ne 0$ and arbitrary $v$, take $\lambda=u/x$ and $a=v/\lambda$. This proves additivity of $f$ for every pair $(u,v)$, including $u=0$ since $f(0)=0$.

*An ordinary linear equation.* For each $j\in I\setminus\{i\}$ take $d_j$ with $f(d_j)=-f_j(1)$. The tuple supported on $i,j$ with letters $d_j,1$ lies in $Z$. All its scalar multiples do too, giving $f_j(y)=-f(yd_j)$ for every $y$. Equation (1) on $C$ now reads
$$
0=f(x_i)-\sum_{j\in I\setminus\{i\}}f(d_jx_j)
 =f\left(x_i-\sum_{j\in I\setminus\{i\}}d_jx_j\right).
$$
By injectivity the argument vanishes. This is an $F$-linear relation on $C$ with coefficient one at $i$, contradicting full rank. The argument uses only additivity of $f$ over the prime field. $\square$

In particular, when $q^{m-1}\ge 3$, if fewer than $q^{m-1}$ coordinates vanish identically on $K(C)$, every relabeling preserves full rank. A dimension criterion follows by considering several equations together.

## 3. Several equations and the packing bound

**Proposition 4.** Keep the code and relabeling of Section 2 and suppose $q^{m-1}\ge 3$. For $r\ge 0$, let $W$ be any $r$-dimensional subspace of the linear functionals constant on $D=gC$. Let $U$ be the union of their supports in the original coordinate order. Then
$$
r\le m,\qquad |U|=q^{m-r}N_r,\qquad
h|_U=0\quad(h\in K(C)).
$$
Deleting the positions in $U$ from the words of $K(C)$ leaves a linear code of dimension $\dim_F K(C)$ and length $N_{m-r}$ whose radius-one balls are disjoint.

**Proof.** The functionals constant on $D$ form the annihilator of $\operatorname{span}_F\{u-v:u,v\in D\}$, of dimension $n-\rho(D)\le m$. Lemma 3 applies separately to each nonzero member of $W$, since Lemma 2 gives support size $q^{m-1}\ge 3$. This proves the assertion on $h$.

For $r\ge 1$, count pairs $(\varphi,i)$ with $\varphi\in W$ and $\varphi(e_{\sigma(i)})\ne 0$. Each nonzero $\varphi$ contributes $q^{m-1}$ pairs. For each $i\in U$ the evaluation $\varphi\mapsto\varphi(e_{\sigma(i)})$ is a nonzero linear map $W\to F$, hence onto with a kernel of size $q^{r-1}$. Thus
$$
|U|(q^r-q^{r-1})=(q^r-1)q^{m-1},\qquad
|U|=q^{m-r}N_r.
$$
This counts coefficients of linear forms before pulling their equations back through the symbol permutations. No linearity of those permutations is used. If $r=0$, $U$ is empty and the same size formula holds directly.

Write $s=m-r$. There are $N_m-q^sN_r=N_s$ remaining coordinates. Since every element of $K(C)$ is zero on $U$, puncturing there preserves dimensions and distances. If two distinct punctured kernel words had a common neighbor within distance one, extending that neighbor by zeros on $U$ would put it in two balls centered in $K(C)\subseteq C$, contradicting perfectness. $\square$

**Proof of Theorem 1(1).** If the defect of $D$ is at least $r$, its annihilator of differences contains a subspace $W$ of dimension $r$. Apply Proposition 4. Counting points in the disjoint balls of the punctured kernel gives
$$
q^{\dim_F K(C)}\bigl(1+N_s(q-1)\bigr)
=q^{\dim_F K(C)+s}\le q^{N_s}.
$$
Comparing the exponents proves the bound. $\square$

Equality means that the punctured kernel itself is a linear perfect code. This includes $s=0$, with the single word in zero coordinates, and $s=1$, with one center covering $F$. For $r=0$ the packing argument still gives $\dim_F K(C)\le n-m$, but equality would give $K(C)=C$ by cardinality, contradicting full rank. This explains the positive-defect restriction on attainment.

## 4. Application to projective tilings

Suppose every element of $F^\ell$ has a unique representation $u+v$ with $u\in U$ and $v\in V$. Assume that both tiles span $F^\ell$, both are closed under all scalars and $|U|=q^m$, where $m\ge 2$ and $q^{m-1}\ge 3$. Use one nonzero representative of each one-dimensional subspace in $U$ as a column of a map $M:F^n\to F^\ell$. There are $n=N_m$ columns. As in [Krotov, Proposition 1](https://arxiv.org/pdf/2207.00105v2), set
$$
C=\{x:Mx\in V\}.
$$
The map $M$ takes the vectors of weight at most one bijectively to $U$. Given $x$, the unique decomposition $Mx=u+v$ determines a unique such error $e$ with $Me=u$, and $x-e\in C$. Conversely each codeword within distance one yields such a decomposition, proving perfectness. Scalar closure follows from that of $V$. The map $M$ is onto since $U$ spans. The span of $C$ contains $\ker M$ because $0\in V$, and its image contains $V$ and therefore equals $F^\ell$. Thus $C$ has full rank.

Every vector of $\ker M$ preserves $C$ by translation. The $i$th coordinate vanishes identically on $\ker M$ exactly when the $i$th column is outside the span of all other columns. Indeed, a dependence with nonzero $i$th coefficient expresses that column in terms of the rest, and conversely. Such columns are called *coloops* and are linearly independent. Since $\ker M\subseteq K(C)$, any position vanishing on $K(C)$ must be one of these coloops. If there are fewer than $q^{m-1}$ of them, Lemmas 2 and 3 rule out rank loss. In particular $\ell<q^{m-1}$ suffices.

The dimension bound gives a second criterion. A positive defect would require
$$
n-\ell\le\dim_F K(C)\le N_{m-1}-(m-1)=n-q^{m-1}-(m-1).
$$
Hence $\ell<q^{m-1}+m-1$ also rules out rank loss, without needing the exact kernel of either tile.

[Krotov's Theorem 2](https://arxiv.org/pdf/2207.00105v2) supplies a full-rank projective tiling of $F^{2m}$, for $q>2$ and $m\ge 5$, with **both** tiles scalar-closed and of size $q^m$. Each tile contains zero, so full affine rank gives the required linear spans. Either tile can supply the columns. Here $q^{m-1}\ge 3^{m-1}>2m$, since $3^4>10$ and $3(2m)>2(m+1)$ for $m\ge 5$. Both resulting codes retain full affine rank under every relabeling. This application uses the large subspace $\ker M$ as well as scalar closure. The semiprojective hypothesis in Krotov's Theorem 1 alone gives no such guarantee of scalar closure for the second tile.

## 5. Attainment by inversion

Fix $q>4$, $m\ge 2$, $1\le r\le m$ and put
$$
s=m-r,\qquad k=N_r,\qquad t=N_s,\qquad V=F^s.
$$
We will specify two labelings of the same perfect code. The first has full rank and a subspace of periods of dimension $t-s$ supported in the tail. In the second, $r$ independent checks become linear.

### 5.1. Coordinates and checks

Choose linear maps
$$
Q:F^k\longrightarrow F^r,\qquad P:F^t\longrightarrow V
$$
by taking one nonzero column from each one-dimensional subspace of the respective target. In dimension $a$ the nonzero parts of these subspaces partition the $q^a-1$ nonzero vectors into sets of size $q-1$, giving $N_a$ columns. Every nonzero syndrome is a unique nonzero multiple of one column. The zero syndrome comes from just the zero vector among errors of weight at most one. Thus both maps are onto, and for either map every syndrome has a unique preimage of weight at most one. For $s=0$ we have $t=0$. The unique map $P$ between zero spaces has the same property.

Write $p_j=Qe_j$, $1\le j\le k$. The active positions are the pairs $(j,z)$ with $z\in V$. In addition there are $t$ tail positions. The length is
$$
kq^s+t=q^sN_r+N_s=N_{r+s}=n.
$$
Define the involution $\iota$ of $F$ by $\iota(0)=0$ and $\iota(a)=a^{-1}$ for $a\ne 0$. On vectors it acts entrywise. For an array $X$ on the active positions let
$$
A(X)=\sum_{j,z}X_{j,z}p_j\in F^r,\qquad
B(X)=\sum_{j,z}X_{j,z}z\in V.
$$
Our code $C$ consists of the words $(x,y)$ with active part $x$ and tail $y\in F^t$ satisfying
$$
A(\iota(x))=0,\qquad Py=\iota\bigl(B(\iota(x))\bigr). \tag{2}
$$
The zero word satisfies (2). For $a\ne 0$, $\iota(au)=a^{-1}\iota(u)$ also holds at zero. Scaling a word by $a$ therefore multiplies the first syndrome by $a^{-1}$ and both sides of the second equation by $a$. The code is conic.

Applying $\iota$ to each active letter and leaving the tail unchanged gives the image
$$
D=\{(X,y): A(X)=0,\quad Py=\iota(B(X))\}. \tag{3}
$$

**Relation to earlier constructions.** In (3), $A$ applies $Q$ to the vector of block sums. For $r<m$ the block sizes and the outer Hamming check have the form in [O. Heden and D. S. Krotov, Theorem 1](https://arxiv.org/pdf/1001.0001). The tail over each allowed $X$ is a coset of $\ker P$.

For $r=1$, there is one block and $A(X)=0$ means $\sum_z X_z=0$. In this case (3) is a syndrome-permutation concatenation of the type in [Romanov, Theorem 3](https://arxiv.org/pdf/1704.02627#page=6) for $s\ge 2$ and [I. Mogilnykh, Theorem 1](https://arxiv.org/pdf/2112.08659v1), where the latter credits M. Mollard and A. M. Romanov. To see the correspondence, put
$$
C_a=\{y:Py=a\},\qquad
D_b=\{X:\textstyle\sum_z X_z=0,\ B(X)=-b\}.
$$
Then $D_b=D_0+e_0-e_b$, since the indicated difference has sum zero and moment $-b$. In tail-first order (3) is precisely
$$
\bigcup_{a\in V} C_a\times D_{\tau(a)},\qquad \tau(a)=-\iota(a).
$$
[Mogilnykh's Theorem 3](https://arxiv.org/pdf/2112.08659v1) gives a rank formula in that labeling. The permutation $\tau$ pairs syndrome classes. The additional relabeling from (3) to (2) acts separately on individual alphabet symbols. We prove the ranks in both labelings below for general $r$.

### 5.2. Unique decoding

Let $(x,y)$ be arbitrary and put $X=\iota(x)$. Since inversion is a bijection, one active letter changes precisely when its transformed letter changes, at the same position.

If $A(X)=0$, any genuine active change adds $\delta p_j$ to $A(X)$ for some $\delta\ne 0$. This is nonzero since $p_j\ne 0$. Thus the active part must stay fixed. The correction adds an error of weight at most one to the tail. Its $P$-syndrome must be $\iota(B(X))-Py$, which determines the error uniquely, including the possibility of no change.

If $A(X)\ne 0$, only an active change can give a codeword at distance at most one. There is exactly one block $j$ and one $\delta\ne 0$ such that $\delta p_j=-A(X)$. Changing $X_{j,z}$ by $\delta$ adds $\delta z$ to $B(X)$ and leaves the tail fixed. The second equation is equivalent, by involutivity, to
$$
B(X)+\delta z=\iota(Py).
$$
Consequently the unique possible label is $z=\delta^{-1}(\iota(Py)-B(X))$, which belongs to the label set $V$. Replacing $x_{j,z}$ by $\iota(X_{j,z}+\delta)$ makes both checks hold and genuinely changes this one letter. This includes $s=0$, when there is just the label zero. Both cases give existence and uniqueness, proving perfectness.

### 5.3. Full rank with a nonempty tail

Suppose $s\ge 1$. Since $0\in C$, it suffices to show that a linear functional vanishing on $C$ is zero. Fix any block $j$ and set the other active blocks to zero. Writing $x_z=x_{j,z}$ and using $p_j\ne 0$, the restricted code consists of exactly the solutions to
$$
\sum_{z\in V}\iota(x_z)=0,\qquad
Py=\iota\left(\sum_{z\in V}\iota(x_z)z\right). \tag{4}
$$
Write the restriction of the functional as $\sum_z b_zx_z+\ell(y)$. Taking all active letters zero shows that $\ell$ vanishes on $\ker P$. Since $P$ is onto, $\ell=L\circ P$ for a linear $L:V\to F$. Indeed $L(v)=\ell(y)$ for any $y$ with $Py=v$ is well defined because two choices differ by a vector in $\ker P$.

For distinct $u,v\in V$ put the letters $1,-1$ at $u,v$, with all others zero. Their inverse sum is zero, and any tail with $Py=\iota(u-v)$ gives a solution by (4). Hence
$$
b_u-b_v=-L(\iota(u-v)).
$$
The identity holds for $u=v$ as well, with both sides zero. Write $G(w)=L(\iota(w))$. For arbitrary $u,v\in V$, telescoping
$$
b_{u+v}-b_0=(b_{u+v}-b_v)+(b_v-b_0)
$$
gives $G(u+v)=G(u)+G(v)$.

Choose $a\in F\setminus\{0,-1\}$ such that $a^2+a+1\ne 0$. There are $q-2>2$ choices before excluding the at most two roots. Thus
$$
\gamma=1+\iota(a)-\iota(1+a)
=\frac{a^2+a+1}{a(1+a)}\ne 0.
$$
For each standard basis vector $e$ of $V$, the identity $G(e)+G(ae)=G((1+a)e)$ gives $\gamma L(e)=0$. Therefore $L=0$, and the pair identities show that all $b_z$ equal a constant $b$.

Choose three distinct labels, possible since $|V|=q^s\ge 5$. Put the letters $1,\iota(a),-\iota(1+a)$ there and zeros elsewhere. Their inverse sum is $1+a-(1+a)=0$, while their ordinary sum is $\gamma$. A suitable tail exists by surjectivity of $P$. The vanishing functional gives $b\gamma=0$, hence $b=0$. This proves that the coefficients on block $j$ and on the entire tail vanish. There is at least one block since $r\ge 1$, and varying $j$ proves full rank.

### 5.4. Full rank with an empty tail

Now $s=0$ and $r=m\ge 2$. Each block has one letter, and (2) becomes
$$
\sum_w \iota(x_w)w=0
$$
with $w$ ranging over the chosen projective representatives in $F^r$. Suppose $\sum_w b_w x_w=0$ on this code. For a nonzero scalar $c$ the replacement $w\mapsto cw$, $x_w\mapsto cx_w$, $b_w\mapsto b_w/c$ preserves the equation and the functional value, because $\iota(cx_w)cw=\iota(x_w)w$. In particular it preserves whether the coefficient vanishes.

Fix any column $w_2$ and choose a column $w_1$ independent of it. On the projective line they span use representatives
$$
w_1,\qquad w_2,\qquad w_1+u w_2\quad(u\in F^\times),
$$
rescaling the other columns on this line as above. Denote their respective coefficients by $\beta_1,\beta_2,b(u)$. The relation
$$
(w_1+u w_2)-w_1-u w_2=0
$$
supplies a codeword with inverse letters $1,-1,-u$ on the three indicated columns and zero elsewhere. Its ordinary letters yield $b(u)=\beta_1+\beta_2/u$. For distinct nonzero $u,v$ the relation
$$
(w_1+u w_2)-(w_1+v w_2)-(u-v)w_2=0
$$
likewise gives $b(u)-b(v)=\beta_2/(u-v)$. Comparing these equations gives
$$
\beta_2\left(\frac1u-\frac1v-\frac1{u-v}\right)=0.
$$
Multiplication by $-uv(u-v)$ yields $\beta_2(u^2-uv+v^2)=0$. Set $v=1$ and choose $u\notin\{0,1\}$ avoiding the at most two roots of $u^2-u+1$. Such a choice exists because $q-2>2$. Thus $\beta_2=0$. The initial column was arbitrary, so the functional is zero. Both full-rank arguments apply in characteristics two and three as well.

### 5.5. Exact defect after relabeling

It remains to compute the rank of (3). The active projection of $D$ is $\ker A$ because each $X\in\ker A$ admits a tail by surjectivity of $P$. The tail projection is all of $F^t$. Indeed, in any fixed block $j$ and for every $z\in V$, the difference of active unit vectors
$$
X=e_{j,z}-e_{j,0}
$$
satisfies $A(X)=0$ and $B(X)=z$, including $z=0$ when the difference is zero. For a given tail $y$ take $z=\iota(Py)$.

To separate the two projections in the span, choose $\lambda\in F^\times$ with $\lambda^2\ne 1$. This is possible since $q>4$. Whenever $(X,y)\in D$, also $(\lambda X,\lambda^{-1}y)\in D$ by (3). Subtracting $\lambda$ times the first word from the second gives
$$
(0,(\lambda^{-1}-\lambda)y).
$$
The scalar is nonzero, so $(0,y)$ and then $(X,0)$ lie in the span. The projection statements now give
$$
\operatorname{span}_F D=\ker A\times F^t.
$$
The map $A$ is onto $F^r$ because its columns at $(j,0)$ are those of $Q$. Since $D$ contains zero, its affine rank is therefore $n-r$. This computation includes $t=0$.

### 5.6. The original kernel

Equation (2) shows that every $(0,h)$ with $Ph=0$ is a period of $C$. These vectors form a subspace of dimension $t-s$ by surjectivity of $P$. We have proved that $C$ is conic, perfect and of full rank, with a relabeling of defect $r$. Since $q^{m-1}\ge 3$, Theorem 1(1) bounds its kernel dimension by $N_s-s=t-s$. The inclusion and equality of dimensions give
$$
K(C)=\{0\}\times\ker P.
$$
This completes the proof of Theorem 1(2). $\square$

The support description can also be seen directly. For each active position $(j,z)$ choose a linear functional on $F^r$ nonzero on $p_j$ and compose it with $A$. The resulting linear functional vanishes on $D$ and has a nonzero coefficient at that position. Precisely $N_{r-1}$ projective points are annihilated, since the functional has an $(r-1)$-dimensional kernel. When $r=1$ this list is empty. The support therefore has size $q^s(N_r-N_{r-1})=q^{m-1}$. Pulling back through the active inversions and applying Lemma 3 forces every original period to vanish on each active position. A period $(0,h)$ must take zero to a word of (2), requiring $Ph=0$.

## 6. Endpoints and scope

For $r=1$, Theorem 1 gives the sharp threshold $N_{m-1}-(m-1)=n-q^{m-1}-m+1$ for $q>4$. The examples show why conicity alone cannot ensure rank preservation. The two largest positive defects both have kernel bound zero, but their exhibited relabelings differ.

* If $s=0$, active inversion gives exactly the linear Hamming code $\ker Q$ of defect $m$.
* If $s=1$, then $t=1$ and $Py=cy$ for some nonzero $c\in F$. Active inversion gives defect $r=m-1$. Now permute the sole tail letter by $Y=\iota(cy)$. Equation (3) becomes $A(X)=0$, $Y=B(X)$. This linear graph has dimension $\dim\ker A=(n-1)-r$ and hence defect $r+1=m$. Its parity columns are $(p_j,z)$ and $(0,-1)$, one representative of every projective point of $F^{r+1}$. Indeed, a vector with nonzero first block can be uniquely scaled to make that block one of the $p_j$, and all nonzero vectors with first block zero span the remaining point.

Thus the witnessed defect in Theorem 1 need not be the largest obtainable from that example. The theorem optimizes the original kernel dimension subject to the existence of the stated image.

The bound applies at $q=4$, whereas the attainment proof uses $q>4$. In $\mathbb F_4$ extended inversion is the squaring map, which is additive. The nonzero scalar $\gamma$ used in Section 5.3 cannot be obtained there. For $q=2,3$ every permutation of the alphabet is affine over $F$ because the $q(q-1)$ distinct maps $x\mapsto ax+b$ with $a\ne 0$ already number $q!$. Relabelings then preserve affine rank automatically.

## Lean correspondence

The formal statements use the namespace `RankKernel`. They use $d=m-1$ in the general bound and $m=r+s$ in the existence theorem.

* [RankCore.lean](../../lean/RankCore.lean) defines `Perfect`, `Conic`, `Shift` and `relabel`. [RankRigidity.lean](../../lean/RankRigidity.lean) contains `shift_iff`, `avoids_shifts` and `kernel_rigidity` for the one-equation obstruction.
* [RankDefect.lean](../../lean/RankDefect.lean) treats a space of checks and gives `rank_defect_bound` for the actual affine defect. [RankBallBound.lean](../../lean/RankBallBound.lean) supplies the packing inequality.
* [RankSyndrome.lean](../../lean/RankSyndrome.lean) constructs the syndrome maps. [RankMultiDefs.lean](../../lean/RankMultiDefs.lean) defines the code, [RankMultiPerfect.lean](../../lean/RankMultiPerfect.lean) proves perfectness, and [RankMultiExact.lean](../../lean/RankMultiExact.lean) computes the rank after relabeling.
* [RankTradeoff.lean](../../lean/RankTradeoff.lean) combines the two full-rank cases and the dimension bounds in `tradeoff`. The sharp maximum in Theorem 1 follows by combining this existence statement with the upper bound.
