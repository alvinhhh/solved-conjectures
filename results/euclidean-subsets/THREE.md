# Exact zero-sum subset selection in dimension three

Let $F$ range over finite indexed zero-sum families of length at least $k$ in the closed Euclidean unit ball of $\mathbb R^3$. Vectors may repeat. Let $M_k(F)$ be the minimum squared norm of the sum of $k$ distinct indices and put $T(k)^2=\sup_F M_k(F)$.

[Pinasco, Corollary 4.1](https://arxiv.org/pdf/2611.39059v1#page=8) gives $T(1)^2=1$ and $T(2)^2=4/3$. [Part I](#part-i) gives the values for $k\ge4$ and [Part II](#part-ii) proves $T(3)^2=1$. Together these determine the value for every positive integer $k$. Each supremum is attained. We address only the values here. The [general theorem](PROOF.md) classifies maximizers for sufficiently large $k$ in each fixed dimension.

## Part I

**Theorem.** For every $k\ge4$ one has

$$
T(k)^2=B=\frac43(1-\gamma^2),\qquad
\gamma=\begin{cases}
2/\sqrt{3k^2+4},&k\equiv0\pmod4,\\
1/(k+1),&k\equiv1\pmod4,\\
0,&k\equiv2\pmod4,\\
1/(k-1),&k\equiv3\pmod4.
\end{cases}
\tag{1}
$$

The central case $k\equiv2\pmod4$ follows from [Pinasco, Corollary 5.1](https://arxiv.org/pdf/2611.39059v1#page=9). For the lower bound in all cases use the construction in [§1 of the general proof](PROOF.md#1-equalizing-the-sums-of-a-prescribed-type) directly. Set $p=4$, $q=2$, and choose balanced nonnegative integers $b_i$ of sum $k-2$. The multiplicities are $2b_i+1$ and sum to $2k$. Write $d_i=k-2b_i-1$ and $H=2k\sum_i1/d_i$. For $\ell\ge1$ the four possibilities are

$$
\begin{array}{c|c|c}
k & (d_1,d_2,d_3,d_4)\ \text{up to permutation} & H\\ \hline
4\ell & (2\ell-1,2\ell-1,2\ell+1,2\ell+1) & 64\ell^2/(4\ell^2-1)\\
4\ell+1 & (2\ell,2\ell,2\ell,2\ell+2) & 16+3/[\ell(\ell+1)]\\
4\ell+2 & (2\ell+1,2\ell+1,2\ell+1,2\ell+1) & 16\\
4\ell+3 & (2\ell,2\ell+2,2\ell+2,2\ell+2) & 16+3/[\ell(\ell+1)].
\end{array}
$$

Thus all $d_i>0$, and (3) of the general proof gives the minimum $H/(H-4)=B$, attained by adding one to two different entries of $b$. This uses no eventual threshold. At $k=3$ a balanced choice would give a zero $d_i$, so Part II uses another argument.

We prove the upper bound by contradiction. Assume $M_k(F)>B$ for one of the three noncentral cases. Throughout,

$$
B\ge16/13,\quad 0<\gamma\le1/\sqrt{13}.
$$

### 1. A set of $k+2$ members and its tetrahedra

Use the affine reduction of Ambrus, Bárány and Grinberg and the rounding inequality of Tinarrage in the form of [Pinasco, Lemma 2.1 and Theorem 3.1](https://arxiv.org/abs/2611.39059v1), as recalled in [§2 of the general proof](PROOF.md). An integral solution gives a zero sum, and one fractional entry is impossible. With two to four fractional entries the rounding bound exceeds one only for four entries of sum two. Since $B>1$, this is the only possibility. Keep the $k-2$ selected members and the four fractional members. In the rest of Part I use $m=k+2$ for the size of this collection, with indexed members $v_j$ and total $2c$. If $J$ indexes the fractional coefficients $\lambda_i$, then $2c=\sum_{i\in J}(1-\lambda_i)v_i$. Thus $c$ is a convex combination of four members with all weights strictly between $0$ and $1/2$. All pairs of distinct indices satisfy

$$
\|v_i+v_j-2c\|^2>B.
\tag{2}
$$

Indeed their complements in the collection are $k$-sets of the original family.

Every convex representation of $c$ using the collection has every weight below $1/2$. Otherwise interpolate with the given representation to get weight exactly $1/2$ at some $i$. Then $2c-v_i$ is a convex combination of the other members, so some other member is within distance one of $2c-v_i$ by averaging the squared distance from the mean. This contradicts (2). No representation can use three or fewer members, by rounding with coefficients twice its weights and sum two, which gives a pair with squared error at most one. Thus every representation on four members has positive weights. An affine dependence would allow us to perturb these weights until one vanished, so the four members are affinely independent.

Fix such a tetrahedron, temporarily indexed $1,2,3,4$. Write $c=\sum t_i v_i$ and define

$$
y_i=v_i-c,\qquad r_i=\|y_i\|^2,\quad
s_i=1-\|v_i\|^2,\quad a_{ij}=\|y_i+y_j\|^2-B\quad(i\ne j).
$$

The average of $v_j$ over $j\ne i$ with probabilities $t_j/(1-t_i)$ is $w=(c-t_i v_i)/(1-t_i)$. The conditional variance is at most $1-\|w\|^2$, and $v_i+w-2c=(1-2t_i)(v_i-w)$. Thus averaging (2) gives

$$
B<1-\|w\|^2+(1-2t_i)^2\|v_i-w\|^2
\le \frac1{1-(1-2t_i)^2}.
\tag{3}
$$

The last inequality uses $\|v_i-w\|\le1+\|w\|$ and maximizes $1-u^2+(1-2t_i)^2(1+u)^2$ over real $u$. Apply this also to $t'_i=1/2-t_i$ and $c'=\sum t'_i v_i$. Indeed, $2c^\prime=\sum_i v_i-2c$, so each error vector is the negative of the complementary pair error. Consequently

$$
\frac{\sqrt3}8\le\frac12\sqrt{1-1/B}< t_i <\frac12-\frac12\sqrt{1-1/B},
\qquad |t_i-1/4|<0.0335.
\tag{4}
$$

### 2. Four groups

Starting with a tetrahedron representing $c$, every other member $v$ can replace one vertex so that the result still represents $c$. In fact write $v=\sum\alpha_i v_i$, $\sum\alpha_i=1$. Increase its weight to $\tau=\min_{\alpha_i>0}t_i/\alpha_i$, the first time one of $t_i-\tau\alpha_i$ vanishes. The minimum exists since $\sum_i\alpha_i=1$. Two cannot vanish together by the preceding support bound. If label $j$ is replaced, the new weight $\tau$ and the other three new weights again satisfy (4). Thus

$$
0.76<\alpha_j<1.32,\qquad |\alpha_i|<0.31\quad(i\ne j).
\tag{5}
$$

Indeed $\sqrt3/8>433/2000$, so the weights lie between $433/2000$ and $567/2000$. The ratio $\alpha_j=t_j/\tau$ lies between $433/567$ and $567/433$, and dividing the other weight changes by $\tau$ gives $|\alpha_i|<134/433$. Assign each member to the corresponding label, with the four original members assigned their own labels.

This assignment is invariant under the allowed replacements. Indeed, if $v$ replaces label $j$, coordinates $\beta$ of another member become $\beta'_j=\beta_j/\alpha_j$ and $\beta'_i=\beta_i-\beta'_j\alpha_i$ otherwise. For a member of label $j$, $\beta'_j>0.76/1.32>0.31$, so (5) forces the same label. For a member of label $i\ne j$, $|\beta'_j|<0.31/0.76<0.41$ and every coordinate other than $i,j$ has absolute value below $0.31+0.41\cdot0.31<0.76$. Again (5) forces its old label. This also applies to the previous basis members. Performing replacements successively shows that **every transversal** (one index from each group) **represents** $c$.

### 3. Controlling the variation in the groups

Fix any such transversal, with notation as in §1. Put

$$
u=\|c\|,\quad E=\gamma^2-u^2,\quad A=\sum_i t_i r_i=1-u^2-\sum_i t_i s_i,
\quad \delta_i=t_i-1/4,\quad T=\sum_i y_i.
$$

Since $\sum t_i y_i=0$, we have $\sum_{j\ne i}t_j\|y_i+y_j\|^2=A+(1-4t_i)r_i$, whence

$$
\delta_i(4r_i-B)=A-3B/4-\sum_{j\ne i}t_j a_{ij}.
\tag{6}
$$

Since $y_i=(1-t_i)(v_i-w)$ for the conditional mean $w$ of §1, if $\delta_i\ge0$ then (3) gives $r_i>(B-1)((1-t_i)/(1-2t_i))^2\ge9(B-1)/4$. Hence $4r_i-B>8B-9\ge11/13$. At least one $\delta_i$ is nonnegative, so (6) gives $A-3B/4=E-\sum_i t_i s_i>0$. Using $t_i>1/5$ and applying (6) to each nonnegative deviation gives

$$
E>\sum_i t_i s_i\ge0,\qquad 0\le s_i<5E,\qquad \delta_i\le13E/11.
\tag{7}
$$

In particular $u<\gamma$.

We claim the stronger estimate

$$
\|T\|^2<5E.
\tag{8}
$$

To prove it use $T=-4\sum_i\delta_i y_i$, $\sum_i\delta_i=0$ and (6). Expanding the square, then multiplying (6) by $\delta_i$ and summing, gives

$$
\begin{aligned}
2\left\|\sum_i\delta_i y_i\right\|^2
&=\sum_i\delta_i^2(4r_i-B)+2\sum_{i<j}\delta_i\delta_j a_{ij}\\
&=-\tfrac14\sum_{i<j}(\delta_i+\delta_j)a_{ij}.
\end{aligned}
$$

The coefficient on each edge in the last line is $2\delta_i\delta_j-\delta_i t_j-\delta_j t_i=-(\delta_i+\delta_j)/4$. For complementary indices $m,h$, $-(\delta_i+\delta_j)=\delta_m+\delta_h\le26E/11$. Also $\|T\|\le4\sum|\delta_i|<0.54$ by (4), using $\sum\delta_i y_i=\sum\delta_i v_i$. Thus

$$
\begin{aligned}
\sum_{i<j}a_{ij}
&=2\sum r_i+\|T\|^2-6B
=8E-2\sum s_i-4\langle c,T\rangle+\|T\|^2\\
&=8\gamma^2+\tfrac32\|T\|^2-2\sum_i s_i-\tfrac12\|4c+T\|^2
<8/13+\tfrac32(0.54)^2.
\end{aligned}
$$

The preceding identity for the weighted sum gives $\|T\|^2\le(52E/11)\sum_{i<j}a_{ij}$. This proves (8), since $(52/11)(8/13+3(0.54)^2/2)<5$.

Write $N_i,W_i,V_i$ for the size, mean and mean squared distance to the mean in group $i$. Set $P_i=W_i-c$, $T_0=\sum_i P_i$. Choosing a transversal independently and uniformly in each group gives

$$
\|T_0\|^2+\sum_i V_i<5E,\qquad
\sum_i N_i W_i=2c,\qquad \sum_i N_i P_i=-kc.
\tag{9}
$$

### 4. Upper bounds on group sizes

Let $N_0=m/4+\alpha$ be a positive integer. If some group has size $N\ge N_0$, mean $W$, variance $V$ and average norm deficit $s=\mathbb E(1-\|v\|^2)$, then

$$
0\le m\gamma^2-\alpha(4-B)+(4\alpha-N_0)s
+|2k-8\alpha|u+(3k-2-4\alpha)u^2+2N_0 V
\tag{10}
$$

where the absolute value also covers $k=4$. For $v$ uniform in the group and $v_j$ running over the whole collection including $v$, the expected sum of $\|v+v_j-2c\|^2-B$ is

$$
m(2-B)-ms-\sum_{j=1}^m(1-\|v_j\|^2)
-4(m-1)\langle c,W\rangle+4k u^2.
$$

The contribution of the group itself, computed using two independent draws with replacement, is

$$
N\big[4(1-s-2\langle c,W\rangle+u^2)-B-2V\big].
$$

All terms are positive, even on the diagonal. Indeed (3) and (4) give $r_i>(B-1)(4/3)^2>B/4$ for every member using any transversal through it. Hence we may lower bound the group's contribution by replacing $N$ by $N_0$. Subtract this lower bound and use $\sum_j(1-\|v_j\|^2)\ge N_0s$. The coefficient of $\langle c,W\rangle$ is $8\alpha-2k$, so $|\langle c,W\rangle|\le u$ gives (10).

First take $k\equiv3\pmod4$, so $k\ge7$. Some group has $N\ge N_0=(k+5)/4$, i.e. $\alpha=3/4$. Then $4\alpha-N_0\le0$. The expression on the right in (10) at $s=V=0$, $u=\gamma=1/(k-1)$ is zero. Since $\gamma-u=E/(\gamma+u)\ge E/(2\gamma)$ and $V<5E$, its actual value is at most

$$
\left[-(3k-5)-(k-3)(k-1)+\frac52(k+5)\right]E<0
$$

since the coefficient is $-10-\tfrac{21}{2}(k-7)-(k-7)^2$. This is a contradiction.

Next take $k=4\ell+1\ge5$ or $k=4\ell\ge8$. We show that every group has size at most $\ell+1$. Otherwise use $N_0=\ell+2$ in (10), with $\alpha=5/4$ or $3/2$ respectively. In both cases $4\alpha-N_0\le2$, $k\gamma\le 2/\sqrt3<1.16$, and $\gamma\le1/6$. Here $2k-8\alpha\ge0$, with equality at $k=5$. First bound $(4\alpha-N_0)s\le2s$. Then use $s,V<5E\le5\gamma^2$ and $u\le\gamma$ in (10). The coefficient of $\gamma^2$ is at most $6.5k+15+6\alpha\le6.5k+25$, giving

$$
\begin{aligned}
10/3\le\alpha(4-B)
&\le 2k\gamma-10\gamma+(6.5k+25)\gamma^2\\
&\le 2.32-2.46\gamma+25\gamma^2<10/3.
\end{aligned}
$$

The last quadratic is convex and takes values $58/25$ and $586/225$ at $0$ and $1/6$, respectively. This contradiction proves the group size bound. For $k=4$, $m=6$ and the four nonempty groups have size at most three. We must separately exclude size three in that case.

### 5. The remaining count patterns

If $k=4\ell+1$, then $m=4\ell+3$, so there is one group of size $\ell$ and three of size $\ell+1$. If $k=4\ell\ge8$, then $m=4\ell+2$, so the sizes are either $\ell-1,\ell+1,\ell+1,\ell+1$ or $\ell,\ell,\ell+1,\ell+1$. At $k=4$ they are $1,1,2,2$ or $1,1,1,3$.

**Three equal larger groups.** Write the smaller size as $\ell+1-d$ with $d=1$ for $k=4\ell+1$ and $d=2$ for $k=4\ell$. Denote its mean by $W$. Choose one member independently and uniformly from each of the larger groups, with sum $S$. For these three members,

$$
\sum_{i<j}\|v_i+v_j-2c\|^2
=\sum_i\|v_i\|^2+\|S-4c\|^2-4u^2.
$$

Put $h=4\ell+2$. Since $\mathbb E S=(2c-(\ell+1-d)W)/(\ell+1)$, (9) gives

$$
3B<3-4u^2+X^2+5E,\qquad X=\frac{\ell+1-d+hu}{\ell+1}.
$$

Here $\operatorname{Var}(S)$, the mean squared deviation of $S$, is at most $\sum_i V_i<5E$. We have $h\gamma\le d$, with equality for $d=1$ and $h^2<4(12\ell^2+1)$ for $d=2$. Hence $0\le X\le1$. Also $h/(2\gamma(\ell+1))\ge9$. For $d=1$ this last bound is $(4\ell+2)^2/(2(\ell+1))\ge9$ for $\ell\ge1$. For $d=2$, $\ell\ge2$, $\gamma\le1/7$, and $(4\ell+2)/(\ell+1)\ge10/3$. Thus

$$
1-X^2\ge1-X\ge\frac{h(\gamma-u)}{\ell+1}\ge9 E,
$$

contradicting $3B=4-4\gamma^2$.

**Two groups of each size.** Let $k=4\ell$ with $\ell\ge1$, and let $P_+$ and $V_+$ be the sums of $P_i$ and $V_i$, respectively, over the two groups of size $\ell+1$. By (9), $\ell T_0+P_+=-kc$, so $P_+=-\ell(4c+T_0)$. For each transversal put $D=\sum_{i<j}a_{ij}>0$. The quadratic identity in §3 and the bound on complementary deviations give

$$
\|T\|^2=-2\sum_{i<j}(\delta_i+\delta_j)a_{ij}
\le\frac{52E}{11}D\le\frac4{11}D,
$$

since $E\le\gamma^2\le1/13$. Using the exact expansion of $D$ in §3, we obtain

$$
16\gamma^2-\|4c+T\|^2
=2D+4\sum_i s_i-3\|T\|^2
\ge\frac{10}{11}D>0.
$$

Choose one member independently and uniformly from each group. Averaging (2) for the two members from the larger groups and using independence gives

$$
\begin{aligned}
B&<\|P_+\|^2+V_+\\
&\le \ell^2\left(\|4c+T_0\|^2+\sum_i V_i\right)
=\ell^2\,\mathbb E\|4c+T\|^2\\
&<16\ell^2\gamma^2=B,
\end{aligned}
$$

a contradiction. Here $V_+\le\ell^2\sum_i V_i$ even for $\ell=1$, and the last equality follows from (1) and $k=4\ell$.

**The case $k=4$ with a group of size three.** Take $\alpha=3/2$ and $N_0=3$ in (10), so $|2k-8\alpha|=4$. This gives

$$
0\le 6/13-54/13+3s+4u+4u^2+6V.
$$

By (7) and (9) the right side is bounded above by

$$
-48/13+4u+4u^2+45(1/13-u^2)
=-3/13+4u-41u^2\le-3/13+4/41<0.
$$

This final contradiction proves the theorem. $\square$

## Part II

**Theorem.** Every finite indexed zero-sum family of at least three vectors in the Euclidean unit ball in $\mathbb R^3$ has three distinct indices whose vectors sum to a vector of norm at most one. Consequently $T(3)^2=1$, with equality for the regular unit tetrahedron.

**Proof.** Suppose every triple has squared norm strictly greater than one. The affine reduction of Ambrus, Bárány and Grinberg, together with the rounding bound in [Pinasco, Lemma 2.1 and Theorem 3.1](https://arxiv.org/abs/2611.39059v1), gives five indices with vectors $v_i$, $1\le i\le5$, and a feasible point of

$$
\mathcal P=\{z\in[0,1]^5:\ \sum_i z_i=3,\ \sum_i z_i v_i=0\}
$$

having one entry equal to one and the other four fractional. Indeed the extreme point reduction has at most four fractional entries, and the only fractional size and sum with rounding bound above one are four and two. Retain exactly these four fractional entries and the single entry equal to one. The four fractional columns $(v_i,1)$ are linearly independent by extremality.

The underlying affine space of $\mathcal P$ therefore has dimension one. Its line intersects the box in a nondegenerate closed segment, since the four fractional coordinates are interior and any nonzero direction of the line must move the integral coordinate by independence of the four fractional columns. Choose the sign that moves this coordinate inward. At each endpoint exactly one coordinate is integral, and that coordinate equals one. Otherwise at most three fractional coordinates remain, or the four fractional coordinates sum to three, so rounding again yields a triple of squared norm at most one. The endpoint coordinates equal to one have distinct labels, since a common such coordinate would be constant on the line and either endpoint would need another coordinate on the boundary.

We construct a random point $Z$ on the **affine line**, possibly outside the box, with

$$
\mathbb E\|Z\|^2=9/4,\qquad
d_i=\mathbb E[Z_i(1-Z_i)]\ge0\quad(1\le i\le5).
\tag{11}
$$

First there is a deterministic point on the segment with $\|z\|^2\le9/4$. The label of the unique largest coordinate differs at the two ends. Without a tie it would be locally constant on the connected segment. Hence somewhere the largest coordinate is tied, say $z_i=z_j=t$. Put $s=v_i+v_j$. Every $l\ne i,j$ satisfies

$$
0<\|s+v_l\|^2-1\le \|s\|^2+2\langle s,v_l\rangle.
$$

Multiply by $z_l$ and sum over $l\ne i,j$. Since $\sum_{l\ne i,j}z_lv_l=-ts$ and $\sum_{l\ne i,j}z_l=3-2t>0$, we obtain $0<(3-4t)\|s\|^2$. Thus $t<3/4$ and $\|z\|^2\le3t<9/4$.

Next there is a two-point law on the line with all $d_i\ge0$ and $\mathbb E\|Z\|^2\ge9/4$. Parametrize the segment by $z(t)=a+tb$, $0\le t\le1$, with $b\ne0$. For each $b_i\ne0$ define

$$
h_i(t)=\frac{z_i(t)(1-z_i(t))}{b_i^2}.
$$

Each endpoint label has nonzero slope, and any constant coordinate stays strictly fractional. At the two endpoints the minimum of these continuous functions is uniquely zero and the minimizing labels differ. Thus some $t$ has at least two minimizing labels. Put $h=\min_{b_i\ne0}h_i(t)$ and take

$$
Z=z(t)\pm\sqrt{h}\, b
$$

with equal probabilities. Then $d_i=z_i(t)(1-z_i(t))-h b_i^2\ge0$, including the constant coordinates. At least two $d_i$ vanish and each is at most $1/4$. Hence $\mathbb E\|Z\|^2=3-\sum_i d_i\ge9/4$. The two samples may leave the box, but both affine identities hold on the whole line. If the squared moments of the deterministic and two-point laws are $q_-<9/4\le q_+$, give the latter weight $(9/4-q_-)/(q_+-q_-)\in(0,1]$. Mixing preserves $d_i\ge0$ and gives (11).

For each unordered pair $\{i,j\}$ put

$$
p_{ij}=\mathbb E\left(1-\frac23(Z_i+Z_j)\right)^2.
$$

These numbers are nonnegative regardless of the signs of the entries of $Z$. By $\sum Z_i=3$ and (11),

$$
\sum_{i<j}p_{ij}
=10-\frac43\cdot12+\frac49(3\cdot9/4+9)=1.
$$

Omit pair $\{i,j\}$ with probability $p_{ij}$, and let $Y$ indicate the three remaining indices. For each $i$ we have

$$
\sum_{j\ne i}(Z_i+Z_j)=3Z_i+3,\qquad
\sum_{j\ne i}(Z_i+Z_j)^2=Z_i^2+6Z_i+\|Z\|^2.
$$

Expanding the squares and using inclusion-exclusion gives

$$
\begin{aligned}
\mathbb E Y_i&=1-\sum_{j\ne i}p_{ij}
=\tfrac43\mathbb E Z_i-\tfrac49\mathbb E Z_i^2,\\
\mathbb E[Y_iY_j]&=\mathbb E Y_i+\mathbb E Y_j-1+p_{ij}
=\tfrac89\mathbb E[Z_i Z_j]\quad(i\ne j).
\end{aligned}
$$

Since $Y_i^2=Y_i$, the diagonal difference $\mathbb E Y_i-\tfrac89\mathbb E Z_i^2$ equals $\tfrac43d_i$. Thus

$$
\mathbb E[YY^{\mathsf T}]=\tfrac89\mathbb E[ZZ^{\mathsf T}]+\tfrac43\operatorname{diag}(d).
$$

Since $\sum Z_i v_i=0$ everywhere on the line, we conclude

$$
\mathbb E\left\|\sum_iY_i v_i\right\|^2
=\tfrac43\sum_i d_i\|v_i\|^2\le\tfrac43\sum_i d_i=1.
$$

This contradicts the assumption on all triples. The regular unit tetrahedron has total zero and each triple sum is the negative of the omitted unit vertex. It also realizes the stated values for $k=1,2$, since each squared pair sum is $2-2/3=4/3$. $\square$
