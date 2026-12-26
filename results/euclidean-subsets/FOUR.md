# Exact values and finite equality in dimension four

For a finite indexed family $F$ of $N\ge k$ vectors in the closed Euclidean unit ball of $\mathbb R^4$ with sum zero, let $M_k(F)$ be the minimum squared norm of a sum of $k$ distinct indices. Vectors may repeat. Write $T(k)^2=\sup_F M_k(F)$ over all such families and lengths.

**Theorem.** For $k\ge4$ the supremum is attained. The values, in the indicated range of $k$, are

$$
\boxed{\begin{aligned}
 T(5m)^2&=\frac{27m^2}{18m^2+1},\\
 T(5m\pm1)^2&=\frac32-\frac1{2(3m\pm1)^2},\\
 T(5m\pm2)^2&=\frac32.
\end{aligned}}
\tag{1}
$$

[Pinasco, §§4–5](https://arxiv.org/pdf/2611.39059v1#page=8) gives the central classes $5m\pm2$ and the small values $T(1)^2=1$, $T(2)^2=T(3)^2=3/2$. Formula (1) answers the remaining numerical question of [§7](https://arxiv.org/pdf/2611.39059v1#page=11) in this dimension. Zixuan He reports strict gaps in general dimensions in the abstract of [*Uniform strict gaps for fixed-cardinality zero-sum subset sums*](https://doi.org/10.5281/zenodo.24914319). Here we also classify every finite family attaining (1). The four-term bound and its reduction to six indices are proved in [FOUR-SUBSETS.md](FOUR-SUBSETS.md).

## 1. The attaining families

Choose $q$ by the following rule.

$$
\begin{array}{c|ccccc}
 k\bmod 5&0&1&2&3&4\\ \hline
 q&2\ \text{or}\ 3&2&2&3&3
\end{array}
$$

Take five balanced nonnegative integers $b_i$ of sum $k-q$, meaning that they differ by at most one. Define

$$
\begin{gathered}
 \sigma=2q-5,\quad d_i=k-2b_i-1,\quad D=\sum_i d_i=3k+\sigma,
 \quad e_i=d_i/D,\quad H=\sum_i1/e_i,\\
 \theta_i=\frac{1-3e_i}{2}=\frac{3b_i+q-1}{D},\qquad
 A_i=\frac4{e_i(H-9)},\qquad
 G_{ij}=A_i\mathbf1_{i=j}+1-\frac{A_i+A_j}{2}.
\end{gathered}
$$

Let $V$ have the five columns of Gram matrix $G$ in $\mathbb R^4$.

**Equality statement.** Up to relabeling and orthogonal transformations, take $N_i\ge b_i+1$ copies of column $i$ and, only when $q=3$, optionally one further vector $w_*=Ve$. Write $\delta=1$ if it is present and $\delta=0$ otherwise. The zero-sum condition is

$$
 (N_i)_{i=1}^5+\delta e=N\theta,\qquad N=\sum_iN_i+\delta .
\tag{2}
$$

These are precisely the attaining families. In particular the exception may be zero.

### Construction and evaluation

For now allow either $q\in\{2,3\}$ and any counts of sum $k-q$ with $d_i>0$. Balanced counts have this property since $b_i\le(k+2)/5$. We have $H\ge25$, $\sum\theta_i=1$ and $\theta_i>0$. The matrix $G$ has unit diagonal and kills $\theta$, since $A_i(1-2\theta_i)=12/(H-9)$ and $\sum A_i\theta_i=2-12/(H-9)$. On $\sum f_i=0$ its quadratic form is $\sum A_i f_i^2$. This proves positive semidefiniteness and rank four by splitting off $\mathbb R\theta$. Thus $V$ exists with $\ker V=\mathbb R\theta$ and affinely independent unit columns.

This simplex is orthocentric. For distinct $i,j,l$, $\langle v_i-v_l,v_j-v_l\rangle=A_l$ and $\langle Ve-v_l,v_i-v_j\rangle=e_iA_i-e_jA_j=0$. Its orthocenter is $Ve=V\mathbf1/3$. See Edmonds, Hajja and Martini, [*Orthocentric simplices and their centers*, Theorems 3.1 and 3.3](https://arxiv.org/pdf/math/0508080#page=6) and [Theorem 4.9](https://arxiv.org/pdf/math/0508080#page=16).

Put $x^0=k\theta-b=(\mathbf1+\sigma e)/2$. For **real** $y$ of sum $q$, $V(b+y)=V(y-x^0)$ and $A_i(1-2x_i^0)$ is constant. Consequently

$$
\begin{aligned}
 \|V(b+y)\|^2&=\sum_i A_i(y_i-x_i^0)^2
 =B(b,q)+\sum_i A_i y_i(y_i-1),\\
 B(b,q)&=\sum_i A_i x_i^0(1-x_i^0)=\frac{H-1}{H-9}.
\end{aligned}
\tag{3}
$$

For integer $y$, even with negative entries, the excess is nonnegative and vanishes precisely for binary $y$. The $D\theta_i=3b_i+q-1\ge b_i+1$ copies of each column sum collectively to zero and allow every binary choice.

For fixed $q$, transferring one unit between counts differing by at least two, from larger to smaller, preserves $d_i>0$ and strictly lowers $H$ by strict convexity of $1/d$. Thus the maximum of (3)'s constant term requires balance. Write $a_q=\lfloor(k-q)/5\rfloor$, $j_q=k-q-5a_q$ and $c_q=k-2a_q-1$. For balanced counts, $j_q$ of the $d_i$ equal $c_q-2$, the rest $c_q$. Hence with $j=j_q$, $c=c_q$,

$$
 H-25=\sum_{i<l}\frac{(d_i-d_l)^2}{d_i d_l}
 =\frac{4j(5-j)}{c(c-2)},\qquad
 \frac32-B(b,q)=\frac{j(5-j)}{2[4c(c-2)+j(5-j)]}.
$$

When $k=5m\pm2$ one choice makes $j=0$. For $k=5m$, $c=3m+1$ and both choices give $j(5-j)=6$, so the gap is $3/[2(18m^2+1)]$. For $k=5m\pm1$, $c=3m+1\pm1$ for both choices, and the smaller product is $4$, at $q=2$ for $+$ and $q=3$ for $-$. The gap is $1/[2(c-1)^2]$. This gives the rule and the right side of (1), denoted by $B$. We have proved $T(k)^2\ge B$. In particular

$$
 B=\frac{11}8\ (k=4),\qquad B=\frac{27}{19}\ (k=5),\qquad
 \frac{47}{32}\le B\le\frac32\ (k\ge6).
$$

We now assume $M_k(F)\ge B$ and force the equality description. The argument uses weak inequalities throughout so that it also proves the upper bound.

## 2. Five fractional coordinates and pair estimates

Let $k\ge5$. Use the affine reduction of [Ambrus, Bárány and Grinberg](https://arxiv.org/abs/1502.04027v2) and the rounding bound of [Tinarrage](https://arxiv.org/pdf/2606.25854v1#page=23) in the form of [Pinasco, Lemma 2.1 and Theorem 3.1](https://arxiv.org/pdf/2611.39059v1#page=4). The polytope

$$
 0\le x_i\le1,\qquad \sum x_i=k,\qquad \sum x_i v_i=0
$$

contains the constant $k/N$. At each vertex the augmented columns $(v_i,1)$ on the fractional entries are independent, since a dependence permits a two-sided perturbation. Thus their number $p$ is at most five. An integral vertex gives a zero sum, and a single fractional entry is impossible. For $p\ge2$ let $q$ be their integer mass. Rounding them to a binary vector of mass $q$ costs at most $q(p-q)/(p-1)$ in squared norm. Adjoining the entries already one makes the rounding error the selected sum. The bound is at most $4/3<B$ except at $p=5$, $q=2,3$.

Choose a vertex maximizing $q$ and retain its $k-q+5$ positive indices. Their unweighted vector sum $S$ need not vanish. Extension by zeros identifies the restricted polytope with a face of the original one. Each restricted vertex has fractional mass $q'\le q$, while $k-q'+5\le k-q+5$. Hence $q'=q$ and every coordinate is positive at every restricted vertex, therefore throughout the face.

At any such vertex relabel the five fractional vectors $v_i$ and put

$$
\begin{array}{c|cc}
 &2z&t_i\\ \hline
 q=3&S&(1-x_i)/2\\
 q=2&\sum_{i=1}^5 v_i-S&x_i/2
\end{array}
$$

Then $0<t_i<1/2$, $\sum t_i=1$, $z=\sum t_i v_i$. For $q=3$ omit the pair $i,j$ from the collection. For $q=2$ omit the other three fractional indices. In either case

$$
 a_{ij}=\|v_i+v_j-2z\|^2-B\ge0,\qquad s_i=1-\|v_i\|^2\ge0 .
$$

Condition on $i$ and draw $j\ne i$ with probabilities $t_j/(1-t_i)$ and mean vector $w$. Since $z=t_iv_i+(1-t_i)w$,

$$
 B\le\mathbb E\|v_i+v_j-2z\|^2
 \le1-\|w\|^2+(1-2t_i)^2\|v_i-w\|^2
 \le\frac1{4t_i(1-t_i)}.
\tag{4}
$$

The last bound maximizes $1-r^2+(1-2t_i)^2(1+r)^2$ over real $r$. Thus $t_i<1/4$.

In fact the small rounding exclusions above also follow directly. When $q=1$, drawing one fractional vector with probabilities $x_i$ has mean squared error at most one by variance, and complementation handles $q=p-1$. For the remaining case $p=4,q=2$, use (4) with $t_i=x_i/2$ on the four fractional vectors. Some $t_i\ge1/4$, so the cost is at most $4/3$ for some choice.

Put

$$
 A=\sum_i t_i\|v_i-z\|^2=1-\|z\|^2-\sum_i t_i s_i,\qquad
 J=\sum_i\frac{t_i}{1-4t_i}.
$$

Including and then removing the diagonal gives
$\sum_{j\ne i}t_j a_{ij}=(1-4t_i)\|v_i-z\|^2+A-B(1-t_i)$.
Multiply by $t_i/(1-4t_i)$ and sum to obtain

$$
\begin{aligned}
 0&\le\sum_{i<j}t_it_j
 \left(\frac1{1-4t_i}+\frac1{1-4t_j}\right)a_{ij}\\
 &=(1+J)A-B(3J+1)/4\le6(A-2B/3).
\end{aligned}
\tag{5}
$$

Indeed $J\ge5$ by convexity and $A\le1<3B/4$. In particular $J\le(4-B)/(3B-4)$ and $\|z\|^2+\sum t_i s_i\le g:=1-2B/3$. Jensen's inequality on the other four weights gives $J\ge F(t_i)$ with $F(t)=t/(1-4t)+(1-t)/t$, decreasing up to $1/5$. The following bounds use exact terminating decimals.

$$
\begin{array}{c|cccc}
 &l&u&\text{upper bound on }J&\text{upper bound on }g\\ \hline
 k\ge6&0.1452&0.2176&81/13&1/48\\
 k=5&0.0938&0.228&49/5&1/19
\end{array}
\qquad l<t_i<u,\qquad 1-3u<t_i+t_j<2u .
\tag{6}
$$

In each row $4Bu(1-u)>1$ even at the least allowed $B$, and $F(l)$ exceeds the indicated bound by $13141/4945512$ and $81381/7325780$, respectively.

## 3. Exchanges and group means

For now exclude $k=5,q=3$, treated in §6. The fixed point $S/(5-q)$ has a convex representation on the five fractional columns with weights $\omega_i=(1-x_i)/(5-q)$. Every convex representation on the collection has all weights below $1/(5-q)$. Otherwise interpolate from the given representation to the first cap hit among all coordinates. The box point $\mathbf1-(5-q)\omega$ then has a zero coordinate, impossible on this face.

A representation using at most five members fixes the other box entries to one. A vertex of this smaller face needs five fractional positions, so the support has size five and its augmented columns are independent. The representation is unique on its support and comes from that vertex. Its weights lie in a common open interval $(m_0,M_0)$ with $R=M_0/m_0<3/2$. Indeed $\omega_i=t_i$ for $q=3$ and $\omega_i=(1-2t_i)/3$ for $q=2$. The ratios for $k\ge6$ are $544/363$ and $887/706$, respectively, and for $k=5,q=2$ the ratio is $2031/1360$.

Fix a representing basis and label its slots. To insert an indexed member $x$ with affine coordinates $\alpha^x$, increase its weight $\tau$ from zero, replacing the old weights by $\omega_i-\tau\alpha_i^x$. Some coordinate is positive since $\sum\alpha_i^x=1$. At the first zero precisely one old slot disappears, since two losses would give a representation on fewer than five members. Assign $x$ that slot $j$ and write $\tau_x$ for its new weight. We have $\alpha_j^x=\omega_j/\tau_x\ge1/R$ and $|\alpha_i^x|\le R-1$ elsewhere by the interval width. For a basis member allow identity insertion.

These labels persist under swaps. Suppose $y$ separately takes slot $i$ with weight $\tau_y$. After insertion of $x$ the new coordinate of $y$ at $j$ is $\alpha_j^y/\alpha_j^x$, which for $i=j$ equals $\tau_x/\tau_y\ge1/R>R-1$. If $i\ne j$, writing $\omega^x,\omega^y$ for the weights after the separate insertions, the coordinate at $i$ becomes

$$
 \alpha_i^y-\alpha_i^x\alpha_j^y/\alpha_j^x
 =\frac{\omega_i-(1-\omega_j^y/\omega_j)(\omega_i-\omega_i^x)}{\tau_y}
 \ge\frac{1-(R-1)^2}{R}=2-R>R-1.
$$

Here the two differences are controlled by $M_0-m_0$. In either case only the old label is possible, including for the displaced basis member. Iteration proves that every choice of one index per group gives a representing basis.

Draw one $v_i$ independently and uniformly from each group. Write

$$
 W_i=\mathbb E v_i,\quad W=[W_1\ \cdots\ W_5],\quad
 V_i=\mathbb E\|v_i-W_i\|^2,\quad U=\sum V_i,\quad
 S_i=\mathbb E s_i,\quad Z=\mathbb E z,\quad a^2=\mathbb E\|z\|^2 .
$$

There are deterministic weights $\bar t$ satisfying (6) with $W\bar t=Z$. To replace one column $i$ by its mean, fix all other choices. If the draws $d$ have probabilities $p_d$ and weights $\omega_i^{(d)}$, mix their representations with probabilities $p_d/(M_i\omega_i^{(d)})$, where $M_i=\sum_d p_d/\omega_i^{(d)}$. The contribution of column $i$ is then $W_i/M_i$, with weight $1/M_i$. All weights remain in the interval by convexity. Repeat with earlier means fixed. Conversion back to $t$ gives $W\bar t=S/2$ for $q=3$ and $W\bar t=(\sum W_i-S)/2$ for $q=2$. In the latter case $z$ varies with the choices. We do not assume $\bar t=\mathbb E t$.

Let $T=\sum_i v_i-6z$, $T_0=\mathbb E T$, $D_i=\sum_{j\ne i}a_{ij}$. With $y_i=v_i-z$ we have $\sum y_i=T+z$ and

$$
 D_i+s_i=1-\|z\|^2+\sum_j\|y_j\|^2-4B+2\langle y_i,T\rangle .
$$

For any fixed $f$ of sum one multiply by $f_i-t_i$ and sum. The common term cancels and we obtain $2\langle\sum f_i v_i-z,T\rangle$. Taking expectations gives

$$
 \mathbb E\sum_i(f_i-t_i)(D_i+s_i)
 =2\langle Wf-Z,T_0\rangle+\sum_i\nu_i(f)V_i,\qquad
 \nu_i(f)=\begin{cases}2f_i&q=3,\\2-4f_i&q=2.\end{cases}
\tag{7}
$$

Indeed the coefficients of $v_i-W_i$ in the two centered factors are $(f_i,1)$ or $(f_i-1/2,-2)$, respectively. Independence cancels the cross terms.

## 4. Bounds on group sizes

Let the group sizes be $b_i+1$, so $\sum b_i=k-q$. Set $h_i=b_i+1$ for $q=3$ and $h_i=-b_i$ for $q=2$. Then $Wh=2Z$, $\sum h_i=2+\sigma k$, and

$$
 \eta_i=\sigma(h_i-2\bar t_i)/k
$$

are positive weights of sum one with $W\eta=0$. We have $\|W_i\|^2=1-S_i-V_i$ and

$$
 \mathbb E a_{ij}=\|W_i+W_j-2Z\|^2-B+
 \begin{cases} V_i+V_j&q=3,\\ U-V_i-V_j&q=2.\end{cases}
\tag{8}
$$

In the second case the fluctuation is minus the sum of the other three fluctuations, and $a^2=\|Z\|^2+U/4$. In the first $a^2=\|Z\|^2$. Fix $j$ and abbreviate $\eta_j$ by $\rho$. Expanding (8) with $\sum_{i\ne j}\eta_i W_i=-\rho W_j$ gives

$$
\begin{aligned}
 0\le\sum_{i\ne j}\eta_i\mathbb E a_{ij}
 &=2-B-\rho(4-B)-4(1-2\rho)\langle W_j,Z\rangle+4(1-\rho)a^2\\
 &\quad +(4\rho-1)S_j-\sum_i\eta_i S_i\\
 &\quad +\begin{cases}
 2\rho V_j&q=3,\\
 (6\rho-2)V_j-2\sum_i\eta_i V_i&q=2 .
 \end{cases}
\end{aligned}
\tag{9}
$$

The deficit contribution is at most $(3\rho-1)S_j$. The variance contribution for $q=2$ is at most $(4\rho-2)V_j$, and in either case it is at most $2\rho U$.

### At least six terms

Write $E=g-a^2\ge0$. For $v=t_i+t_j>0.3472$ and $d=t_it_j$, the coefficient in (5) is $d(2-4v)/(1-4v+16d)$, decreasing in $d$ since $v>1/4$. At $d=v^2/4$ it is $v^2/[2(1-2v)]>0.19$. By (5) and then (7) at $\bar t$,

$$
\begin{aligned}
 0.19\,\mathbb E\sum_{i<j}a_{ij}+6l\sum_i S_i&\le6E,\\
 2l U&\le0.088\,\mathbb E\sum_{i<j}a_{ij}+0.0724\sum_i S_i .
\end{aligned}
$$

Indeed the pair and single weight intervals have widths $0.088$ and $0.0724$, and $\nu_i(\bar t)\ge2l$. Comparing the two coefficients separately,

$$
 S_j\le E/l,\qquad
 U\le\max\left\{\frac{6(0.088)}{2l(0.19)},\frac{0.0724}{2l^2}\right\}E
 =\max\left\{\frac{2000}{209},\frac{226250}{131769}\right\}E\le10E .
$$

If $\rho\ge1/3$, (9) implies

$$
 0\le2-B-\rho(4-B)+4|1-2\rho|a+4(1-\rho)a^2+
 \big((3\rho-1)/l+20\rho\big)(g-a^2).
\tag{10}
$$

The right side decreases in $\rho$, since either slope is bounded above by $-5/2+8/\sqrt{48}+(3/l+20)/48<0$. At $1/3$ it is at most

$$
 -5/16+4a/3-4a^2+20g/3\le-5/16+1/9+20/144<0 .
$$

Thus $\eta_j<1/3$ for every $j$. In particular for the actual counts

$$
 \frac1{10}\le e_i=\frac{k-2b_i-1}{3k+\sigma}\le\frac13 .
\tag{11}
$$

The upper bound follows from $d_i\le k-1$. For $q=3$ we have $d_i>k/3+1-4u$. For $q=2$ we have $d_i>k/3-1+4l$, sufficient for $k\ge10$, and integrality gives $b_i\le1,2$ at $k=6,9$, respectively. At $k=7,8$ we have $B=3/2$, so $g=E=a=U=S_j=0$. Now (9) gives $0\le1/2-5\eta_j/2$. For $q=2$ this yields $b_j<k/5$, proving (11) there too.

### Five terms on eight indices

Here $q=2$, $g=1/19$, $a^2=\|Z\|^2+U/4\le g$ and $S_j\le g/l$. If $2\le b_j\le3$, then $0.43<\rho=(b_j+2\bar t_j)/5<0.70$. Use $a<0.23$ and $V_j\le4g$ in the sharper variance estimate following (9). Its full right side is bounded by

$$
 2-B-\rho(4-B)+0.92|1-2\rho|+4(1-\rho)g+
 (3\rho-1)g/l+4g\max(0,4\rho-2).
$$

This convex function has endpoint values $-2639433/22277500$ and $-21213/2227750$, both negative. Thus $b=(0,0,1,1,1)$ up to order.

## 5. A comparison using the actual counts

Use the definitions of §1 with these counts and write $B_*=B(b,q)\le B$. In both cases $d_i>0$. Set

$$
\begin{gathered}
 t_i^*=\frac{1-e_i}4=\frac{k+\sigma h_i}{2D},\qquad
 \theta_i=\frac{\sigma(3h_i-1)}D,\qquad
 \gamma_i=\frac{(B_*-1)/e_i-(9B_*-1)e_i}{4},\\
 m_i=2t_i^*,\quad \delta_i=\sigma\gamma_i/D,\quad r_i=m_i+\delta_i,\quad
 w_i=B_*\theta_i-\sigma k\delta_i,\\
 p_{ij}=m_i m_j-B_*\theta_i\theta_j+h_i\delta_j+h_j\delta_i .
\end{gathered}
$$

Here $\sum t_i^*=\sum\theta_i=1$, $\sum\gamma_i=0$ since $(B_*-1)H=9B_*-1$, and $h-m=\sigma k\theta$. For the indicator $u_{ij}$ of the pair $i,j$ we claim

$$
\begin{gathered}
 \sum_{j\ne i}p_{ij}=r_i,\qquad \sum_{i<j}p_{ij}=1,\\
 \sum_{i<j}p_{ij}(u_{ij}-h)(u_{ij}-h)^{\mathsf T}
 =\operatorname{diag}(w)+(k^2-B_*)\theta\theta^{\mathsf T}.
\end{gathered}
\tag{12}
$$

Indeed the matrix

$$
 M=mm^{\mathsf T}-B_*\theta\theta^{\mathsf T}
   +h\delta^{\mathsf T}+\delta h^{\mathsf T}+\operatorname{diag}(w)
$$

has off-diagonal entries $p_{ij}$ and diagonal $r_i$, by

$$
 B_*\theta_i(1-\theta_i)-m_i(1-m_i)
 =e_i\gamma_i=(1+\sigma k-2h_i)\delta_i .
$$

Its row sums are $2m+(2+\sigma k)\delta-\sigma k\delta=2r$. This proves the first line of (12) and $M=\sum p_{ij}u_{ij}u_{ij}^{\mathsf T}$ over unordered pairs. Subtracting $hr^{\mathsf T}+rh^{\mathsf T}-hh^{\mathsf T}$ gives the second line. No sign of $p_{ij}$ was needed.

Put

$$
 K=k/D,\qquad \lambda=(k^2-B_*)/(kD),\qquad
 \pi_i=\begin{cases}r_i&q=3,\\1-r_i&q=2.\end{cases}
$$

Since $Wh=2Z$, we have $W\theta=-\sigma T_0/D$ and $Wt^*-Z=KT_0/2$. Contract (12) with $W^{\mathsf T}W$, using $\sum w_i=B_*$ and (8). The variance of a pair contributes by incidence for $q=3$ and by nonincidence for $q=2$, giving

$$
 \mathbb E\sum_{i<j}p_{ij}a_{ij}+\sum_i w_iS_i+\sum_i(w_i-\pi_i)V_i
 = B_*-B+\lambda K\|T_0\|^2 .
$$

Subtract $\lambda$ times (7) at $t^*$ and $\mu$ times (7) at $\bar t$, where $\mu=1/2$ for $k\ge6$ and $\mu=0$ for $k=5$. The square cancels. With $c_i=\lambda(t_i^*-t_i)+\mu(\bar t_i-t_i)$, which depends on the draws, we obtain

$$
\begin{aligned}
 &\mathbb E\left[\sum_{i<j}(p_{ij}-c_i-c_j)a_{ij}+\sum_i(w_i-c_i)s_i\right]\\
 &\qquad+\sum_i\left[w_i-\pi_i+\lambda\nu_i(t^*)+\mu\nu_i(\bar t)\right]V_i
 = B_*-B .
\end{aligned}
\tag{13}
$$

### Positivity for five terms on eight indices

Here $D=14$, $\lambda=32/95$, $B_*=B$ and direct substitution gives

$$
 \begin{array}{c|ccc}
 b_i&t_i^*&w_i&w_i-\pi_i+\lambda\nu_i(t^*)\\ \hline
 0&5/28&36/133&9/95\\
 1&3/14&39/133&8/95
 \end{array}
$$

The pair weights for types $00,01,11$ are $(16,12,15)/133$. Thus $c_i\le(32/95)(3/14-l)<0.041$, $p_{ij}-c_i-c_j>12/133-0.082>0$, and all three coefficient types in (13) are positive.

### Positivity for at least six terms

By (11), $1/e_i\le13-30e_i$, so $25\le H\le35$ and $13/10\le B_*\le3/2$. Lower bounds for the three coefficient types in (13) are

$$
\begin{aligned}
 P&=p_{ij}-\lambda(t_i^*+t_j^*-0.3472)-0.044,\\
 Q&=w_i-\lambda(t_i^*-0.1452)-0.0362,\\
 R&=w_i-\pi_i+\lambda\nu_i(t^*)+0.1452 .
\end{aligned}
$$

The losses $0.044,0.0362$ are half the interval widths in (6). For this calculation write $x=e_i$, $y=e_j$, $\xi=1/k$, $\beta=B_*$, and

$$
 t=(1-x)/4,\quad f=(1-3x)/2,\quad
 \gamma=((\beta-1)/x-(9\beta-1)x)/4,
$$

with primes for $y$. Then $K=1/(3+\sigma\xi)\in[6/19,6/17]$ and $\lambda=K(1-\beta\xi^2)\in[23K/24,K]$. Since $\sigma h_i/D=2t-K$,

$$
 p_{ij}=4tt'-\beta ff'+(2t-K)\gamma'+(2t'-K)\gamma,\qquad
 w_i=\beta f-K\gamma .
$$

Put $s=x+y$, $c=1-2K$, $A_0=18\beta K-3\beta-1$. Expanding and collecting terms gives

$$
 8P=A_0s+(\beta-1)(c-s)(1/x+1/y)-0.352-1.2224K
          +(K-\lambda)(1.2224-2s).
$$

Since $s\le2/3$ and $0\le K-\lambda\le K/24$, the last two terms together are at least $-5K/4$. The tangent to $1/x$ at $1/5$ and its chord on $[1/10,1/3]$ give

$$
 20-25s\le1/x+1/y\le26-30s.
$$

Allowing either sign of $c-s$, we bound $8P$ below by the smaller of the two quadratics

$$
 A_0s+(\beta-1)(c-s)(C-Ms)-0.352-5K/4,\qquad
 (C,M)=(20,25),(26,30).
$$

At fixed $s$ each is affine separately in $K$ and $\beta$, so it suffices to check the four corners. Completing the square gives the global minimum in $s$ at each corner as

$$
 (\beta-1)Cc-0.352-5K/4-
 \frac{[A_0-(\beta-1)(C+Mc)]^2}{4M(\beta-1)}.
$$

Direct substitution gives the following strict lower bounds for **1000 times** this expression.

$$
\begin{array}{c|rrrr}
 (C,M)\backslash(K,\beta)&(6/19,13/10)&(6/19,3/2)&(6/17,13/10)&(6/17,3/2)\\ \hline
 (20,25)&151&256&188&286\\
 (26,30)&59&38&105&45
\end{array}
$$

For the other two coefficients let $d=1/K$ and $m'=2t$ for $\sigma=1$, $m'=1-2t$ for $\sigma=-1$. In both cases $\pi_i=m'+\xi K\gamma$. Using $t>0.1452$,

$$
\begin{aligned}
 Q/K&\ge d(\beta f-0.0362)-\gamma-t+0.1452,\\
 R/K&\ge d(\beta f+0.1452-m')-(1+\xi)\gamma+
            \frac{23}{24}\frac{3-\sigma}{2}m'.
\end{aligned}
$$

Each right side is concave in $x$, its only nonlinear term a negative multiple of $1/x$. At $x=1/3$, $f=0$, $\gamma=-2/3$ and substitution gives $Q/K\ge15917/30000$, $R/K\ge8551/22500$, the second minimum at $\xi=0,\sigma=-1$. At $x=1/10$, both decrease in $\beta$ since $f=7/20$ and $\partial_\beta\gamma=91/40$. Take $\beta=3/2$, giving $\gamma=15/16$. The first bound is smallest at $d=17/6$ and the second decreases in $\xi$ for either sign. Hence

$$
 Q/K\ge11029/30000,\qquad
 R/K\ge\begin{cases}87/2500&\sigma=1,\\18059/60000&\sigma=-1.\end{cases}
$$

This proves all required signs.

### Consequences of equality

Every term on the left of (13) is nonnegative and $B_*-B\le0$. Thus $B_*=B$ and strict balancing forces the counts and $q$ of §1. All variances vanish, so each group consists of copies of one vector. Every choice has positive probability, so every deficit and every cross-group pair excess vanishes. Taking $f=t^*$ in (7) now yields $K\|T_0\|^2=0$. In particular, with $W$ the five unit columns, we have

$$
 2Z=Wh,\qquad Wt^*=Z,\qquad W\mathbf1=6Z,\qquad
 \|W_i+W_j-2Z\|^2=B\quad(i\ne j).
\tag{14}
$$

## 6. Five terms on seven indices

It remains to handle $k=5,q=3$. We give the argument for any seven unit-ball vectors with a feasible box representation of zero of mass five. Write $C=[v_1\ \cdots\ v_7]$ and $S=C\mathbf1$. Suppose every omitted pair has cost $\|v_i+v_j-S\|^2\ge B=27/19$. We show that the seven vectors have the structure in (14).

### The polygon of omissions

Consider the nonempty set

$$
 \mathcal P=\{y\in[0,1]^7:\ \sum_i y_i=2,\ Cy=S\}.
$$

At any point of $\mathcal P$, for $y_i>0$ draw $j\ne i$ with probabilities $y_j/(2-y_i)$. The calculation in (4) with $t_i=y_i/2$ and $2z=S$ gives $B\le1/[1-(1-y_i)^2]$. Thus

$$
 y_i\le1-\sqrt{8/27}<M:=11/24 .
$$

The positive columns $(v_i,1)$ at a vertex are independent by perturbation, and $4M<2$. There are exactly five positive entries, each in $(2-4M,M)=(1/6,11/24)$. The equations have rank five. At each vertex the two zero coordinates give local affine coordinates on the solution plane, since the other five are determined uniquely and remain interior under small changes. Thus $\mathcal P$ is a polygon, locally a quadrant at each vertex. The incident edges are labeled by the two vanishing coordinates. Each label occurs on at most one edge since $\mathcal P\cap\{y_i=0\}$ is a face.

### Turning moments into pair probabilities

For a law on $\mathcal P$ put

$$
 u=\mathbb E\|y\|^2,\qquad
 F_{ij}(y)=(y_i+y_j-1/2)^2+2y_i y_j,\qquad c(u)=u/5-3/20 .
$$

We seek a law with

$$
 u\ge u_*:=89/112,\qquad \mathbb E F_{ij}\ge c(u)\quad(i<j).
\tag{15}
$$

Indeed, with $z'=\mathbf1-y$, $\Delta=22-u=25-\mathbb E\|z'\|^2>0$, define

$$
 a_i'=\frac5\Delta\mathbb E(5z'_i-(z'_i)^2),\qquad
 p_{ij}'=\frac5\Delta(\mathbb E F_{ij}-c(u))
 =1-a_i'-a_j'+\frac{20}\Delta\mathbb E z'_i z'_j .
$$

The last identity follows by expansion. Since $\sum z'_i=5$, we have $\sum a_i'=5$ and $\sum_{j\ne i}p_{ij}'=1-a_i'$. Thus the nonnegative $p_{ij}'$ sum to one over unordered pairs. Omit a pair with these probabilities and let $X$ indicate the five remaining indices. The single and joint inclusion probabilities are $a_i'$ and $a_i'+a_j'-1+p_{ij}'$, respectively, whence

$$
 \Delta\,\mathbb E XX^{\mathsf T}
 =20\,\mathbb E z'(z')^{\mathsf T}
   +25\operatorname{diag}\big(\mathbb E[z'_i(1-z'_i)]\big).
$$

Since $Cz'=0$ and $\sum_i\mathbb E z'_i(1-z'_i)=2-u$,

$$
 B\le\mathbb E\|CX\|^2\le \frac{25(2-u)}{22-u}
 \le\frac{25(2-u_*)}{22-u_*}=B.
\tag{16}
$$

The function of $u$ decreases strictly. Thus a law satisfying (15) forces $u=u_*$, unit norms at indices of positive expected coordinate deficit, and cost $B$ for every pair of positive omission probability.

### Excluding all polygons except quadrilaterals

Take the uniform vertex law. By Cauchy and the coordinate cap, $4/5\le u<2M=11/12$, so $c(u)<1/30$. Fix $i,j$. If the polygon has at least five edges, at most four vertices have exactly one of $y_i,y_j$ zero. In a triangle this number is even, since each index vanishes at zero or two vertices. Thus in either case at least a fifth of the vertices have both entries positive or both zero.

When both vanish, $F_{ij}=1/4$. When both are positive, $s=y_i+y_j>2-3M=5/8$, and $(y_i-1/6)(y_j-1/6)\ge0$ gives $y_i y_j\ge(s-1/6)/6$. Hence

$$
 F_{ij}\ge(5/8-1/2)^2+\tfrac13(5/8-1/6)=97/576>1/6.
$$

As $F_{ij}\ge0$ elsewhere, $\mathbb E F_{ij}>1/30$. This gives (15) with $u\ge4/5>u_*$, impossible.

### The quadrilateral and equality

Order its edge labels cyclically $1,2,3,4$ and put $A=\{1,3\}$, $B'=\{2,4\}$. At each vertex one entry from each opposite pair is positive. All four choices occur. The entries $5,6,7$ are always positive. Write $L_0$ for the uniform vertex law, $L_A$ for the uniform law on the two edge midpoints where the positive label in $A$ switches and the positive label in $B'$ stays fixed, and $L_{B'}$ for the interchanged law. Let $\bar y$ be the arithmetic mean of the four vertices and $c_*=c(u_*)=1/112$.

For every pair other than $A,B'$, each of $L_0,L_A,L_{B'},\delta_{\bar y}$ gives $\mathbb E y_i y_j\ge1/144$, hence $\mathbb E F_{ij}\ge1/72>c_*$. Indeed for a pair across $A,B'$ both entries exceed $1/6$ together at one of four vertices. Under $L_A$ the $A$ entry exceeds $1/12$ at both midpoints and the $B'$ entry exceeds $1/6$ at one, and conversely under $L_{B'}$. At $\bar y$ all four labels exceed $1/12$. The three remaining coordinates exceed $1/6$ throughout.

Under $L_A$ both $A$ entries exceed $1/12$, so with $s=y_1+y_3$,

$$
 F_A\ge(s-1/2)^2+\tfrac16(s-1/12)=(s-5/12)^2+1/16 .
$$

Also $\mathbb E_{L_A} F_{B'}\le\mathbb E_{L_0} F_{B'}$, since $y_2y_4=0$ along these edges and the remaining square is convex. The symmetric facts hold for $L_{B'}$.

Among mixtures $L=(1-t-v)L_0+tL_A+vL_{B'}$ with $t,v\ge0$, $t+v\le1$ and both opposite expectations at least $c_*$, minimize $t+v$. Compactness gives a minimizer, and $t=v=1/7$ is feasible since $(1/7)(1/16)=c_*$. Call a pair active if its midpoint coefficient is positive. If $t>0$, then $\mathbb E_L F_A=c_*$, since otherwise reducing $t$ slightly preserves this constraint and can only increase the other expectation. If $t=0$, then $y_1y_3=0$ almost surely. The same alternatives hold for $B'$.

Form the five totals $x=(y_1+y_3,y_2+y_4,y_5,y_6,y_7)$ of sum two. Tightness in expectation for active pairs and vanishing products for inactive pairs give

$$
 \mathbb E_L\|y\|^2
 =\mathbb E_L\left[\sum_{i=1}^5 x_i^2+
       \sum_{J\ \mathrm{active}}\big((x_J-1/2)^2-c_*\big)\right].
\tag{17}
$$

The bracket is strictly convex. At its minimum on the sum-two hyperplane the active totals have common value $a$ and the others common value $b$. The derivative equation $4a-1=2b$ when there is an active pair and the mass constraint give

$$
 \begin{array}{c|ccc}
 \text{number active}&a&b&\text{minimum}\\ \hline
 0&\text{--}&2/5&4/5\\
 1&4/9&7/18&803/1008\\
 2&7/16&3/8&89/112
 \end{array}
$$

Thus $\mathbb E_L\|y\|^2\ge u_*$. At the centroid every $F_{ij}>c_*$, since both entries exceed $1/12$. The four label coordinates are at most $M/2$ and the others at most $M$, so

$$
 \|\bar y\|^2\le (M/2)\cdot2+(M/2)\cdot3M=99/128<u_* .
$$

If $\mathbb E_L\|y\|^2>u_*$, mix with positive centroid mass to reach $u_*$. Every pair constraint is then strict. By continuity one can decrease the centroid mass slightly, retaining all constraints even with the changing $c(u)$ and giving $u>u_*$, contrary to (16).

Equality therefore holds in (17)'s lower bound. Both pairs are active and $x=(7/16,7/16,3/8,3/8,3/8)$ almost surely. All four vertices have positive mass since $t+v\le2/7$. Subtracting $Cy=S$ at adjacent vertices forces $v_1=v_3$ and $v_2=v_4$. Every coordinate has positive expected deficit, and every nonopposite pair has positive omission probability. Thus all columns are unit and every cross-group pair has cost $B$.

The groups have counts $b=(1,1,0,0,0)$, so $D=16$ and $t^*=(7/32,7/32,3/16,3/16,3/16)$. Writing $W$ for the five columns and $Z=S/2$, the totals give $Wt^*=Z$ and $Wh=2Z$. The identity $Wt^*-Z=k(W\mathbf1-6Z)/(2D)$ proves (14).

For an explicit realization write the doubles as $h_0\pm d_0$ and the three singletons as $b_0+q_j$ with $\sum q_j=0$. Then $4h_0+3b_0=S=(7/8)h_0+(9/8)b_0$, so $b_0=-5h_0/3$ and $S=-h_0$. The pair of distinct doubles gives $\|3h_0\|^2=B$, and the unit norms give $h_0\perp d_0$ and $\|d_0\|^2=16/19$. The two costs $\|h_0/3\pm d_0+q_j\|^2=B$ give $q_j\perp d_0$ and $\|h_0/3+q_j\|^2=11/19$. Comparing with the singleton unit norm gives $q_j\perp h_0$. Thus $\|q_j\|^2=32/57$ and the three deviations form a centered equilateral triangle. The seven vectors have nonzero sum. Multiplicities $(5,5,2,2,2)$ give the zero-sum family of §1.

## 7. The four-term equality reduction

For $k=4$ use [FOUR-SUBSETS.md](FOUR-SUBSETS.md) with the hypothesis that every cost is at least $B=11/8$. We record why the reduction survives this weak inequality. In the notation of (5), with pair center $c$, we have
$$
 \|c\|^2+\sum_i t_i s_i\le\frac{21-J}{32(J+1)}.
$$
Since $J\ge5$ and $J\ge(1-t_i)/t_i$, we get $\|c\|^2\le1/12$ and $s_i\le(22-1/t_i)/32<9/16$ from $t_i<1/4$. Thus two disjoint recorded pairs give squared cost at most $4/3$, while the alternative triangle has sum of squared pair norms at most one and strictly greater than $21/16$. On the resulting six indices the feasible box segment has five fractional coordinates and one coordinate equal to one at each endpoint, with distinct endpoint labels.

Write $S=\sum v_i$, $z=S/2$, $r_i=\|v_i-z\|^2$. Each index belongs to the five positive weights $t_i=(1-x_i)/2$ at some endpoint $x$. At that endpoint (4), before its last maximization, gives

$$
 B\le1+\frac{(1-2t_i)^2}{(1-t_i)^2}r_i,\qquad r_i\ge B-1>B/4 .
$$

If all pair errors were $B$, expansion on $\sum f_i=0$ would give

$$
 2\Big\|\sum f_i v_i\Big\|^2=\sum_i(4r_i-B)f_i^2,
$$

impossible for a map from a five-dimensional space into $\mathbb R^4$. Fix a pair $i,j$ of strict excess.

Start the six-index moment construction separately at each endpoint. For the random affine point $Z'$ there, $u=\mathbb E\|Z'\|^2\ge112/39$ and the average cost is at most $16(4-u)/(16-u)$. Strict decrease forces $u=112/39$ and the strict pair has omission probability zero. The starting endpoint has positive mass, since the auxiliary law used for mixing has moment at least three. At equality the sum of squares for this pair, with $s=Z'_i+Z'_j$, must vanish,

$$
 \mathbb E\left[\frac{13}4\Big(s-\frac{20}{13}\Big)^2+
 \sum_{l\notin\{i,j\}}\left(Z'_l-\frac{4-s}4\right)^2\right]=0 .
$$

Thus both endpoints have the four outside coordinates $8/13$, and the two remaining coordinates are $1,7/13$ in opposite orders. Subtracting the endpoint equations gives $v_i=v_j$. Each endpoint permits only this pair to have zero omission probability. Each index is fractional at one of the endpoints, so for the corresponding law $\mathbb E[Z'_l(1-Z'_l)]>0$, using the nonnegative individual expected deficits of the auxiliary law. Equality in the cost bound therefore forces every column to be unit.

We have $q=3$ and $b=(1,0,0,0,0)$ up to order. The combined weights on the five types are $3/13,5/26,5/26,5/26,5/26$, precisely $t^*$. Again $Wh=2Z$, $Wt^*=Z$ with $Z=S/2$, giving (14).

## 8. Rigidity of the five columns and the remaining members

The five columns in (14) have a unique Gram matrix. Indeed set $r_i=\|W_i-Z\|^2$ and $R_0=\sum t_i^*r_i$. The weighted row used in (5) now reads

$$
 e_i r_i+R_0=B(1-t_i^*),\qquad
 R_0\left(1+\sum_i t_i^*/e_i\right)=B\sum_i t_i^*(1-t_i^*)/e_i .
$$

Since $e_i>0$, this determines all $r_i$. Off the diagonal the centered products are $(B-r_i-r_j)/2$, and $\sum_i(W_i-Z)=Z$, so the centered Gram matrix determines the original one. The model in §1 satisfies (14). Indeed $V\theta=0$ gives $Vh=2Vt^*$ and $V\mathbf1=6Vt^*$, and (3) gives each pair cost by binary choices, using complements for $q=3$. Thus after an orthogonal change of coordinates $W=V$. In particular binary choices already realize $B$ in the retained groups, proving the upper bound.

For any additional member $w$ write $w=V\alpha$ in unique affine coordinates, $\sum\alpha_i=1$. Set $g_i=A_i\alpha_i$ and $s=1-\|w\|^2=\sum_i(1-\alpha_i)g_i\ge0$. Select $w$, the counts $b$, and one extra copy from each group in a set $I$ of size $q-1$. Substituting $y=\alpha+\mathbf1_I$ into (3) gives

$$
 \sum_{i\in I}g_i\ge s/2\qquad(|I|=q-1).
\tag{18}
$$

For $q=2$ all $g_i\ge s/2$, hence $\alpha$ is a probability vector and $s\ge2s$ since $\sum(1-\alpha_i)=4$. Thus $s=0$ and strict convexity of the ball makes $w$ a column.

For $q=3$ every maximizing choice satisfies $e_i\le1/4$. Indeed write $k=5l+3+j$ with $0\le j\le4$. Then $4d_i\le4(3l+2+j)\le15l+10+3j=D$ whenever $j\le3l+2$. The only exceptions to this inequality in the range are $k=6,7$, where $q=3$ does not maximize.

Suppose $\alpha_h=-a<0$. Then (18) gives $g_j\ge s/2-g_h>0$ and $\alpha_j\ge a e_j/e_h$ for $j\ne h$. Summing yields $1+a\ge a(1-e_h)/e_h\ge3a$, so $a\le1/2$. For each $j\ne h$, the three indices outside $h,j$ have total $\alpha$-mass at least $a(1-e_h-e_j)/e_h\ge2a$, whence $\alpha_j\le1-a$. Consequently

$$
 s\ge(1+a)g_h+(3-a)(s/2-g_h)
   =s+(1-a)(s/2-2g_h)>s,
$$

a contradiction. Thus $\alpha$ is a probability vector here too.

If $s=0$, strict convexity again applies. If $s>0$ a zero coordinate would force the other four $g_j\ge s/2$ and hence $s\ge3s/2$. Thus every $\alpha_i>0$. By pairing, any four $g_i$ sum to at least $s$. Their average over the omitted index with probabilities $\alpha_i$ equals $\sum(1-\alpha_i)g_i=s$. All five four-term sums coincide, so the $g_i$ coincide and $\alpha=e$. This gives $w_*=Ve$.

Two such members together with $b$ and one binary addition would give by (3) the squared norm $B-8/(H-9)=1<B$. With a single exception and integer residual counts $y$ of sum two, use $x^0=(\mathbf1+e)/2$ to get

$$
 V(b+y)+Ve=V(y-(\mathbf1-x^0))=-V((\mathbf1-y)-x^0).
$$

Now $\mathbf1-y$ has sum three, so (3) gives squared norm at least $B$ even for signed residuals. The exception belongs to the ball by convexity. All other selections are covered directly by (3), and the kernel of $V$ gives exactly (2). This proves necessity and sufficiency.

### Explicit multiplicities

When $b$ is constant the five counts are equal, each at least $b_1+1$, and the optional exception for $q=3$ is zero. Otherwise put $n_i=3b_i+q-1$. The two values of $n_i$ differ by three and are coprime, so the integer kernel is generated by $n$. Without an exception the counts are $t n$ for integers $t\ge1$. With an exception the counts are $2b+\mathbf1+t n$ for integers $t\ge0$, since $2b+\mathbf1+e=2k\theta$ for $q=3$ and subtracting $n$ gives negative entries.

At $k=4$ these are $(5,2,2,2,2)t$ or $(3,1,1,1,1)+(5,2,2,2,2)t$ with one $-v_1/2$ in the second case, recovering [Pinasco's eight-index example](https://arxiv.org/pdf/2611.39059v1#page=11) at $t=0$. At $k=5$ the two ordinary patterns are positive multiples of $(1,1,4,4,4)$ and $(2,2,2,5,5)$. The exceptional pattern is $(1,1,1,3,3)+t(2,2,2,5,5)$ with one $Ve$, including a length-ten family at $t=0$. $\square$
