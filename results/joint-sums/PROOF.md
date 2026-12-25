# What joint order of partial sums detects

[Question and sources](README.md) · [Lean counterexample](../../lean/JointSums.lean) · [Exact checks](verify.py)

For independent variables $X_i$ with the same law on $[0,\infty)$, write
$$
S_k(w)=\sum_{j=k}^n w_jX_j,\qquad
R(w)=(S_n(w),S_{n-1}(w),\ldots,S_1(w)).
$$

The usual stochastic order $A\le_{\rm st} B$ of random vectors requires
$\Pr(A\in D)\ge\Pr(B\in D)$ for every Borel lower set $D$. Indeed the indicator of the complement is increasing. Conversely, integrating level-set probabilities gives the expectation comparison for every bounded increasing Borel function. A lower orthant is one such lower set.

The [question in (6.2)](https://arxiv.org/pdf/2511.00764v2#page=26) takes two decreasing nonnegative vectors $\eta,\theta$ of equal total weight. It assumes that the sum of the first $k$ entries of $\theta$ does not exceed the corresponding sum of $\eta$ for each $k$. For a nondegenerate distribution $F$ with $F(0-)=0$ and $x\mapsto1-F(1/x)$ concave on $(0,\infty)$, must $R(\eta)\le_{\rm st}R(\theta)$ hold?

## An exact counterexample with two variables

Take $d=1/10000$ and the continuous distribution
$$
G(t)=\frac12\frac{t}{t+d}+\frac12\frac{t}{t+1}\quad(t\ge0),
\qquad G(t)=0\quad(t<0).
$$
This is a mixture of the laws of $c(U^{-1}-1)$ for $c=d,1$, where $U$ is uniform on $(0,1]$. Each variable in the sample is drawn independently from the mixture. For $c>0$ the inverted tail $K_c(x)=cx/(1+cx)$ is concave, since
$$
K_c(z)+\frac{c(x-z)}{(1+cz)^2}-K_c(x)
=\frac{c^2(x-z)^2}{(1+cz)^2(1+cx)}\ge0 .
$$
The average of the two inverted tails is concave as required.

Set $\eta=(3/4,1/4)$ and $\theta=(2/3,1/3)$. These weights satisfy all the strict inequalities in the paper's two-variable reduction. For independent $X,Y$ with distribution $G$, use the lower orthant
$$
D=(-\infty,1/100]\times(-\infty,1],\qquad
P_a=\Pr\{(aX,aX+(1-a)Y)\in D\}.
$$
Here $X$ is the last variable in the original ordering. The proposed order requires $P_{1/4}\ge P_{1/3}$.

For $a=1/4$, membership forces $X\le1/25$ and $Y\le4/3$, since $X$ is nonnegative. For $a=1/3$, the bounds $X\le3/100$ and $Y\le297/200$ suffice because $1/100+(2/3)(297/200)=1$. By independence,
$$
P_{1/4}\le G(1/25)G(4/3)=\frac{169734629}{417071278},
\qquad
P_{1/3}\ge G(3/100)G(297/200)=\frac{374995438191}{915325999364}.
$$
Subtracting gives
$$
P_{1/3}-P_{1/4}\ \ge\
\frac{518653867193801071}{190878092170685333596}>\frac{27}{10000}.
$$

Thus the joint assertion fails, even though both one-dimensional stochastic comparisons hold. The first follows by using the same nonnegative $X$ with the two coefficients. The last follows from [Zeng et al., Theorem 2.4](https://arxiv.org/pdf/2511.00764v2).

## One law for every positive weight vector

**Theorem.** Suppose $F$ is continuous and strictly increasing on $(0,\infty)$, has $F(0)=0$, and is slowly varying at zero in the sense that
$$
\lim_{u\downarrow0}\frac{F(cu)}{F(u)}=1\qquad(c>0).
$$
For any two **strictly positive** weight vectors of the same length, without any sorting requirement,
$$
R(a)\le_{\rm st}R(b)\quad\Longleftrightarrow\quad a_i\le b_i\text{ for every }i.
$$
Even testing only lower orthants is sufficient.

For a concrete member of the paper's class take
$$
F(x)=\frac1{1+\log(1+1/x)}\quad(x>0),\qquad F(x)=0\quad(x\le0).
$$
The two endpoint limits are 0 and 1. Slow variation follows from $\log(1+1/(cu))=\log(1/u)-\log c+\log(1+cu)$. The inverted tail is the composition of the increasing concave functions $\log(1+x)$ and $v/(1+v)$. Hence this one absolutely continuous distribution gives **incomparable** reverse partial sums for all distinct positive equal-total vectors, in every dimension.

**Proof.** If $a_i\le b_i$ for every $i$, taking the same sample for both gives the order pathwise. For necessity, the marginal $S_n$ already forces $a_n\le b_n$ by strict increase of $F$. For $k<n$ write $m=n-k$ and $p_w(u)=\Pr(S_{k+1}(w)\le u)$. We have
$$
\prod_{j>k}F\left(\frac{u}{mw_j}\right)\le p_w(u)\le
\prod_{j>k}F\left(\frac{u}{w_j}\right).
$$
The lower bound puts each summand below $u/m$, while the upper bound uses nonnegativity. Both sides are asymptotic to $F(u)^m$ independently of the weights.

Fix $t>0$ and take $0<u<t$. Independence of $X_k$ from the later variables gives
$$
F\left(\frac{t-u}{w_k}\right)p_w(u)
\le\Pr\{S_{k+1}(w)\le u,\ S_k(w)\le t\}
\le F\left(\frac{t}{w_k}\right)p_w(u).
$$
This event tests only two coordinates of the path. If only finite orthants are tested, send the remaining upper bounds to infinity. Divide the probability by $F(u)^m$ and send $u$ down to zero. The limit is $F(t/w_k)$. The lower-set inequality therefore implies $F(t/a_k)\ge F(t/b_k)$, forcing $a_k\le b_k$.

The argument also applies to upper sums on a finite partially ordered index set. To recover $w_i$, require each sum indexed by a strict successor of $i$ to be at most $u$. If there are $m>0$ such indices, this event contains the box with each successor term at most $u/m$ and lies inside the box with each at most $u$. Their total contribution to the sum at $i$ is at most $mu$. Use $t-mu$ in the lower bound. For a maximal element use its marginal. This proves the same equivalence.

## Why the weight restriction matters

A common zero coordinate can be deleted, since it only duplicates a partial sum or introduces an initial zero. When the supports differ, the equivalence above can fail. For instance $\eta=(1,0)$ and $\theta=(1/2,1/2)$ do satisfy the proposed joint order for every law in the source class. Indeed the scalar comparison gives
$$
(0,X_1)\le_{\rm st}(0,(X_1+X_2)/2)
\le_{\rm st}(X_2/2,(X_1+X_2)/2).
$$
The second inequality is pathwise. More generally the same argument works whenever $\eta$ concentrates the total weight on its first coordinate.

The two-variable counterexample is proved in Lean. The general equivalence, its extension to partially ordered indices and the boundary discussion are written proofs.
