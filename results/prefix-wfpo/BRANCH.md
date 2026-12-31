# A common fractional improvement above 0.135568

Let $\varepsilon_*$ be the infimum of universal constants for the prefix-JR and additive weak fractional Pareto question of [Becker and Frank, §7](https://arxiv.org/pdf/2612.35194v1#page=18). We prove
$$
 \boxed{\displaystyle
 \varepsilon_*\ \ge\
 \max_{0<x<1}\left(\frac{x}{1-e^{-x}}-1\right)(1-x)>0.135568 .}
 \tag{1}
$$
A single committee size suffices. The function in (1) gives the limiting obstruction on the family below. It need not be the optimal universal constant.

The exact incompatibility of justified representation (JR) and weak fractional Pareto optimality at one size is due to [Jin, Liu and Tao, Theorem 1 and Example 1](https://arxiv.org/pdf/2608.01830v2#page=10). We retain their local and global supports and copies. The local candidates here are defined by subset membership, a device also used by [Becker and Frank, §6](https://arxiv.org/pdf/2612.35194v1#page=15) for a different impossibility. The key to our estimate is a tree of possible global supports. It controls how often a committee can exploit the same high-weight voters, while still forcing representation of almost everyone.

## 1. The profile and the comparison

Use a complete $n$-ary tree of height $h\ge1$. At each of its $m=n^h$ leaves put an identical block of $v$ voters. All $N=mv$ voters have equal mass. Write $q=2^h$ and choose $n$ a multiple of $q$. The committee size is $k=N/q$, so $q$ is the quota.

Every support described below has $k$ distinct candidate copies. A voter approves exactly those candidates whose supports contain her.

* **Local supports.** Each block has a nonempty family of supports of size $K>q$ within that block, with every voter in the block belonging to the same positive number of local supports. We specify these families in §4.
* **Global supports.** At a leaf, a choice is any one voter there. At an internal node, a choice is the union of choices from any two distinct children. Use all choices at the root as global supports. Each contains $q$ voters.

At size $k$, JR requires that no $q$ unrepresented voters have a common approval. For an integral JR committee $W$ we seek a fractional committee with entries in $[0,1]$ summing to $k$ that increases every voter's number of approved winners by at least a specified amount. Write $G(W)$ for the largest such common gain.

Take arbitrary nonnegative voter weights $p_i$ not all zero. Scale them so that the maximum weight of any support is one. Write $P=\sum_i p_i$ and let $p(W)$ denote the total weight of the selected supports, counting occurrences. By averaging the local support weights separately in each block, we have $P\le N/K$. Finite minimax gives
$$
 G(W)=\min_p\frac{k-p(W)}{P}. \tag{2}
$$
Indeed the rows are voters and the columns are supports. A column plays all $k$ copies of its support, with payoffs equal to the voters' utility changes from $W$. For a voter distribution $p/P$ this gives maximum weighted gain $(k-p(W))/P$. Every fractional committee gives a column mixture by dividing its total mass on each support by $k$, and conversely we can put the probability of each column on every copy of that support.

## 2. The tree estimate

Let $u$ be the number of unrepresented voters, and set $\xi=h/n$. Then
$$
 u\le \xi N. \tag{3}
$$
Call a node available if its subtree admits a choice of unrepresented voters. The root is unavailable by JR. An unavailable internal node has at most one available child. At height zero an unavailable node contains no unrepresented voters. By induction the fraction unrepresented in an unavailable node of height $a$ is at most $1/n+(a-1)/n=a/n$ for $a\ge1$.

For the weights in (2), let $M(D)$ be the maximum weight of a choice at node $D$. This is the largest voter weight at a leaf, and the sum of the two largest child maxima at an internal node. Mark one child with largest maximum at each internal node, breaking ties arbitrarily. Every unmarked child has maximum at most half the parent's. A leaf is exceptional if the path to it uses a marked child. At most $\xi m$ leaves are exceptional by the union bound over levels. In every other leaf each voter has weight at most $1/q$, since $M(\mathrm{root})\le1$.

Let $R$ count voter occurrences from exceptional leaves in the selected globals, with multiplicity. Their **total weight** in these globals is at most
$$
 2R/q . \tag{4}
$$
To see this, follow a single global choice down from the root. Stop at each first node where its pair of children includes the marked child. A stopped node of height $a$ has maximum at most $2^a/q$, because the path down to it has avoided all marks. Its selected subtree contains $2^{a-1}$ voters in the marked child alone, all exceptional. The stopped subtrees are disjoint and contain every exceptional occurrence in this global. Charge their full weights to the exceptional occurrences in the marked children and sum over all selected globals.

## 3. Accounting for local and global selections

Write $\ell_B$ for the number of local selections in block $B$, $U_B$ for the number of distinct voters they cover and $L=\sum_B\ell_B$. Define
$$
 S=\sum_B(U_B-q\ell_B).
$$
The $k-L$ selected globals contain $q(k-L)$ voter occurrences. At least $\sum_B(v-U_B)-u-\xi N$ are needed in nonexceptional blocks to represent voters missed there by the locals. Therefore
$$
 0\le R\le S+2\xi N. \tag{5}
$$

All selected candidates together have $N+(K-q)L$ voter occurrences. In the nonexceptional blocks charge the first occurrence of each distinct voter to $P$. This accounts for at least $N-u-\xi N$ occurrences. Charge each further occurrence in those blocks at most $1/q$. A selected local in an exceptional block has weight at most one, hence at most $K/q$ for its $K$ occurrences. Only the $R$ exceptional global occurrences require the doubled price in (4). Thus
$$
 p(W)\le P+\frac{(K-q)L+R+2\xi N}{q}. \tag{6}
$$

Suppose for some positive integer $t$ and numbers $U_t,\Delta$ we have
$$
 U_B\le U_t+\Delta(\ell_B-t),\qquad
 \Delta<q<K,\qquad \lambda=\frac{K-q}{q-\Delta}\ge1. \tag{7}
$$
Put $s=U_t-qt$. Then $S\le ms-(q-\Delta)(L-mt)$. By (5),
$$
 (K-q)L+R
 \le m[(K-q)t+\lambda s]+2\lambda\xi N-(\lambda-1)R
 \le m[(K-q)t+\lambda s]+2\lambda\xi N.
$$
Substitution in (6) and (2) proves
$$
 G(W)\ge
 \left(\frac Kq-1\right)\left(1-\frac{Kt}v\right)
 -\frac{K\lambda s}{qv}
 -\frac Kq(2\lambda+2)\xi . \tag{8}
$$
Indeed subtract the right side of (6) from $k$ and divide by $P$. To use $P\le N/K$, take the coefficient of $1/P$ after separating the term $-1$. If that coefficient is negative the claimed bound is below zero and $W$ itself suffices.

## 4. Choosing the blocks

Fix $0<x<1$ and take a sufficiently large integer $d$. There are $d^2$ labels. For each $d$-element subset of the labels put $r$ voters of that type in every block. A local support is all voters in one block whose type contains a particular label. Let
$$
 v_0=\binom{d^2}{d},\qquad K_0=v_0/d,\qquad t=\lfloor xd\rfloor,\qquad
 V_j=v_0-\binom{d^2-j}{d}\quad(0\le j\le d^2).
$$
Extend $V_j$ constantly at $v_0$ for $j>d^2$, interpreting a binomial with too small a nonnegative upper argument as zero. In (7) take
$$
 v=rv_0,\quad K=rK_0,\quad U_t=rV_t,\quad
 \Delta=r(V_{t+1}-V_t).
$$
Indeed $\ell_B$ choices cover at most $rV_{\ell_B}$ voters, since repeats cannot help. The successive differences of $V_j$ are nonincreasing by Pascal's identity. This proves the affine bound also for $\ell_B<t$.

With $d$ fixed take $q=2^h$ tending to infinity and set $r=\lceil tq/V_t\rceil$. Thus $0\le s<V_t$, $s/v\to0$, and
$$
 q/K\to\alpha_d=\frac{V_t}{tK_0},\qquad
 \Delta/K=\frac{V_{t+1}-V_t}{K_0}.
$$
As $d$ tends to infinity,
$$
 \frac{V_t}{v_0}\to 1-e^{-x},\qquad \alpha_d\to\alpha=\frac{1-e^{-x}}x,\qquad
 \frac{\Delta}K\to e^{-x}.
$$
For the first limit the proportion missing all $t$ labels is
$\prod_{j=0}^{d-1}(1-t/(d^2-j))$. The sum of the subtracted terms tends to $x$ and the sum of their squares tends to zero. For the third limit use
$(V_{t+1}-V_t)/K_0=(1-V_t/v_0)d^2/(d^2-t)$.

The average of $e^{-u}$ on $[0,x]$ is $\alpha$. Strict decrease and strict convexity give
$$
 e^{-x}<\alpha<(1+e^{-x})/2<1 .
$$
Thus (7) holds for every sufficiently large $d$, then every sufficiently large $h$ depending on $d$, and $\lambda$ stays bounded in these successive limits. First take $n$ arbitrarily large through multiples of $q$ in (8), then $h$ arbitrarily large and finally $d$ arbitrarily large. The error terms vanish and $Kt/v=t/d\to x$. Since every ranking whose prefixes meet JR must pass through some $W$ at this size, this proves the first inequality in (1).

The function in (1) extends continuously with value zero at both endpoints and is positive inside. It is strictly concave. Indeed for $F(x)=x/(1-e^{-x})$ one has $F'>0$ and
$$
 F'(x)-F''(x)=\frac{1-2xe^{-x}-e^{-2x}}{(1-e^{-x})^3}>0
$$
by $\sinh x>x$. Hence $(1-x)F''(x)-2F'(x)<0$. To check the numerical lower bound, use $x=519/1000$ and replace $e^{-x}$ by the lower Taylor sum through degree nine. This gives a rational value greater than $0.135568$.

## 5. The limiting value for these profiles

We give a JR committee for which the upper bound on common gain has the same limit. In every block choose the same $t$ distinct local labels. For each block exactly $v-U_t$ voters remain. Because $n$ is even, partition the leaves into groups of $q$ leaves that form valid global choices of leaves. This is done recursively, pairing children in each node and matching the lists of groups from the two children of each pair one to one, starting with single leaves. For each group use $v-U_t$ global candidates covering the remaining voters exactly once, in any order within each block. This uses $mt+(v-U_t)m/q=k-ms/q\le k$ seats. Fill any remaining seats arbitrarily. Everyone is represented, so JR holds.

Let $Y$ count the chosen labels in a uniformly random voter type in a block. Write $p_0=\Pr(Y=0),p_1=\Pr(Y=1),\ z=t/d$ and $a=q/K$. Set
$$
 d_0=\frac{(1-a)(1-z)}{p_0},\qquad
 d_1=\frac{(1-a)z}{p_1},\qquad
 d_j=0\quad(j\ge2).
$$
These values lie in $[0,1]$ for sufficiently large $d$ and then $h$. Indeed $p_0\to e^{-x}$ and
$p_1/p_0=td/(d^2-t-d+1)\to x$. The limiting values for $d_0,d_1$ are $(1-\alpha)(1-x)e^x$ and $(1-\alpha)e^x$, both strictly below one because $\alpha>1-e^{-x}$.

Give each voter with $Y=j$ weight $(1-d_j)/q$. Every global has weight at most one. Each local support has weight exactly one. To see this, $\mathbb E[d_Y]=1-a$ and $\mathbb E[Yd_Y]=(1-a)z$ with $\mathbb E[Y]=z$. By symmetry among the $t$ chosen labels, conditioning on presence of one particular chosen label gives conditional mean $1-a$ for $d_Y$. The same follows for every other label by subtracting from $d\mathbb E[d_Y]$ and using symmetry among the remaining labels. Therefore each local support has weight $Ka/q=1$, and $P=N/K$.

Before filling extra seats, there is one occurrence per voter plus $m(Kt-U_t)$ excess occurrences, all at voters with $Y\ge2$ and thus of weight $1/q$. The extra seats cannot decrease this weight. By (2) the common gain for this particular committee is at most
$$
 \frac{k-N/K-m(Kt-U_t)/q}{N/K}
 =\left(\frac Kq-1\right)\left(1-\frac{Kt}v\right)+\frac{Ks}{qv}.
$$
The upper and lower estimates converge to the same value in the successive limits of §4. Thus (1) describes the supremum of those limiting values, with no need for a uniformity assumption in $x$. The [finite checks](branch.py) test the stopped-subtree count and give rational parameter examples.

## 6. One fully specified finite choice

The numerical inequality can also be obtained without taking any limit. Choose
$$
 d=10^9,\quad z=x=519/1000,\quad t=zd,\quad
 h=d^2+40,\quad q=2^h,\quad n=hq,\quad r=\lceil tq/V_t\rceil .
$$
Then $\xi=1/q<10^{-12}$ and $s/v<1/r\le1/(t2^{40})<10^{-12}$ since $V_t\le2^{d^2}$. Put $w=dt/(d^2-d+1-t)$ and write $T_j(y)=\sum_{i=0}^j(-y)^i/i!$. From $-a/(1-a)\le\log(1-a)\le-a$ for $0<a<1$, applied to the product in §4,
$$
 0.59511536<T_9(w)\le e^{-w}\le p_0\le e^{-z}\le T_{10}(z)<0.59511537 .
$$
Consequently
$$
 0.7801245<q/K=(1-p_0-s/v)/z<0.7801246,\qquad
 0.595<\Delta/K=p_0/(1-z/d)<0.596.
$$
In particular $1<\lambda<2$. Substituting in (8) gives
$$
 G(W)\ge (1/0.7801246-1)\,0.481-8\cdot10^{-12}/0.7801245>0.135568 .
$$
All decimals in this estimate are exact rationals. The large parameters specify an election by its incidence rule. The checks use only the displayed bounds and small test trees.
