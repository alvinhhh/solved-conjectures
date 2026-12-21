# An exact count and a sharp threshold for the source

[Result and references](README.md) · [Formal statements](../../lean/AnimalCount.lean)

## 1. Sites and row orders

Use the lattice of [Bacher, Definition 3.1](https://arxiv.org/pdf/0906.4536#page=11), with time running to the right. The allowed steps are $(1,1)$, $(1,-1)$ and $(2,0)$. An animal is a finite set of sites containing $(0,0)$ with every site reachable from the origin inside the set. Equivalently, each site other than the origin has an incoming edge from the set. Following incoming edges backwards strictly decreases the first coordinate and must terminate at the origin. Consequently $x-y$ is even at every site.

Fix an integer $d\ge1$. At each site $(x,y)$ with $y\ne0$, require at least $d$ sites strictly to its left in rows $y-1$ and $y+1$ together. The case $d=2$ is [Bacher's acute condition](https://arxiv.org/pdf/2403.08120v5#page=11). The case $d=1$ gives ordinary directed animals. We count site sets once, even if they admit several orders of growth. A reflection is counted separately when it changes the set.

The occupied rows are an interval containing zero, since each edge changes the row by at most one. For an off-axis row call its neighbor toward zero its **parent**. At the first site of the row, nothing in the other neighboring row can be strictly to its left. A path from the origin to such a site would already have crossed the row. Thus the rule is equivalent to having at least $d$ earlier sites in the parent before the first site of each new row. These same sites suffice at every later occurrence.

Number the occupied rows $0,\ldots,w$ from bottom to top, with sizes $p_0,\ldots,p_w>0$. If the source index is $k$, row $j$ has actual ordinate $j-k$. For $j\ne k$ write $\pi_k(j)$ for the index one step closer to $k$. For $c>0$ set

$$
L_d(p,c)=
\begin{cases}
\binom{p+c-d}{c} & p\ge d,\\
0 & p<d.
\end{cases}
$$

**Theorem 1.** The number with these populations and source index $k$ is

$$
R_d(p,k)=\prod_{j\ne k}L_d(p_{\pi_k(j)},p_j).
$$

In particular the total with $n$ sites is

$$
A_d(n)=\sum_{w=0}^{n-1}
\ \sum_{\substack{p_0+\cdots+p_w=n\\p_i\ge1}}
\ \sum_{k=0}^{w}R_d(p,k).
$$

Take $A_d(0)=0$. The term with just one row has empty product one.

**Proof.** For adjacent rows, read their sites in increasing $x$ and write $P$ for parent and $C$ for child. The two rows have opposite parities of $x$, so there are no ties. The first $d$ letters must be $P$. Choosing the child positions after this initial block gives precisely $L_d(p,c)$ orders.

To see that independent choices work, label occurrences in each row from left to right. Start with the source list. Insert rows one at a time in increasing distance from the source, placing the new occurrences in the gaps of the parent list specified by their word. Even if other sites already occupy a gap, we may insert the new occurrences consecutively there. The new row has just one neighbor among the old rows. Thus none of the old pair orders changes.

Now read the resulting list. Place the first source site at $(0,0)$. For each later occurrence in row $y$ let $x_z$ be the last coordinate already placed in row $z$, when it exists. Use

$$
x=\max\{x_y+2,\ x_{y-1}+1,\ x_{y+1}+1\},
$$

omitting missing terms. There is a term from the same row or the parent. All terms have parity $y$ and some term attaining the maximum gives an incoming edge. The coordinates respect every required order, so the new sites satisfy the opening rule.

For each occurrence, the earlier occurrences in its own and neighboring rows are completely specified by the words. These dependencies are acyclic because the insertion procedure has given an order respecting them. Induction along this order proves independence of all arbitrary insertion choices. Conversely, in any actual animal, parity forces each of the indicated lower bounds and an incoming edge forces equality with one of them. Hence the reconstruction recovers the original coordinates. This proves the bijection and the product.

Each animal has a unique interval of occupied rows, total size, source index and population list. At most $n$ rows are occupied. Summing over them gives the formula for $A_d(n)$. In [Lean](../../lean/AnimalCount.lean) the equivalent indexing uses the interval $[-k,w-k]$ itself, with the source fixed at ordinate zero. ∎

**Evaluation without listing compositions.** Let $F_d(p,m)$ count all orders on one side with $m$ additional sites beyond a parent of size $p$. The next row may contain any $c$ of these sites, so

$$
F_d(p,0)=1,\qquad
F_d(p,m)=\sum_{c=1}^{m} L_d(p,c)F_d(c,m-c)\quad(m>0).
$$

Splitting the sites outside the source row between its two sides gives

$$
A_d(n)=\sum_{p=1}^{n}\sum_{j=0}^{n-p} F_d(p,j)F_d(p,n-p-j).
$$

Tabulating the first recurrence for $p+m\le n$ uses $O(n^3)$ integer arithmetic operations and $O(n^2)$ stored integers. This is the calculation in [verify.py](verify.py). The recurrence and cost estimate are written consequences of the formal count.

## 2. Inferring the source from the row sizes

**Theorem 2.** For any realizable population list with at least two rows, choose uniformly among the shapes with that list, allowing every possible source index $K$. Then

$$
\Pr(K=k\mid p)=
\frac{\binom{p_k}{d}}{\sum_{i=0}^w \binom{p_i}{d}}.
$$

For one row the source is forced, including when its size is less than $d$.

**Proof.** Moving the source one row reverses exactly one pair. For adjacent populations $a,b>0$ we have

$$
L_d(a,b)\binom{b}{d}=L_d(b,a)\binom{a}{d}.
$$

To see this, start with a word beginning with $d$ copies of the first letter and mark $d$ occurrences of the second letter. Remove the initial block, change the marked letters to the first kind, and prepend $d$ unmarked letters of the second kind. Keeping the marks gives the inverse operation after switching the roles of the rows. If either size is too small both sides vanish.

Every internal row must contain at least $d$ sites, since at least one child opens from it. An end row with fewer than $d$ sites cannot be the source. Thus the rows with positive weight form one nonempty interval, including the possible singleton case. Along this interval the identity makes $R_d(p,k)/\binom{p_k}{d}$ constant. Normalization proves the claim. ∎

For $d=2$ and $p=(1,3,4,2,1)$, taking the central row as the source gives $2\cdot10\cdot6\cdot1=120$ shapes. The weights are $(0,3,6,1,0)$, so the total is $120\cdot10/6=200$.

## 3. A walk description in the acute case

Write $U,D$ for steps $+1,-1$ on the integer line. A bridge starts and ends at zero. Following [Bacher, §5](https://arxiv.org/pdf/2403.08120v5#page=10), call a walk progressive if the first visit to any height other than 0 and 1 requires two prior visits to one of its neighbors. The initial zero counts as a visit.

**Theorem 3.** For $n\ge2$, the full acute animals with $n$ sites and extreme ordinates $-K,H$ correspond bijectively to progressive bridges of $2n$ steps with prefix $UDU$, minimum $-K$ and maximum $H+1$. Row $y$ has as many sites as there are crossings of the edge $\{y,y+1\}$ away from zero. At size one the unique animal corresponds to $UD$.

**Proof.** First take the ordinary case $d=1$. In each pair word attach each child occurrence to the most recent parent occurrence before it. Preserve the order among children. This produces two ordered lists of children at each source occurrence, one on each side, and one ordered list at each other occurrence.

Visit source occurrences in order. For each, step up from 0 to 1, traverse all its positive branches, step down to 0, then traverse all its negative branches. A branch consists of one step away from zero, recursive traversal of its children in order and the return step. Each site contributes one crossing each way of its own edge. Conversely, cut a bridge starting with $U$ just before each upward crossing from 0 to 1. Each part consists of one positive excursion followed by zero or more negative excursions. First returns uniquely separate the subexcursions. They recover the child lists, hence all pair words and by Theorem 1 the site set.

In a bridge, a first visit to a new extreme other than the initial 1 must be followed immediately by a step inward for the walk to be progressive. Indeed, continuing outward would use a neighbor visited only once. Conversely, after the forced return, reaching that extreme again supplies the second visit needed to extend it. Thus the first occurrence of each noncentral parent has no children, exactly the requirement that its pair word begin with at least two parents whenever there is a child.

Both child lists of the first source occurrence must also be empty. For $n\ge2$ this makes its excursion $UD$ with another $U$ immediately following. Conversely the prefix $UDU$ enforces those two empty lists. The progressive bridge $UDDU$ illustrates why the prefix matters. Its negative branch starts before the second source occurrence. This proves the correspondence. ∎

The [formal equivalence](../../lean/AnimalBridge.lean) uses the ordered labels of outward crossings. It represents the first three steps by the reversed vertex history $[1,0,1,0]$ and stores the remaining destinations. Its argument `n` counts sites beyond the first two, so the remaining walk has $2n+1$ steps.

## 4. When a move toward the middle helps

Let $N_d(n,w,k)$ be the sum of $R_d(p,k)$ over all positive lists of length $w+1$ totaling $n$. We now hold the area and span fixed but allow all populations.

**Theorem 4.** For $2k+1<w$ define

$$
n_* = d(w-1)+2+k+\mathbf{1}_{d=1}.
$$

The difference $N_d(n,w,k+1)-N_d(n,w,k)$ vanishes for $n<n_*$ and is strictly positive for $n\ge n_*$. At $n=n_*$ it equals one if $k=0$ or $d=1$, and $d(d-1)$ otherwise. In particular the acute threshold is $2w+k$. Reflection gives the other half of the comparisons. For the two central rows when $2k+1=w$, reflection gives equality at every area.

**Proof.** Pair rows $i$ and $2k+1-i$ for $0\le i\le k$. Write $a_i\le b_i$ for their populations in sorted order. Pair $k$ is the middle pair under comparison. Write $c_1,\ldots,c_\ell$ for the populations of the remaining rows in order, where $\ell=w-2k-1\ge1$. Group profiles by this data, forgetting only the orientations of the pairs.

Abbreviate $L=L_d$. For $1\le i\le k$ set

$$
D_i =
L(a_i,a_{i-1})L(b_i,b_{i-1})
-L(a_i,b_{i-1})L(b_i,a_{i-1}).
$$

The contribution of the entire group to the difference is

$$
\big[L(b_k,a_k)-L(a_k,b_k)\big]
\left(\prod_{i=1}^k D_i\right)
\big[L(b_0,c_1)-L(a_0,c_1)\big]
\prod_{j=1}^{\ell-1}L(c_j,c_{j+1}).
\tag{1}
$$

To prove (1), give pair $i$ sign $+1$ when its larger entry is on the right and $-1$ otherwise. At the middle pair the difference between root choices equals the first bracket times the sign of pair $k$. Between pairs $i$ and $i-1$, the two edge factors multiply to the first product in $D_i$ when the signs agree, and to the second when they disagree. Summing over the sign at $i$ therefore multiplies by $D_i$ and transfers the sign to pair $i-1$. The last sign sum at pair zero gives the second bracket. If there are equal pairs, first distinguish the two orientations of each artificially. The resulting sum is zero by a zero bracket or determinant. Dividing by the resulting multiplicity still gives zero.

All factors are nonnegative. For $a<b$ and $c>0$, the differences $L(b,a)-L(a,b)$ and $L(b,c)-L(a,c)$ are positive precisely when $b\ge d$. For the first, use the identity in Theorem 2 if $a\ge d$ and the zero case otherwise. For the second, use strict increase of the binomial coefficient in the upper argument.

For $d\le a<b$, the ratio $L(b,c)/L(a,c)$ grows strictly with $c$, since going from $c$ to $c+1$ multiplies the ratio by

$$
\frac{b-d+c+1}{a-d+c+1}>1.
$$

Thus $D_i>0$ when both pairs are unequal and $a_i\ge d$. Otherwise a row of the determinant is zero or two rows or columns coincide. This proves nonnegativity **within each group**, even before summing over the groups.

To contribute positively, the populations must meet the following componentwise minima.

| Positions | Smallest populations |
| --- | --- |
| Each pair $i=1,\ldots,k$ | $(d,d+1)$ |
| Outer pair $i=0$ | $(1,\max(2,d))$ |
| Each unpaired row except the last | $d$ |
| Last unpaired row | $1$ |

Their sum is $k(2d+1)+1+\max(2,d)+(\ell-1)d+1=n_*$. These minima are sufficient, and any excess can be added to the last unpaired row without losing positivity. Below $n_*$ every contribution vanishes. At and above $n_*$ there is a positive contribution and none can cancel it.

At the threshold there is only one contributing group. The identities $L(d,x)=1$ and $L(d+1,x)=x+1$ give $D_i=1$ for $i\ge2$. When $k\ge1$ and $d\ge2$, the middle bracket is $d$, $D_1=d-1$ and all other factors are one. If $k=0$ or $d=1$, every factor present equals one. This proves the claimed first increase. ∎

[AnimalFold](../../lean/AnimalFold.lean) sums the two orientations, [AnimalSign](../../lean/AnimalSign.lean) proves the conditional comparison, and [AnimalSorted](../../lean/AnimalSorted.lean) retains one representative of each contributing group. The files index pairs from the middle outwards. The [threshold proof](../../lean/AnimalThreshold.lean) uses rows $-k,\ldots,k+2+r$ with $r=w-2k-2$. The two source positions there are 0 and 1. [`acute_step`](../../lean/AnimalCount.lean) translates back to the bottom-based index $k$.
