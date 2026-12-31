# A positive lower bound at one committee size

Let $\varepsilon_*$ denote the infimum of constants that work for all approval profiles in the prefix-JR and additive weak fractional Pareto question of Becker and Frank, [§7](https://arxiv.org/pdf/2612.35194v1#page=18). Then
$$
 \varepsilon_* \ \ge\ \frac{21}{296}.
$$
In fact this much is necessary in the limit even for a single committee size, with no ranking requirement. We show that the bound is asymptotically exact for the examples below. Its optimality over all profiles is open.

Jin, Liu and Tao, [Theorem 1 and Example 1](https://arxiv.org/pdf/2608.01830v2#page=10), already show that exact weak fractional Pareto optimality can fail at a single size under JR. We use their architecture with groups, a symmetric design inside each group, arbitrary smaller supports across the electorate, and copies. We change the design and give a quantitative argument using an arbitrary vector of voter weights. This permits all groups to contribute at once, including when a few voters belong to most of the selected supports.

## The profile

Choose an arbitrarily large multiple $g$ of eight with $g>21$. There are $n=37g$ voters, in $g$ groups of 37, and $k=n/8$ seats. Each candidate is specified by its set of supporters, and there are $k$ distinct copies of every support below.

* In each group the 37 local supports are the translates modulo 37 of
$$
 S=\{1,7,9,10,12,16,26,33,34\}.
$$
* The global supports are all sets of eight voters in the electorate. They may also lie in just one group.

Here $S$ is the classical quartic-residue difference set. Only the following directly verifiable facts are needed. Each nonzero residue occurs twice among the 72 ordered differences of distinct members of $S$. For instance multiplication by $S$ permutes $S$, and the four disjoint cosets $S,2S,3S,6S$ cover the nonzero residues. The numbers of differences equal to $1,2,3,6$ are each two. Hence each voter belongs to nine local supports, each pair of voters in the same group belongs to two, and two distinct local supports in the same group meet in two voters. These counts refer to support types before copying.

## What JR forces

Fix any integral JR committee $W$ of size $k$. At most seven voters are unrepresented, since any eight share an approval and form a quota. Let $a$ be the number of selected local candidates. For group $B$ let $j_B$ count its selected locals and $e_B$ count their repeated incidences, namely $9j_B$ minus the number of voters they cover. Write $e=\sum_B e_B$. The number of repeated incidences in the whole committee is at most
$$
 9a+8(k-a)-(n-7)=a+7.
$$
In particular $e\le a+7$. Also $e_B\ge 2(j_B-1)$, since each local after the first repeats at least two incidences. If $j_B\ge3$ then $e_B\ge 3j_B-4$. Indeed, if there are distinct supports take two of them first. Each further support meets their union in at least three voters, as at most two distinct supports can share the same pair. A copy of either initial support meets the union in nine. If all are copies of one support, the inequality holds as well.

Put
$$
 R_B=37-9j_B+2\,\mathbf 1_{\{j_B\ge2\}}.
$$
The preceding counts give
$$
 R_B+7(e_B-j_B)\ \ge\ 21 .
 \tag{1}
$$
For $j_B=0,1,2$ the left side is at least $37,21,21$, respectively. For $j_B\ge3$ it is at least $11+5j_B$.

## Scores against arbitrary weights

Take any nonzero nonnegative voter weights. Scale them to make the largest support score one, where $\sigma(C)=\sum_{i\in C}w_i$ for a support $C$. This scaling exists because every voter belongs to a support. Let $T_B=\sum_{i\in B}w_i$ and $\Delta_B=37/9-T_B$. Summing the 37 local constraints yields $\Delta_B\ge0$. For $i\in B$, the nine local constraints through $i$ give
$$
 7w_i+2T_B\le9,\qquad w_i\le1/9+2\Delta_B/7.
 \tag{2}
$$
In particular $T=\sum_i w_i\le 37g/9$.

Let $t$ be the eighth largest voter weight. The global constraints give $t\le1/8$. At most seven voters lie in $H=\{i:w_i>t\}$. For every global support $D$,
$$
 1-\sigma(D)\ \ge\
 \sum_{i\in D}(t-w_i)_+ + (1-8t)\,\mathbf 1_{\{D\cap H=\varnothing\}} .
 \tag{3}
$$
Indeed, the sum of all excesses $(w_i-t)_+$ is at most $1-8t$ by applying the global constraint to the eight largest weights. On supports avoiding $H$, no excess is used.

There are at least $21g/8-14$ selected globals avoiding $H$. To see this, the total number of global incidences at $H$ is at most
$$
 |H|+a+7-e\le 14+2g-a,
$$
because beyond a first incidence per voter, repeats contributed by globals number at most $a+7-e$ and $e\ge 2(a-g)$. Subtract from $k-a$.

If $t\le1/9$, the globals avoiding $H$ alone contribute total score deficit at least $(21g/8-14)/9$. For the rest of this estimate suppose $t>1/9$. Call a group good if all its voters are represented and none is in $H$. At most 14 groups are not good.

For a good group $B$, add the deficits $1-\sigma(C)$ of its selected locals and the terms $(t-w_i)_+$ assigned to voters of $B$ from all selected globals in (3), with multiplicities. If $u_i$ denotes the number of selected candidates approved by $i$, the sum is
$$
 \begin{aligned}
 j_B(1-9t)+\sum_{i\in B}u_i(t-w_i)
 &= (37-9j_B)(t-1/9)+\Delta_B\\
 &\quad+\sum_{i\in B}(u_i-1)(t-w_i).
 \end{aligned}
$$
Every term in the last sum is nonnegative. When $j_B\ge2$, two different voters in the intersection of two selected local supports each contribute at least $t-1/9-2\Delta_B/7$ by (2), including when two copies of the same support are selected. Thus in all cases the contribution is at least $R_B(t-1/9)$.

For every group $e_B-j_B\ge-1$, and the sum over all groups is at most seven. Consequently the sum over good groups is at most 21. By (1),
$$
 \sum_{B\ \mathrm{good}}R_B\ge21(g-14)-7\cdot21=21g-441.
$$
Adding the two parts of (3) and using nonnegativity on discarded terms gives
$$
 \begin{aligned}
 k-\sum_{C\in W}\sigma(C)
 &\ge (21g/8-14)(1-8t)+(21g-441)(t-1/9)\\
 &\ge (21g-441)/72.
 \end{aligned}
$$
The case $t\le1/9$ already gives this inequality as well.

## One fractional improvement for all voters

Against weights normalized to sum one, the largest possible weighted improvement over $W$ by a fractional committee is exactly $(k-\sum_{C\in W}\sigma(C))/T$. All $k$ copies of a maximum-score support are available to the challenger. The bound above gives a weighted improvement of at least
$$
 \frac{21g-441}{296g}.
$$
By finite minimax, the same lower bound holds for the minimum individual improvement of a single fractional challenger. Explicitly, play the matrix with voters as rows and supports as columns, entry $k\mathbf 1_{\{i\in C\}}-u_i$. A mixture on the columns is feasible by assigning each of the $k$ copies of a support its mixture probability. This proves the claim by letting $g$ grow. Mixing the corresponding challengers also works against a lottery over JR committees at this size.

For sharpness on this family, choose two distinct locals per group. They cover 16 voters per group. Partition the $21g$ remaining voters into eights and add the corresponding globals. The resulting committee has $k$ seats and covers everyone. It gives $39g$ approvals in total. A fractional challenger gives at most $9k$ approvals, so its minimum individual gain is at most $(9k-39g)/(37g)=21/296$. This comparison concerns just size $k$.

There is an explicit challenger attaining the last comparison. In each group $B$ let $P_B$ be the two voters covered by both selected locals. Assign a single copy of each local support $C$ in the group the mass
$$
 \frac{115}{2072}+\frac{|C\cap P_B|}{7},
$$
and assign zero to all other candidates. Each mass is between zero and one. The group total is $37\cdot115/2072+18/7=37/8$. Over the nine supports containing $i$, the sum of $|C\cap P_B|$ is four for $i\notin P_B$ and eleven for $i\in P_B$. The fractional utility is therefore $317/296+\mathbf 1_{\{i\in P_B\}}$, giving each voter exactly $21/296$ more than the indicated integral committee.

In particular, let $d_g$ be the minimum, over size-$k$ JR committees on this profile, of the largest possible minimum individual gain by a size-$k$ fractional challenger. We have proved
$$
 \frac{21g-441}{296g}\le d_g\le \frac{21}{296}.
$$
Thus $d_g\to21/296$ along multiples of eight. The [finite checks](design.py) verify the design, the local counting inequalities and the explicit challenger for every relative shift of the two selected local supports.
