# The four-by-four construction gives a lower bound of three fortieths

Let $\varepsilon_*$ be the infimum of universal additive bounds for weak fractional Pareto optimality of approval rankings satisfying prefix-JR, as in [Becker and Frank, §7](https://arxiv.org/pdf/2612.35194v1#page=18). Then
$$
 \varepsilon_*\ge\frac3{40}.
$$
As in the [37-voter construction](LOWER.md), it suffices to examine a single size. We retain the overall construction of [Jin, Liu and Tao, Theorem 1 and Example 1](https://arxiv.org/pdf/2608.01830v2#page=10), who proved the strict incompatibility of JR and weak fractional Pareto optimality at one size. We change the local supports, and bound the shortfall of every JR committee against arbitrary voter weights.

Fix any multiple $g>12$ of five. Put $n=16g$ and $k=16g/5$. There are $g$ blocks, each consisting of the 16 cells of a four-by-four array, one voter per cell. Each support below has $k$ distinct candidate copies, approved exactly by the voters in that support.

* In each block, take the 16 local supports $S_{ab}$, one for each cell $(a,b)$. This support contains everyone in row $a$ or column $b$ except $(a,b)$ itself.
* Take as global supports all sets of five voters, including those entirely in a single block.

Let $d_g$ be the minimum, over size-$k$ integral JR committees on this profile, of the greatest common utility gain attainable against the committee by a size-$k$ fractional challenger. We prove
$$
 \frac{3(g-12)}{40g}\le d_g\le\frac3{40}.
 \tag{1}
$$
The limit yields the asserted universal lower bound. Equality of $\varepsilon_*$ to either available endpoint is not established.

## The local design

Each support has six cells and each cell belongs to six supports within its block. Two distinct supports intersect in exactly two cells. For centers in one row the remaining two cells of the row form the intersection, and likewise for columns. For centers in different rows and columns the two other corners of their rectangle form the intersection. Since the relation is symmetric, each pair of cells is also in exactly two supports. In particular three different supports cannot all share a pair.

Fix any size-$k$ JR committee $W$. Since any five voters have a common approval and the quota is five, the number $u$ of unrepresented voters is at most four. For a block $B$, let $\ell_B$ be its number of selected local copies, $U_B$ their union size, and $s_B=U_B-5\ell_B$. We have $U_B\le4\ell_B+2$ because each local after the first meets the first in at least two cells. The maximum possible union sizes at counts zero through three are bounded by $0,6,10,13$, respectively. The last bound follows by inclusion-exclusion for three distinct supports, and repeated copies only reduce the union. Since $U_B\le16$, these inequalities give
$$
 s_B\le 0,1,0,-2,-4
 \quad\text{at counts }0,1,2,3,\ge4\text{ respectively}.
$$
If $t$ globals are selected, then $16g-u\le\sum_B U_B+5t$, so $\sum_B s_B\ge-u$.

## A price bound for the global supports

Give the voters arbitrary nonnegative weights $p_i$, not all zero, scaled so that the greatest support weight is one. For every support $S$ let $\delta(S)=1-p(S)$, where $p(S)=\sum_{i\in S}p_i$. Put $P=\sum_i p_i$ and $D=\sum_{S\in W}\delta(S)$, counting selected copies. Summing the local constraints gives $P\le8g/3$. We show $D\ge(g-12)/5$.

Let $\theta$ be the fifth largest weight. Then $\theta\le1/5$. Write $H=\{i:p_i>\theta\}$, $h=|H|\le4$, $w_i=p_i-\theta$ on $H$ and $q_i=\theta-p_i$ elsewhere. The global constraint on the five heaviest voters gives
$$
 \beta=1-5\theta-\sum_{i\in H}w_i\ge0.
$$
For each global $G$ we have the identity
$$
 \delta(G)=\beta+\sum_{i\in H\setminus G}w_i+\sum_{i\in G\setminus H}q_i .
$$
Write $d_i$ for the number of selected globals including $i$ and $R=\sum_{i\in H}d_i$. At least $16g-h-u$ voters outside $H$ are represented. Thus
$$
 16g-h-u\le\sum_B U_B+5t-R\le 4(k-t)+2g+5t-R .
$$
It follows that $t-R\ge Z=6g/5-h-u>0$. Both $t$ and every $t-d_i$ for $i\in H$ are at least $Z$. The total global deficit is therefore at least
$$
 (1-5\theta)Z+\sum_{i\notin H}d_i q_i .
$$

Call a block regular when it misses $H$. At most $m\le h$ blocks are exceptional, where $m$ counts them. In each regular block let $T_B$ be the cells outside the selected local union, $D_B$ the selected local deficit, and $F_B=D_B+\sum_{i\in T_B}q_i$. Every cell of $T_B$ except unrepresented voters is covered by at least one global, and $q_i\le\theta$. Dropping the deficits of exceptional blocks gives
$$
 D\ge(1-5\theta)Z+\sum_{\text{regular }B}F_B-u\theta .
 \tag{2}
$$
When $\theta\le1/6$, nonnegativity yields $D\ge(Z-u)/6\ge g/5-2$.

## A price bound in each regular block

Suppose $\theta\ge1/6$, and write $x=\theta-1/6$. In a regular block $B$ put $J=\sum_S\delta(S)$ over the 16 local types, each counted once. Double counting incidences in the block gives
$$
 p(B)=(16-J)/6,\qquad
 p_i=\frac16+\frac{J}{12}-\frac14\sum_{S\ni i}\delta(S).
$$
Indeed $\sum_{S\ni i}p(S)=4p_i+2p(B)$. Claim that $F_B\ge a_\ell x$ for $\ell=\ell_B$, with
$$
 a_0=16,\qquad a_1=10,\qquad a_2=6,\qquad a_\ell=0\quad(\ell\ge3).
$$
At zero selected locals $F_B=16x+J/6$. At one it is $10x+J/6$ by cancellation of the selected support's weight. Two copies of that support can only increase $F_B$. Two different selected supports $S_1,S_2$ leave six cells in $T_B$. Every other type meets $T_B$ in at least two cells, since it meets each of $S_1,S_2$ in two. Summing the expression for $p_i$ over $T_B$ therefore gives
$$
 p(T_B)\le 1+J/2-(J-\delta(S_1)-\delta(S_2))/2
          =1+(\delta(S_1)+\delta(S_2))/2.
$$
This implies $F_B\ge6x$. For larger counts nonnegativity is enough.

The union bounds give $a_{\ell_B}\ge6+3s_B$. As each exceptional block has $s_B\le1$, summation gives
$$
 \sum_{\text{regular }B}a_{\ell_B}\ge6g-9m-3u .
$$
Substituting into (2) yields
$$
 D\ge (1-5\theta)(6g/5-h-u)+(\theta-1/6)(6g-9m-3u)-u\theta .
$$
The coefficient of $g$ is $1/5$. Using $h,m,u\le4$, the subtracted amount is at most
$8(1-5\theta)+48(\theta-1/6)+4\theta=12\theta\le12/5$.

## A single challenger and the limiting constant

Every probability distribution on voters is the normalization of weights as above. Against it, putting one unit on each of the $k$ copies of a maximum-weight support obtains weighted gain
$$
 D/P\ \ge\ 3(g-12)/(40g).
$$
Apply finite minimax to the matrix with voters as rows, supports as columns and entry $k\mathbf 1_{\{i\in S\}}-|A_i\cap W|$. A column mixture is a valid fractional committee by assigning each of the $k$ copies of each support its mixture probability. Thus one fractional committee attains at least the displayed gain for every voter simultaneously.

For the upper bound in (1), select two distinct locals in every block and partition the remaining $6g$ cells into fives. Add the corresponding globals. This committee covers everyone and has $k$ members. It gives $18g$ approvals in total. Any fractional challenger gives at most $6k$, so the minimum individual gain is at most $(6k-18g)/(16g)=3/40$.

This last value is attained. In each block let $I$ be the pair covered twice. Assign mass
$$
 1/80+|S\cap I|/4
$$
to one copy of each local support $S$ in that block and zero elsewhere. The mass per block is $16/80+12/4=16/5$, and all entries are in $[0,1]$. The six supports through any cell count four incidences with $I$ if the cell is outside $I$ and eight if it belongs to $I$. Each voter gains exactly $3/40$. This proves (1).
