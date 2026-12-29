# The maximum number of voter types at fixed row count

[Overview](README.md) · [The elementary type bound](BOUND.md)

Let $T(r)$ be the maximum number of intrinsic voter types among finite complete simple games with exactly $r$ shift-minimal winning profiles and no ordinary two-trade. Count vetoers and nulls when present. Then, for every $r\ge1$,

$$
 (r+1)^2\le T(r)\le r^2+3r.
$$

In particular $T(1)=4$ and $T(r)/r^2$ tends to one. Even if one restricts to weighted games the same bounds apply. The construction has no trades of any length, so it supplies no lower bound for the smaller family with shortest trade three. For one row see also the weighted classification of [Freixas and Kurz, Theorems 3.3–3.4](https://arxiv.org/pdf/1310.6113) and the ordinary consequence of [Freixas, Freixas and Kurz, Theorem 5.3](https://arxiv.org/pdf/1603.00329v2).

## The upper bound

Use the [omission notation and disjoint changes](BOUND.md) from the elementary bound. The capital letter $Q$ denotes the prefix vector of a maximal winning omission $q$. A boundary $i$ is witnessed by $q$ if $q_i<n_i$ and $q_{i+1}>0$. Every boundary has a witness.

In any list of $k$ witnessed boundaries in increasing order, make triples of consecutive entries advancing two entries at a time. For each triple $a<b<c$ use the block of class indices $[a+1,c]$ and changes $U=e_b-e_{b+1}$ and $V=e_c-e_{a+1}$. If two entries $a<b$ remain, including the shared endpoint of the previous triple when there is one, take one final block $[a+1,t]$ with $U=e_b-e_{b+1}$ and $V=-e_{a+1}$. Here $V$ lowers every prefix from $a+1$ onward by one. The moves are still feasible, with cancellation when $b=a+1$, and $q+U+V$ wins. Thus there are $\lfloor k/2\rfloor$ disjoint blocks. Mark one prefix where $Q>P$ for each other row $p$. At most one block can be free of marks, since two such blocks give the crossed two-trade of the elementary proof.

Sort rows by decreasing lexicographic order of their prefix vectors. Assign each boundary to its last witness. For the row $q$ of rank $s<r$, let $h$ be the longest common initial length of $Q$ with a later row. That later row agrees in counts through class $h$, so no boundary strictly below $h$ is assigned to $q$. Mark each later row at its first differing prefix. These are valid marks by the sorting order, and all lie at or before $h+1$. Mark the $s-1$ earlier rows at any of their deficits.

Apply the block argument to witnessed boundaries strictly above $h$. All the blocks begin at $h+2$ or later. They can meet at most $s-1$ marks, so there are at most $s$ blocks and at most $2s+1$ such boundaries. Including boundary $h$ gives at most $2s+2$ assignments. The final row has at most $2r+1$ assignments by applying the block argument to its full list. Hence

$$
 t-1\le\sum_{s=1}^{r}(2s+2)-1=r^2+3r-1.
$$

## A weighted construction

Describe a coalition by the binary indicators of its omitted voters, in the order below. The digits of the test are linear forms in these indicators. A coalition wins if the digit vector is lexicographically at most its target.

For each $j=1,\ldots,r-1$ in order, put $K_j=r-j+1$ and $d_j=K_j-1$. Group $j$ consists of

* a single voter with indicator $s_j$,
* a list $x_{j,1},\ldots,x_{j,2K_j-1}$ of individual indicators,
* one voter with indicator $y_j$ and two voters with total omission count $u_j$.

At stage $h=1,\ldots,r-1$ compare the following digits, in this order, against the indicated targets. Write $C_h=\sum_i x_{h,i}$.
$$
\begin{array}{c|c}
\text{digit}&\text{target}\\ \hline
s_h & 0\\
11C_h+2x_{h,1}+10y_h+6u_h & 11d_h+10\\
\displaystyle\sum_{j<h}(x_{j,h-j+1}-x_{j,2K_j-(h-j)}) & -(h-1)
\end{array}
$$

Finally append six voters with weights $(4,2,2,1,1,0)$ and use their omitted weight as the last digit with target three. This lexicographic test is a single weight test. With $N$ voters, use decreasing powers of a base $100(N+1)$ for successive digits. The difference of any digit from its target has magnitude below half the base, so the first difference decides. All weights are nonnegative and in decreasing order, allowing ties. In each list the first voter has leading coefficient 13, the others 11. Later corrections visit the remaining positions in symmetric pairs from the outside in, giving a positive correction on the left and a negative one on the right. In list $j$, only positions $K_j$ and $K_j+1$ have the same weight. The bound on omitted weight converts to a lower quota for participants by subtraction from the total. The empty coalition loses and the grand coalition wins.

### The decisions in a group

Suppress the group index and assume its selector $s$ is zero. Equality at the second digit occurs exactly for
$$
 C=d,\qquad x_1=0,\qquad y=1,\qquad u=0.
$$
Indeed $C>d$ exceeds the target. At $C=d$ the remaining score must equal ten. At $C=d-1$ it would have to equal 21, impossible since the remaining score is even, and at $C\le d-2$ it would have to be at least 32, exceeding its maximum 24.

Among the strictly smaller second digits the following omission is greatest in every prefix:
$$
 A=(0,\ 1^d0^{d+1},\ 0,\ 1).
$$
It has remaining score eight. If $C=d$ then $y=0,u\le1$. If $C=d-1$ then $y+u\le2$, because taking all three costs at least 22. If $C\le d-2$ there are only three remaining voters. These inequalities give domination by $A$ at the end of the group, and also after $y$ since $C+y\le d$. All earlier prefixes are maximal by filling from the left. Here and below a count of one among a tied pair can be placed at the first position.

The third digit can only equal its target or exceed it. Equality fixes every indicated left bit to zero and every indicated right bit to one.

### Exactly the prescribed rows

Partition winners by the first strictly smaller second digit $i$, using $i=r$ for equality throughout the groups. Within each part there is a single greatest omission in prefix order.

* In a group $j<i$ put $K=K_j$ and $f=i-j$. The selector is zero, $y=1,u=0$, and the list is
$$
 0^f1^{K-f}0^{K-f}1^{f-1}.
$$
Indeed the first bit and $f-1$ outer pairs are forced by equality, and the remaining ones are placed as early as possible.
* In group $i$ when present take $A$. In every later group omit everyone.
* For $i<r$ omit the full tail. For $i=r$ take its greatest winning omission, with class counts $(0,1,1,1)$. The bound of three forbids the voter of weight four, permits at most one of weight two and at most two positive-weight voters in all.

For $i<i'$ earlier groups have equal totals. In group $i$ row $i$ leads at the first list position and trails just after $y$, since row $i'$ has $d_i+1$ omissions there. The two distinguishing positions are class endpoints. The greatest omissions are therefore pairwise incomparable even after equal-weight voters have been grouped.

### Strict boundaries

Every boundary between distinct displayed weights is intrinsic. To verify it, change a $01$ to $10$ across that boundary in one of the winning omissions.

* In group $j$, row $j$ witnesses the selector versus the first list position. Row $j$ also witnesses $y$ versus the pair of weight six, since exchanging the omission raises the remaining score from eight to twelve. Its vacancy in that pair witnesses the boundary with the next selector or the first tail voter, since moving an omission there raises eight to fourteen.
* Use row $j+1$ for the first two list positions. The exchange raises the second digit by two. Use the same row for the end of the list versus $y$, where the second digit increases by one.
* For $2\le f\le K_j-1$ use row $j+f$ at the list boundaries after positions $f$ and $2K_j-f$. The first changed digit is the third digit of stage $j+f-1$, which increases above its target.
* The three tail boundaries are strict in row $r$, since each indicated promotion raises the omitted weight above three.

All these changes cause defeat. Voters of equal weights are equivalent, so the earlier grouping was exact. Group $j$ contributes $1+(2K_j-2)+2=2K_j+1$ classes. Including the tail we get
$$
 4+\sum_{K=2}^r (2K+1)=(r+1)^2.
$$
A weighted game admits no trade, by summing its scores on the two sides. This proves the lower bound.
