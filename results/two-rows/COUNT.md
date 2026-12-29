# The exact maximum number of voter types

[Construction](CLASSES.md) · [Path conventions](PROOF.md) · [Elementary bound](BOUND.md)

**Theorem.** For every $r\ge1$, the largest possible number of intrinsic voter types of a complete simple game with $r$ shift-minimal winning profiles and no ordinary trade of length two is
$$
 (r+1)^2.
$$
The same answer holds for weighted games. Vetoers and null voters count when present.

The [weighted construction](CLASSES.md) gives the lower bound. We prove the matching upper bound. The difficulty is that one row can account for one boundary more than its share. We will show how to charge every such excess to an identifiable shortage at a later row.

## 1. Paths and contacts

Use winning omissions as in [the elementary bound](BOUND.md). There are $t$ classes of capacities $n_i$ in order from strongest to weakest. A path $Q$ is the prefix vector of counts $q$, starting at $Q_0=0$ and taking integral steps $0\le q_i\le n_i$ for $1\le i\le t$. Write $C_i=\sum_{j\le i}n_j$. A path wins exactly when some maximal winning path dominates it. The $r$ maximal winning paths are called rows. Inequalities between paths are pointwise. We use the following property throughout.

* If $Q,P$ win and $X+Y\le Q+P$, at least one of the paths $X,Y$ wins.

Otherwise the [aggregate balancing argument](PROOF.md#1-paths-and-trades) gives an ordinary two-trade. This includes $Q=P$.

Call an index $1\le i<t$ active in $Q$ if $q_i<n_i$ and $q_{i+1}>0$. Exactly then we may raise $Q_i$ alone by one. Every boundary is active in some row by strict desirability. For any feasible demand $H_i\ge u$ the least path satisfying it is
$$
 B(i,u)_j=\max(0,u-\max(C_i-C_j,0)).
$$
For a list of demands take the pointwise maximum of these paths and zero. Similarly, capping height $z$ at $v$ can be done by taking the minimum with the ceiling $v+\max(C_j-C_z,0)$ at each $j$, provided $v\ge0$. Both operations preserve feasibility.

A demand at $m$ of height $Q_m$ can force equality with $Q$ at at most two active indices. Indeed, to its left, equality with the linear part requires full steps through $m$, and to its right it requires zero steps from $m$. There is at most one active index on each such stretch, counting $m$ on either side. Throughout, count contacts with the constant zero separately. Zero itself contacts at most one active index. A demand strictly below $Q_m$ adds no contact to those from zero.

For each other row $E$ choose a mark $m$ with $E_m<Q_m$, possible by maximality. Demand height $E_m+1$ there. We may also use any height up to $Q_m$. Denote the resulting least path by $L$. Any path at least $L$ that exceeds $Q$ somewhere loses. Call an active index of $Q$ free when $L_i<Q_i$.

**At most two active indices are free.** If three were free, take the first and third, $i<j$, and form $X=\max(L,B(i,Q_i+1))$ and $Y=\max(L,B(j,Q_j+1))$. Each exceeds $Q$ only at its own chosen index, by one. Between $i$ and $j$ the steps of $Q$ have total at least two and total unused capacity at least two, by the three active indices. Thus $X_j<Q_j$ and $Y_i<Q_i$. This contradicts the property above with two copies of $Q$.

## 2. Assigning the boundaries

Sort the rows in decreasing lexicographic order and assign each boundary to its last active row. For a row $Q$ of rank $s$, write $A(Q)$ for its number of assignments and $b(Q)$ for the number of earlier rows $E$ with $Q_i\ge E_i+2$ somewhere. Put
$$
 h=\max_{P\ {\rm later}}\{\text{length of the common initial segment of }Q,P\}
$$
and put $h=0$ for the last row. A later row matching through $h$ is active at every active index of $Q$ strictly below $h$, so none of those is assigned to $Q$.

For each later row mark its first difference, which occurs at or before $d=h+1$, using the full height of $Q$ there. Among active indices above $h$, all these demands together with zero can give at most one contact. Indeed, to the right of $d$ their maximum is constant, and it is at most $Q_d$. Each earlier row supplies at most two further contacts, and each of the $b(Q)$ rows supplies none if marked at a difference of at least two using the smaller height plus one. Including the two possible free indices, there are at most $2s+1-2b(Q)$ active indices strictly above $h$. Thus
$$
 A(Q)\le 2s+2-2b(Q), \tag{1}
$$
with one less for the last row.

Our desired allowance at rank $s$ is $2s+1$. Call $Q$ full if it exceeds this allowance. Then $s<r$, $h\ge1$, $b(Q)=0$, and $h$ and all $2s+1$ active indices above it are assigned to $Q$. In particular no later row can be active at any of these indices.

Suppose $Q$ is full. If some later row $P$ satisfies $P_i\ge Q_i+2$ somewhere, send $Q$ to any one such $P$. The term $2b(P)$ will pay for these rows. In the rest of the argument assume instead that
$$
 P\le Q+1\qquad\text{for every later row }P. \tag{2}
$$
Here and below adding a number to a path in a comparison means adding it at every index.

## 3. Finding a later row close to a full row

For a full $Q$ satisfying (2), let $a<a_2<a_3<\cdots$ be its active indices above $h$. Mark all other rows as before, using the height of $Q$ at each mark. The contact bound must be attained. Since $Q_d>Q_h$, demands at indices before $d$ cannot contact $Q$ above $h$. The demand at $d$ must contact $a$, so
$$
 Q_d=Q_a.
$$
Every earlier row must contribute two distinct contacts above $a$, disjoint from all the others. This holds for every choice of earlier marks. A mark at an active index can contact only that one active index. Thus any earlier mark is strictly after the first of its two contacts, hence after $a_2$. Let $k$ be the first index after $a$ at which the step is not full. Then $k\le a_2$, and all earlier marks are after $k$.

There are two free active indices above $a$ for this choice of marks. Call the larger $c$, so $c\ge a_3>k$. Define
$$
 R=Q-\mathbf1_{[d,k-1]},\qquad
 X=\max(L,B(a,Q_a+1)),\qquad Y=R+\mathbf1_{\{c\}} .
$$
All are feasible. The downward change starts at a positive step and ends by adding one at a nonfull step, and the isolated upward change is at an active index beyond $k$. Now $X$ loses. It satisfies $X_c<Q_c$ because $c$ is free and $a_2$ lies between $a$ and $c$. Hence $X+Y\le2Q$ and $Y$ wins. Choose a row $P$ dominating $Y$. The earlier marks exclude all earlier rows and the rise at $c$ excludes $Q$, so $P$ is later.

In particular $P\ge R$. The rows agree through $h$ by lexicographic order, and their first difference must be at $d$. Thus $P_d=Q_d-1$. Since $h$ is assigned to $Q$, we have $p_d=0$ and $q_d=1$. We have proved existence of a later row $P$ with these properties. Let $\mathcal F$ be the nonempty family of all later rows at least $R$. Every member has the same conclusions about $h,d$. We will choose the recipient from this family.

The next observation applies to all members, independently of the earlier marks. For **every** later row $V\ge R$ and every active $z>k$ of $Q$,
$$
 V_z=Q_z+1. \tag{3}
$$
In fact $V\ge Q$ at $z$ and its two neighbors. Equality at $z$ would make $z$ active for $V$ as well, contradicting its assignment. Apply (2). Also, for any $P\in\mathcal F$, an active index $j$ of $P$ satisfies $P_j\le Q_j$. For $j\le h$ this follows from equality. Above $h$, a value $P_j=Q_j+1$ would imply activity in $Q$ by (2) at both neighbors, again impossible.

## 4. A choice of recipient

Fix an active index $z>a_2$ of $Q$, so (3) holds. Write $D_i=C_i-Q_i$ for unused capacity and put
$$
 I_z=\{i\le z:Q_i=Q_z\}\ \cup\ \{i\ge z:D_i=D_z\}.
$$
Every index of $I_z$ exceeds $a_2$, since $Q_{a_2+1}>Q_{a_2}$. No other active index of $Q$ is in $I_z$. Choose $P$ in $\mathcal F$ maximizing $\sum_{i\notin I_z}P_i$. This sum omits every index where capping $P_z$ at $Q_z$ could entail a decrease. Indeed for $i<z$ outside $I_z$ one has $P_i\le Q_i+1\le Q_z$, and for $i>z$ outside it one has $P_i\le Q_i+1\le Q_z+C_i-C_z$.

Let $b_0$ count the rows $E$ earlier than $Q$ with $P_i\ge E_i+2$ somewhere. For each one choose such a mark $m$. This is a valid mark for $Q$ by (2), and $P_m>Q_m$ since $b(Q)=0$. Mark the remaining earlier rows arbitrarily. Use the height of $Q$ at each mark and again use first differences for the later rows. Denote this least path by $L$ and put
$$
 X^z=\max(L,B(z,Q_z+1)).
$$
As before $X^z$ loses.

Consider any active index $j$ of $P$ outside $I_z$ with $X^z_j<Q_j$. Cap $P$ at $z$ at height $Q_z$ and take the maximum of the resulting path with $B(j,P_j+1)$. Call this path $V$. It is at least $R$, since $R_z=Q_z$. It is at most $P$ except at $j$, where it is one higher. Moreover $V_z=Q_z$. Indeed $P_j\le Q_j$, and $j$ outside $I_z$ gives $Q_j+1\le Q_z$ for $j<z$, or $Q_j+1-(C_j-C_z)\le Q_z$ for $j>z$. Therefore $X^z+V\le Q+P$, so $V$ wins.

If $V$ exceeds $Q$ anywhere, a row dominating it must be later than $Q$, since $V\ge R$ preserves all earlier marks. It belongs to $\mathcal F$, contradicting the maximal sum outside $I_z$. Thus
$$
 V\le Q,\qquad P_j<Q_j,\qquad P_i\le Q_i\text{ for every }i\notin I_z. \tag{4}
$$
For $s\ge2$ this is impossible. There is another active index of $Q$ above $a_2$, giving another gain by (3) outside $I_z$. For $s=1$ it is impossible if $P_a>Q_a$.

## 5. Counting the recipient's active indices

For each $z$ as in Section 4, choose a maximizing row. Of those chosen, send $Q$ to the earliest one, denoting it by $P$. Keep the same marks for this $P$ whenever it is chosen. We prove
$$
 A(P)\le 2s+2-2b_0. \tag{5}
$$

**Earlier marks.** Suppose an active index $j$ of $P$ satisfies $Q_j=B(m,Q_m)_j>0$ for an earlier mark $m$. Then $j\ge k$, since $m>k$ and step $k$ is not full. Hence $P_j=Q_j$ by $P\ge R$ and the observation after (3). Since $P_m\ge Q_m$, feasibility forces $P_m=Q_m$ and the same contact for $P$. Each earlier mark thus contributes at most two active indices of $P$, and the $b_0$ chosen at a strict gain contribute none.

**Initial indices.** There are at most two assignments to $P$ below $h$. To see this, if there is a first difference of a later row from $Q$ at or before $h$, let $m$ be the largest such first difference. That row is later than $P$, since $P$ agrees through $h$. It shares every active index of $P$ below $m-1$. This leaves at most $m-1$ itself and one position in $[m,h)$. Indeed every active index there is active also in $Q$, and all free indices of $Q$ were already used above $h$. Earlier marks and the demand at $d$ cannot contact such an index through their linear parts because step $h$ is not full. The remaining demands and zero have constant maximum $Q_m$ on this interval, contacting at most one active index. If there is no such $m$, zero alone gives at most one. The index $h$ itself was assigned to $Q$.

When $s=1$ there are **no** active indices below $h$. Otherwise take an active $y<h$ in $Q$ and consider the two paths
$$
 Q+\mathbf1_{\{h\}}-\mathbf1_{[a+1,t]},\qquad
 Q-\mathbf1_{[y+1,a-1]}+\mathbf1_{[a_2,t]}.
$$
Activity at $y,h,a,a_2$ ensures feasibility. Their sum is at most $2Q$. The first loses because it exceeds $Q$ while keeping all later first differences at or above $Q$ through $d$. There are no earlier rows. A row dominating the second must then agree with $Q+1$ from $a_2$ onward by (2). This row would be active at $a_3$, contradicting the assignment to $Q$.

**Positions from $d$ through $a$.** Each active index $j$ of $P$ there has $Q_j=Q_d$ and $P_j\in\{Q_d-1,Q_d\}$. Each height occurs at most once among active indices, giving at most two. If $P_a\le Q_a$ there is at most one, because $a$ itself was assigned to $Q$ and an active index earlier in the interval at height $Q_d$ would force $P_a>Q_d$.

**Positions after $a$.** The later first differences and zero give no contacts there, since $Q_{a+1}>Q_d$. For each $z$ at which $P$ was chosen, (4) shows that apart from earlier marks, every active index of $P$ after $a$ must belong to
$$
 J_z=I_z\ \cup\ \{j:B(z,Q_z+1)_j=Q_j\},
$$
with one possible exception. When $s=1$ and $P_a\le Q_a$, an active index with $P_j<Q_j$ is also allowed by (4). There is at most one such index after $a$. It must be strictly before $k$, and the steps of $Q$ from $a+1$ through $k-1$ are full. An active index there requires a drop of $P-Q$, which cannot fall below $-1$. The one fewer position counted in $[d,a]$ pays for this exception.

For every chosen $z$, the set $J_z$ contains at most two active indices of $P$ after $a$, at most one on each side. Indeed $z$ itself is not active in $P$. For $j<z$, membership means $Q_j=Q_z$ or $D_j=D_z-1$. In the first case $j>a_2$. In the second case $j\ge k$ by the two nonfull steps at $k,z$. Hence activity implies $P_j=Q_j$. Thus $P_z-P_j=1$ or all steps from $j+1$ through $z$ are full in $P$. Either condition forces $j$ to be the last active index before $z$. In the first case the step at $j+1$ uses up the unit increase, and in the second there is no further nonfull step. For $j>z$ the corresponding alternatives are one unit of unused capacity or all steps zero from $z+1$ through $j$, making $j$ the first active index after $z$.

Moreover no index after $a$ lies in three different $J_z$ among the eligible $z$ unless it is itself one of those $z$. Indeed the values of $Q_z$ and of $D_z$ both increase strictly along the active indices of $Q$. For $j<z$ the two alternatives together permit at most one $z$. If $z_1<z_2$ both qualified, $Q_{z_2}>Q_{z_1}\ge Q_j$, and $D_{z_2}>D_{z_1}>D_j$ since step $z_1$ is not full. The case $z<j$ follows in the same way using the positive step after the larger $z$.

For $s=1$ the count is now at most $0+2+2=4$. For $s\ge2$ there are $2s-1\ge3$ eligible choices of $z$. If all chose $P$, no active position after $a$ outside the earlier contacts can survive the intersection of their $J_z$. If some chose a different row, that row is later than $P$ and agrees through $h$, leaving no assignments to $P$ below $h$. In either case we count at most $2(s-1-b_0)$ from earlier marks, two from $[d,a]$, and two in total from initial indices and extra demands. This proves (5).

## 6. Summing the allowances

Suppose a row $P$ of rank $u$ receives charges only by the rule before (2). Each such charge comes from a distinct earlier row counted in $b(P)$. If it receives at least one, its shortfall below $2u+1$ is at least $2b(P)-1\ge b(P)$ by (1).

If it also receives charges by Section 5, take the earliest such sender $Q$, of rank $s$. Among senders before $Q$ there are at most $b_0$, and among senders from $Q$ onward at most $u-s$. By (5) the shortfall is at least
$$
 2(u-s)-1+2b_0\ \ge\ u-s+b_0 .
$$
Thus all charges are covered. Each full row sends exactly one and no recipient is full. Summing over the $t-1$ boundaries gives
$$
 t-1=\sum_Q A(Q)\le\sum_{s=1}^r(2s+1)=r^2+2r.
$$
This proves the theorem. $\square$
