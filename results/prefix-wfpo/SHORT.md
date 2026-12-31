# How many approvals can a ballot contain before sequential Phragmén fails weak Pareto optimality?

For a finite approval election, write $A_i$ for voter $i$'s ballot. Let $W$ be a prefix of a ranking and let $x$ be any fractional committee of the same size, so $0\le x_c\le1$ and $\sum_c x_c=|W|$. Its common gain is
$$
 G(W,x)=\min_i\left(\sum_{c\in A_i}x_c-|A_i\cap W|\right).
$$
There is at least one voter. A committee is weakly Pareto optimal (wPO) if no integral challenger improves every voter's approval count.

**Theorem.** In sequential Phragmén, the supremum of $G(W,x)$ over all elections with at most $d$ approvals per ballot, all ways of breaking ties, all prefixes and all fractional challengers is
$$
 0 \quad(d=1),\qquad \frac{e-2}{e-1}\quad(d=2),\qquad e-2\quad(d=3),
$$
where $e=\exp(1)$. The two positive suprema are never attained. Both can be approached with exactly $d$ approvals on every ballot and the same bad prefix for every resolution of ties.

Thus every prefix with ballots of length at most three satisfies wPO. This cutoff is sharp. With exactly four approvals on each ballot there is a profile where every execution has the same prefix set at which an integral challenger raises every approval count by one.

[Becker and Frank, Proposition 3](https://arxiv.org/pdf/2612.35194v1#page=12) already show that every tie policy can fail wPO, with an arbitrarily large common gain for unbounded ballots. Their example with gain one uses up to eleven approvals per voter. They ask in [§7](https://arxiv.org/pdf/2612.35194v1#page=19) whether some ranking always combines wPO and proportional justified representation (PJR) at all prefixes. The theorem gives a positive answer on the domain of at most three approvals, in fact with PJR+. Its negative part concerns a specified rule. The unrestricted existence question remains open here.

## 1. The clock and the representation guarantee

Give each voter a positive mass $\mu_i$ and let $P=\sum_i\mu_i$. Balances start at zero and accrue at rate $\mu_i$. Elect an unselected candidate as soon as its supporters have total balance one. Reset these supporters to zero. At a tie, elect one name and evaluate balances again at the same time. Append any unsupported names at the end. For equal voters of mass one, the time an unelected candidate would next be affordable in the absence of intervening resets is one plus the sum of its supporters' last reset times, divided by their number. This is the sequential Phragmén load formula on [page 12](https://arxiv.org/pdf/2612.35194v1#page=12). Positive rational masses can be made equal by cloning, since scaling all masses just rescales the clock inversely and clones reset together.

We recall the representation argument for completeness. The PJR+ guarantee is known, see [Brill and Peters](https://arxiv.org/abs/2302.01989). Take the prefix of size $k\ge1$ before any unsupported names are appended. At its last election time $T$, the total remaining balance is $PT-k$. If a voter group $S$ of mass $p$ commonly approves an unelected candidate, its remaining balance is at most $\min(1,PT-k)$. The number of distinct winners approved by at least one voter of $S$ is at least the amount paid by $S$. Thus that number is at least
$$
 pT-\min(1,PT-k)\ \ge\ (k+1)p/P-1.
$$
Indeed the left side is minimized at $PT=k+1$. For $p\ge\ell P/k$ and positive integer $\ell$ this bound exceeds $\ell-1$. This proves PJR+. In particular, if the group commonly approves at least $\ell$ candidates, it either already has $\ell$ winners in its union or there is such an unelected common candidate. This gives PJR. Once all supported names have been taken the claims are immediate.

## 2. Averaging the unspent balances

Let $\alpha=1/e$ and $\beta=1/(e-1)$. On $[\alpha,1]$ take the probability measure with density $\beta/t^2$. Its mean is $\beta$, and its survival function on $[0,1]$ is
$$
 Z(u)=
 \begin{cases}
  1&0\le u\le\alpha,\\
  \beta(1/u-1)&\alpha\le u\le1.
 \end{cases}
$$
Use the random time $t$ only for analysis. At a fixed prefix of positive length ending at time $T>0$, measure each balance at time $tT$ and divide by $\mu_iT$ for voter $i$. If this voter has one reset at time $uT$, the resulting mean is
$$
 \beta-uZ(u)\ \ge\ \beta u.
 \tag{1}
$$
For two resets at $uT,vT$ with $0\le u\le v\le1$, the mean satisfies
$$
 \beta-uZ(u)-(v-u)Z(v)\ \ge\ \frac{\beta}{2}\max(u,v-u).
 \tag{2}
$$

To check (1), use $uZ(u)\le\beta(1-u)$. For (2), if $v\le\alpha$ the mean is $\beta-v\ge\beta\alpha$. If $\alpha\le u\le v$, dividing the mean by $\beta$ gives $v+u/v-1$. It suffices to check
$$
 2\sqrt{u}-1\ge u/2,\qquad \sqrt{2u}-1+u/2\ge0
$$
by applying the arithmetic-geometric mean inequality to $v+u/v$ and $v/2+u/v$, respectively. Both hold at $u=9/25$ and the differences increase up to one. Here $\alpha>9/25$. For $u\le\alpha\le v$ the mean is affine in $u$ with $v$ fixed. Each of the two lower bounds follows by checking $u=\alpha$ and $u=0$, since (1) covers the endpoint $u=0$ with the single reset at $v$.

We will also use $3-e<\beta/2$. Both numerical comparisons follow from $19/7<e<11/4$, by summing the exponential series through $1/5!$ and bounding the remaining tail by $(1/6!)/(1-1/7)$.

## 3. Upper bounds for short ballots

The empty prefix and prefixes containing every supported candidate have common gain at most zero. The same is true if any voter has all approvals in $W$, or if a voter approves every winner and the challenger has the same size. For ballots of length at most one this settles every prefix since the first supported winner saturates its supporters.

Suppose for a contradiction that $G(W,x)\ge g$, where $g=1-\beta$ for length at most two, or $g=e-2$ for length at most three. Each winner has supporters. Write
$$
 d_c=1-x_c\quad(c\in W),\qquad
 D=\sum_{c\in W}d_c=\sum_{c\notin W}x_c,\qquad
 b_i=\sum_{c\in A_i\setminus W}x_c.
$$
Then $D>0$ and $b_i\ge g+\sum_{c\in A_i\cap W}d_c$. Let $L_i$ be voter $i$'s mean normalized balance in §2. Let $h_i$ be the sum, over their resets, of the time since their previous reset in units of $T$ multiplied by the corresponding $d_c$. The first interval starts at zero. Each winner is purchased for exactly one, so
$$
 T\sum_i\mu_i h_i=D.
 \tag{3}
$$

We claim $b_iL_i\ge h_i$. This holds without resets. For a single reset at $u$ for winner $c$, it suffices by (1) that $d_c/b_i\le\beta$. In the length-two case, $b_i\le1$ so $d_c/b_i\le1-g/b_i\le1-g=\beta$. In the length-three case, $d_c\le1$ gives $d_c/b_i\le1/(1+g)=\beta$. Two resets can occur only for length three. Here $b_i\le1$, so the sum of both reductions divided by $b_i$ is at most $1-g=3-e<\beta/2$. Apply (2). No voter has three resets because positive gain requires an unelected approval.

Each candidate outside $W$ has total supporter balance strictly below one except possibly at the finitely many election times up to $T$. The sampling measure has no atoms. Multiply the resulting strict bounds on the means by $x_c$ and sum over the unelected candidates. Since $D>0$, this gives
$$
 D>T\sum_i\mu_i b_iL_i\ \ge\ T\sum_i\mu_i h_i=D,
$$
a contradiction.

## 4. Matching examples for two and three approvals

Let $a=1$ or $2$. Take $r$ intended winners $w_1,\ldots,w_r$ and $m$ outside names, with
$$
 \sum_{j=1}^r\frac1{m/a+j-1}<1,\qquad m\ge a.
$$
Group $j$ has mass $1/(m/a+j-1)$ and approves $w_j$. Split this mass equally over all $a$-subsets of the outside names, giving each part precisely that many additional approvals.

Every run selects $w_j$ at time $T_j=m/a+j-1$ in increasing order. Inductively, just before this event the total balance is $PT_j-(j-1)<m/a$. Each outside name sees exactly $a/m$ of it by symmetry. Earlier times between events give no larger balances, and each future winner has strictly less than one. This proves the claim.

Choose $m/r$ approaching $a/(e-1)$ from above with $r\to\infty$. Such pairs satisfying the strict sum condition exist. For any fixed ratio $s>a/(e-1)$ and $m=\lceil sr\rceil$ the sum tends to $\log(1+a/s)<1$. Take $s$ decreasing to the target and $r$ sufficiently large each time. For $a=1$ we have $m<r$ eventually. The challenger takes all outside candidates and fraction $1-m/r$ of every winner, giving gain $1-m/r$. For $a=2$ we have $m>r$ eventually. Give each outside candidate fraction $r/m$ and each winner zero, giving gain $2r/m-1$. The two limits are respectively $1-\beta$ and $e-2$.

## 5. Four approvals suffice for failure

The following election has 79,662 equal voters, 66 candidates and a unique sequence through its 33rd choice. There are 11 copies of the same table of $N=7242$ voters. In each copy there are two private outside names and one private padding name. All voters in the copy approve its two outside names. The other 33 candidates are shared among the copies. We specify them in their intended order.

* The first three are kept. The next fifteen are dropped.
* The next eight are kept. The last seven are dropped.

Every voter approves exactly one name in the first block of eighteen. The following integers count the voters per name in each copy, in order.

```text
660 605 559 518 483 453 427 403 382 363 345 330 315 302 290 279 269 259
```

Voters in each of the first three groups also approve exactly one of the final seven names. The rows here give the counts for those seven names in order, with columns for the three groups.

```text
105 96 89
101 93 86
97 89 82
94 86 79
91 83 77
87 80 74
85 78 72
```

For the other fifteen groups the following eight rows count supporters of the eight later kept names, followed by a ninth row for the private padding name. Each voter belongs to exactly one row.

```text
220 146  93  50   8   0   0   0   0   0   0   0   0   0   0
123 105  94  85  69  36   5   0   0   0   0   0   0   0   0
 63  72  82  90  86  64  41  19   0   0   0   0   0   0   0
 37  34  59  82  91  78  63  47  26   0   0   0   0   0   0
 37  34  32  33  66  73  74  70  59  31   8   0   0   0   0
 29  34  32  30  30  52  65  72  69  48  30  15   3   0   0
  9  33  31  29  27  45  61  70  70  51  35  21   9   0   0
  0  25  30  28  26  34  54  67  70  53  39  27  16   7   0
  0   0   0   0   0   0   0   0  36 132 190 227 251 262 259
```

This completes all ballots. Column sums reproduce the first block's group sizes.

### Verification of the election order

Use mass $1/(11N)$ per voter. Number the 33 shared names in their displayed order. Let $n_i$ denote the size of group $i$ per copy. Write $m_{ji}$ for the count assigned to later name $j$ from group $i$, filling omitted entries with zeros. Thus $19\le j\le26$ uses the first eight rows of the longer table, and $27\le j\le33$ uses the shorter table. Put $s_j=\sum_i m_{ji}$. Define
$$
 t_i=N/n_i\quad(1\le i\le18),\qquad
 t_j=(N+\sum_{i=1}^{18} m_{ji}t_i)/s_j\quad(19\le j\le33).
$$

The following are finite rational checks on the displayed integers:
$$
 0<t_1<\cdots<t_{33},\qquad t_j<10+j\quad(1\le j\le33),
$$
$$
 s_j t_i-\sum_{a<i}m_{ja}t_a < N
 \quad (1\le i\le18,\ 19\le j\le33).
 \tag{4}
$$
[The checker](short_ballots.py) verifies the inequalities and independently runs all 33 rounds using the minimum-load formula. For clarity, here is an integer check independent of simulating the election. Put $Q=10000$, and for the first eighteen names use $l_i=\lfloor QN/n_i\rfloor$ and $u_i=l_i+1$. For later names put
$$
 l_j=\left\lfloor\frac{QN+\sum_i m_{ji}l_i}{s_j}\right\rfloor,\qquad
 u_j=1+\left\lfloor\frac{QN+\sum_i m_{ji}u_i}{s_j}\right\rfloor.
$$
Then $l_j\le Qt_j<u_j$. Substitution gives the three minima, over consecutive pairs, all names and the 270 pairs in (4), respectively,
$$
 \min_j(l_{j+1}-u_j)=7657,\qquad
 \min_j\bigl(Q(10+j)-u_j\bigr)=24,\qquad
 \min_{j,i}\left(QN+\sum_{a<i}m_{ja}l_a-s_j u_i\right)=38924.
$$

The first eighteen names have disjoint supports, so their prospective purchase times are exactly the $t_i$. Until the end of this block, each later shared name's balance just before the $i$th purchase is the left side of (4) divided by $N$. It therefore cannot intervene. After the block these later shared names have disjoint supports with last reset times $t_i$ on their respective groups, so their purchase times are the displayed $t_j$.

Every outside name sees exactly $1/11$ of the total balance as long as only shared names have been selected. Just before purchase $j$ this is $(t_j-(j-1))/11<1$. Every padding name sees a subset of such a balance. All balances increase between events. These checks inductively force the stated sequence with no tie at any of its 33 choices.

Replace the 22 dropped names by the 22 outside names and leave the 11 kept names in place. Each voter loses exactly one approval and gains exactly two. This proves the failure of wPO and completes the theorem.
