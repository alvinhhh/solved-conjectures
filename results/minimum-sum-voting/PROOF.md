# Exponentially many minimum-sum representations preserving voter types

Josep Freixas and Sascha Kurz ask how many minimum-sum integer representations can respect all voter equivalences. Their [Conjecture 3.8, §3.2, p. 14](https://arxiv.org/pdf/1103.0868v2#page=14) in *On minimum integer representations of weighted games* proposes the upper bound $t-2$ for a game with $t$ types. **The bound fails for every $t\ge 8$.**

In their [Definitions 2.10 and 2.12, pp. 7–8](https://arxiv.org/pdf/1103.0868v2#page=7), an integer representation has nonnegative integer weights and an integer quota. A coalition wins exactly when its weight reaches the quota. Two voters have the same type if exchanging them never changes the outcome. Preserving types requires equal weights within every type. The objective is the sum of all voters' weights, counting multiplicity and excluding the quota.

A separate [five-type family](FIXED.md) shows unbounded multiplicity with a fixed type count. The present construction gives exponential multiplicity while the number of voters grows linearly in the number of types.

**Theorem.** For every integer $r\ge 1$, a game on $10r+4$ voters with $2r+2$ types has exactly $2^r$ minimum-sum integer representations. All of them preserve types, even when the minimization permits unequal weights within a type. They have distinct multisets of weights.

## A 34-voter counterexample

Use quota $195$, thirteen voters of weight $15$, fifteen voters of weight $13$, and six more voters in three pairs. In each row choose one of the two assignments independently, keeping voter identities fixed.

| Pair | First assignment | Second assignment |
| --- | --- | --- |
| $H_1,H_6$ | $(92,103)$ | $(93,102)$ |
| $H_2,H_5$ | $(94,101)$ | $(95,100)$ |
| $H_3,H_4$ | $(96,99)$ | $(97,98)$ |

The theorem with $r=3$ gives exactly eight representations at minimum sum $975$. There are eight types, so the conjecture permits only six. The table uses a regular progression for the general proof.

## Construction

Set $m=2r$ and
$$
a=2m+1,\qquad b=2m+3,\qquad h=(m+1)a,\qquad q=ab=2h+2m+1.
$$

The two groups of light voters are $A$ with $a$ voters of weight $b$ and $B$ with $b$ voters of weight $a$. Each group alone reaches $q$. The other $m$ voters are $H_1,\ldots,H_m$. Give them weights
$$
w_j=h+2j-1+e_j,\qquad e_j\in\{0,1\},\qquad
e_j+e_{m+1-j}=1.
$$
The complementary indices form $r$ disjoint pairs of distinct voters. Each pair weighs exactly $q$. There are $2^r$ choices. The total number of voters is $a+b+m=10r+4$.

## All choices give one game

The relevant light coalition weights in $[h,h+2m]$ are exactly
$$
h,\ h+2,\ \ldots,\ h+2m.
$$
Indeed, at most $m$ light voters weigh at most $mb=h-1$, and at least $m+2$ weigh at least $(m+2)a=h+2m+1$. With $m+1$ light voters, of whom $u$ are in $A$, the weight is $h+2u$. Every $0\le u\le m$ is available.

With no heavy voter the outcome is fixed. With just $H_j$ the required light weight is
$$
q-w_j=h+2(m+1-j)-e_j.
$$
Its two possible values differ by one. The smaller falls in a gap of the displayed progression, so the coalition wins exactly when its light weight is at least $h+2(m+1-j)$.

With at least two heavy voters and at least one other voter the weight is at least $2(h+1)+a=q+2$. For a coalition consisting of just $H_j,H_k$ the weight is
$$
2h+2(j+k)-2+e_j+e_k.
$$
If $j+k\le m$ it is at most $q-1$. If $j+k\ge m+2$ it is at least $q+1$. In the remaining case the voters are a complementary pair and weigh $q$. This exhausts the coalitions.

## The types are intrinsic

Equal weights within $A$ and within $B$ give equivalence in each group. To separate a voter of $A$ from a voter of $B$, take all of $A$ except the tested voter. Adding the voter of $A$ wins and adding the voter of $B$ loses.

For each $j$, choose a light coalition $C_j$ of $m+1$ voters with $m+1-j$ from $A$ and $j$ from $B$. It weighs $h+2(m+1-j)$. It wins with $H_j$ and loses with every $H_i$ for $i<j$. It also loses with a single additional light voter, since $b<h+1$ for $m\ge2$. The counts leave room to exclude any tested light voter. Thus all heavy voters are distinct types, separated from both light groups. There are exactly $m+2$ types. Every voter belongs to a winning group or pair of exact weight $q$ with strictly positive weights, so none is null.

## Optimality and the exact count

Consider **any** integer representation of this game with quota $Q$ and total weights $X,Y$ on $A,B$, respectively. The two groups win, so $X,Y\ge Q$. Every coalition with $m$ voters from $A$ and $m+2$ from $B$ and nobody else loses, since its original weight is
$$
mb+(m+2)a=ab-1=q-1.
$$
Average over all such coalitions. Each voter of $A$ appears with frequency $m/a$ and each voter of $B$ with frequency $(m+2)/b$. Integrality gives
$$
Q-1\ \ge\ \frac{m}{a}X+\frac{m+2}{b}Y
\ \ge\ \left(\frac{m}{a}+\frac{m+2}{b}\right)Q
=\left(1-\frac1q\right)Q.
$$
Therefore $Q\ge q$. The two light groups and the $r$ complementary pairs partition the voters into $r+2$ winning coalitions. Their total weight is at least $(r+2)Q\ge(r+2)q$, attained by every displayed representation.

At equality $Q=q$, and each part of the partition weighs exactly $q$. The losing coalitions in the average all weigh $q-1$, since their average attains that upper bound. Exchanging one voter for another within either group now forces equal weights there. Such exchanges exist since $0<m<a$ and $0<m+2<b$. Thus the weights on $A,B$ must be $b,a$.

Finally $C_j\cup\{H_j\}$ wins, so any minimizing weight $w'_j$ must satisfy
$$
w'_j\ge q-w(C_j)=h+2j-1.
$$
The two lower bounds in a complementary pair sum to $q-1$. Its total is exactly $q$, leaving one integer unit to assign to either member. These are precisely the choices already verified. The intervals $[h+2j-1,h+2j]$ are pairwise disjoint and above $b$, so distinct choices even give distinct weight multisets. This proves the theorem.

## Every type count from eight onward

For $t=2r+3$, add one voter of weight $q$ who wins alone. This creates a new type since all old singletons lose. The old lower bound still applies by restriction, and the new voter must weigh at least $Q\ge q$. Equality forces the old optimum and new weight $q$. Thus the number remains exactly $2^r$. For either parity and $t\ge8$ we have $r=\lfloor(t-2)/2\rfloor\ge3$ and $2^r>2r+1\ge t-2$.

This refutes the stated upper bound. The count is exact for these games. For unbounded multiplicity at every fixed type count from five onward, see [FIXED.md, §6](FIXED.md). The smallest possible counterexample remains undetermined here.

The two light groups and quota argument build on [Freixas and Kurz, §3, Lemma 3.3](https://arxiv.org/pdf/1103.0868v2#page=10). The key change is to use several disjoint winning pairs whose one-unit choices are independent. The proof above requires no computation.
