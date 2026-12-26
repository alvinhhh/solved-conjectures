# A unique minimum sum without a componentwise minimum

Josep Freixas and Sascha Kurz ask whether there is a weighted game with a unique minimum-sum integer representation but no minimum integer representation. See [*On minimum integer representations of weighted games*, §6, p. 27, paragraph beginning “Other interesting open problems”](https://arxiv.org/pdf/1103.0868v2#page=27). Under [Definitions 2.12 and 2.14, p. 8](https://arxiv.org/pdf/1103.0868v2#page=8), the first condition minimizes total voter weight. The second asks for simultaneous minimization of every voter's weight.

**Yes.** Take 15 voters. Group $A$ contains five voters of weight $7$, and group $B$ contains seven of weight $5$. With three more voters $U,V,Z$, the following assignments give the same game.

| Quota | $U$ | $V$ | $Z$ | Each in $A$ | Each in $B$ | Total weight |
| --- | --- | --- | --- | --- | --- | --- |
| 35 | 16 | 16 | 19 | 7 | 5 | 121 |
| 35 | 17 | 17 | 18 | 7 | 5 | 122 |

The first representation is the unique minimizer, allowing arbitrary nonnegative integer voter weights and integer quota, including unequal weights within the groups. The second lowers $Z$'s weight, so there is no componentwise minimum.

## The outcomes agree

Light voters are those in $A$ and $B$. No light coalition weighs $16$ or $18$. Two or fewer weigh at most $14$, four or more at least $20$, and three have odd weight. Thus the one-unit changes in a single heavy voter's weight cannot change a result. For $U$ or $V$ the light threshold changes from $19$ to $18$, and for $Z$ from $16$ to $17$.

Either of $U,V$ together with $Z$ reaches $35$ in both assignments. The pair $U,V$ weighs $32$ or $34$, losing alone and winning with any light voter. Coalitions containing none or all three of $U,V,Z$ also agree.

## The minimum sum is unique

Consider any integer representation with quota $Q$, total weights $X,Y$ on $A,B$, and weights $u,v,z$ on $U,V,Z$. Each light group wins, hence $X,Y\ge Q$. Every coalition consisting of two members of $A$ and four of $B$ loses, since originally it weighs $34$. Averaging gives
$$
Q-1\ge \frac25 X+\frac47 Y\ge \frac{34}{35}Q,
\qquad\text{so}\qquad Q\ge35.
$$

The pair $U,Z$ wins. Also $V$ wins with any two members of $A$ and any one member of $B$. Thus
$$
u+z\ge Q,\qquad v+\frac25 X+\frac17 Y\ge Q.
$$
Adding these inequalities and accounting for the unused light weight gives
$$
X+Y+u+v+z
\ \ge\ 2Q+\frac35 X+\frac67 Y
\ \ge\ \frac{121}{35}Q
\ \ge\ 121.
$$
The first table row attains this bound.

Equality forces $Q=X=Y=35$. All losing coalitions in the first average must therefore weigh exactly $34$. Exchanging any two voters within either group shows that weights are constant within each group, necessarily $7$ on $A$ and $5$ on $B$. Equality in the second average forces $v=35-14-5=16$. Interchanging $U,V$ in the same argument gives $u=16$, hence $z=19$. This proves uniqueness, including the quota.

A componentwise minimum would minimize the sum and hence would equal the first row. But the second row has $z=18$. This proves nonexistence.

## Voter equivalence

Both representations also preserve types. To separate a member of $A$ from a member of $B$, take the other four members of $A$. To distinguish $U$ or $V$ from any light voter, take $Z$ alone. To distinguish $Z$ from $U$ or $V$, take one member of $A$ and two of $B$, weighing $17$. These witnesses and equal weights show that the types are exactly $A,B,\{U,V\},\{Z\}$. Thus the same distinction between the two notions of minimum holds if representations are required to preserve types.

This example also illustrates the mechanism behind the independent pairs in [the proof of Conjecture 3.8's failure](PROOF.md). Duplicating the lower-weight member of a pair makes the two choices cost different amounts.

## The same question in the five-type family

The [five-type construction](FIXED.md) gives a second answer in which the amount by which a voter's weight can be lowered is arbitrarily large. Use its notation and $k\ge4$. Take two copies $P_1,P_2$ of the voter of weight $p_0=3z-2d$, and one voter $R$ of weight $q-p_0$. The three groups and the quota are unchanged. The minimum-sum representation is unique. Yet decreasing the weight of $R$ by $k-2$ and increasing both copies' weights by $k-2$ preserves the game.

In fact, put $p=p_0+s$ on both copies and $q-p$ on $R$ for any $0\le s\le k-2$. With at most one copy present, equivalence was proved in §2 of FIXED.md. With both copies and $R$ present, the coalition wins. With both copies and no $R$, write $B=2k-6$. The required group score $q-2p$ lies between $Bz+3d+2$ and $Bz+4d$. No attainable group score belongs to $[Bz+3d+2,Bz+4d-1]$. Indeed, a group score is $u z-id+j$, where $u=2i+j+\ell$.

- If $u\le B$, the score is at most $Bz+d$.
- If $u\ge B+2$, it is at least $(B+1)z\ge Bz+4d$.
- If $u=B+1=2k-5$, then $i\le k-3$. At $i=k-3$ one has $j\le1$, giving at most $Bz+3d+1$. At $i\le k-4$ the score is at least $Bz+4d$.

For uniqueness, use the group means $X,Y,Z$ and quota $Q$ as in §4 of FIXED.md. The same lower bounds hold. One copy wins with $R$ and the other wins with profile $(k-2,0,2)$. Thus the total is at least
$$
2Q+2X+dY+(2k-2)Z\ \ge\ 2q+2x+dy+(2k-2)z.
$$
Equality holds at $s=0$. It forces the quota and all three group means to equal their lower bounds, and the tight losing profile again forces uniformity in each group. Either copy can serve as the one winning with $(k-2,0,2)$, so equality forces both weights to be $p_0$, and then $R$ must weigh $q-p_0$. This proves uniqueness. The alternative with $s=k-2$ lowers $R$ and excludes a componentwise minimum.
