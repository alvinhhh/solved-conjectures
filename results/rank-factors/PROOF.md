# Three cutoffs rule out factor two

[Question and bounds](README.md) · [Upper bounds](UPPER.md) · [Lean](../../lean/RankCuts.lean) · [Arithmetic and swaps](verify.py)

**Theorem.** For every $1\le\alpha<59/29$ there is a finite strict ordinal profile with two rank-PJR+ committees that are not connected in $\alpha$-rank-JR. In particular, two exact rank-JR endpoints need not be connected in 2-rank-JR.

**Source and scope.** Dong and Peters, [*All’s Fair that Ends Fair? Reconfiguring Proportional Committees with Ordinal Preferences*](https://arxiv.org/pdf/2612.13647v1#page=15), §§2, 4, 7. Theorem 4.3 gives factor 3 for rank-JR endpoints and separately for rank-PJR+ endpoints. Proposition 4.4 rules out every factor below 2 even for rank-PJR+ endpoints and paths tested only for approximate rank-JR. The conclusion prints “rank-PJR (rank-PJR+)” in its open question. We use the explicit axioms and endpoint conditions from §2 and Proposition 4.4. The theorem above strengthens that proposition and does not settle the optimal factor.

Write $q=n/k$. At rank $r$, a voter approves the first $r$ names on their ballot and is unrepresented if none is on the committee. A common candidate approved by at least $\alpha q$ unrepresented voters at the same rank violates $\alpha$-rank-JR. For rank-PJR+, whenever at least $\ell q$ voters approve a common candidate outside the committee at a common rank, their approvals must collectively include at least $\ell$ committee members. Taking $\ell=1$ gives rank-JR. A step exchanges exactly one candidate.

The construction builds on the nearly unrepresented voters in [Proposition 4.4](https://arxiv.org/pdf/2612.13647v1#page=15). That proof controls how many of the original blocks can lose their representatives. Here a second count tracks the candidates chosen in their place. The two counts constrain one particular transition along any proposed path.

The obstruction uses three successive rank cutoffs. The first keeps at most nine seats available for non-row candidates until the path has selected seven members of family $B$. Within this limit, the second cutoff forbids any member of family $E$ when six members of $B$ are present, and the third requires an $E$ when seven are present. A swap taking the count from six to seven cannot also introduce an $E$.

## Profile

Fix an integer $s\ge12$. Set $k=324s$ and $q=29s+1$. Make $k$ rows of voters. Each row has nine ordinary cells of $3s$ voters each in columns $1,\ldots,9$, and a cell of $2s$ voters in column $Z$. In addition, there is a common pool $P$ of $k$ voters. Thus $n=k(9\cdot3s+2s+1)=kq$.

Each row has a distinct row candidate. Three further families are specified by their supporters. For **every** choice of the indicated subsets, independently, make one candidate. The subsets may use voters from arbitrary rows.

| Family | Ordinary columns | Column $Z$ | Pool $P$ |
|---|---|---:|---:|
| $B_i$ | $30s-10$ from column $i$ | 0 | $29s$ |
| $D_I$ | $9s$ from each of three columns in $I$ | $3s-10$ | $29s$ |
| $E_J$ | $9s$ from each of two columns in $J$ | $12s-10$ | $29s$ |

Here $i$ is an ordinary column, and $I,J$ range over all sets of three and two ordinary columns respectively. Each candidate in these families has exactly $59s-10$ supporters. Write $B,D,E$ for the three families.

Use successive common cutoffs $r_B<r_D<r_E$. In the first segment each row voter lists their row candidate first, then all the $B$ candidates they support. Pool voters list just the $B$ candidates they support. In the second segment each voter lists the $D$ candidates they support, and in the third the $E$ candidates they support. Pad each segment at its end to the maximum length of that segment across voters with fresh private candidates, one per missing position per voter. Thus through $r_E$ each private candidate occurs on just one ballot.

## Exact endpoints and completion of the ballots

Let $W$ consist of all row candidates. Construct $W'$ out of $k$ distinct $B$ candidates as follows.

* Partition the rows into groups of nine. For each ordinary column $i$ and each group, take one $B_i$ whose ordinary supporters include all $27s$ voters of that column in those rows. Extend to $30s-10$ arbitrarily. These $9(k/9)=k$ choices are distinct since two whole groups in one column cannot fit into one such set.
* Assign each of these candidates its $27s$ designated ordinary voters, one distinct pool voter, and $2s$ distinct $Z$ voters. Use the entire pool and partition column $Z$ in this way. Choose the pool subset of each candidate to include its assigned pool voter, extending to $29s$ arbitrarily. The $Z$ voters will rank their assigned candidates after the three segments.
* Each ordinary voter puts their assigned member of $W'$ second, just after their row candidate. Each pool voter puts their assigned member of $W'$ first. Order all remaining lists in the three segments arbitrarily subject to the segment rules.
* In position $r_E+1$, each $Z$ voter lists their assigned member of $W'$, and each pool voter lists a row candidate, using a bijection from the pool to the rows. These names have not appeared earlier on those ballots. Complete every ballot with all remaining candidates in any strict order. In particular, an ordinary voter may use any as-yet unlisted name in position $r_E+1$ and continue with the rest. There is such a name since no other row candidate appeared on this ballot through $r_E$.

To verify rank-PJR+, use this observation at a fixed rank. Suppose some voters are assigned to approved committee members with at most $q$ assignments per member, and each outside candidate is approved by fewer than $q$ unassigned voters. Then any group of at least $\ell q$ voters sharing an outside candidate has more than $(\ell-1)q$ assigned voters. Their assigned members alone give at least $\ell$ distinct representatives.

For $W$, through $r_E$ assign the row voters to their own row candidates. Only pool voters are unassigned, and no candidate occurs on more than $29s<q$ pool ballots through this cutoff. Thereafter each row also receives its one pool voter, reaching exactly $q$.

For $W'$, at rank one assign the pool voters to their first choices. Each outside candidate is then approved by at most $29s$ unassigned voters, since each row has that size. From rank two through $r_E$, also assign the ordinary voters as above. Only $Z$ voters are unassigned, and no candidate occurs on more than $12s-10<q$ of their ballots through that cutoff, including row candidates with just $2s$ such voters. Thereafter include the assigned $Z$ voters too, giving exactly $27s+1+2s=q$ per member. Both endpoints therefore satisfy rank-PJR+.

## Necessary conditions on a path

Fix $\alpha_s=(59s-10)/(29s+1)$. For any committee let $t$ be the number of missing row candidates, equivalently the number of selected non-row candidates, and let $b$ count its selected $B$ candidates. Call ordinary column $i$ unused if no $B_i$ is selected. There are at least $9-b$ unused columns. Each swap changes each count by at most one in absolute value.

In all the cases below $t\le10$. At each cutoff, row candidates represent no pool voters and each non-row candidate represents at most $29s$ pool voters. Thus at least $324s-10\cdot29s=34s$ pool voters are unrepresented. In the missing rows we start with $3st$ voters per ordinary column and $2st$ in $Z$, none represented by a row candidate through $r_E$. Selected $B$ candidates represent none of these voters in an unused column or in $Z$. Through $r_E$, each private candidate can represent at most one voter.

Whenever enough unrepresented voters remain in the indicated columns at the corresponding cutoff, take the prescribed subsets and $29s$ unrepresented pool voters. The candidate for precisely those subsets exists and is common to all of them at that cutoff. It cannot be selected, since its supporters are unrepresented. This gives $59s-10=\alpha_s q$ unrepresented voters, a violation.

Three restrictions suffice.

1. **If $t=10$, then $b\ge9$.** Otherwise at $r_B$ an unused ordinary column retains at least $30s-10$ unrepresented voters, even allowing ten private candidates. This gives a $B_i$ violation.

2. **If $t\le9$ and $b=6$, no $E$ is selected.** Suppose instead that there is a selected $E$. At $r_D$ this candidate represents nobody. There are at least three unused ordinary columns.

3. **If $t\le9$ and $b=7$, at least one $E$ is selected.** Suppose instead that none is selected. Work at $r_E$. There are at least two unused ordinary columns.

To finish the last two arguments, under either contrary assumption we have $7\le t\le9$. At the indicated rank at most $t-7$ selected non-row candidates can represent anyone in an unused ordinary column or in $Z$. Indeed, in case 2 we may discard the six $B$ candidates and one inactive $E$ from this count, and in case 3 we may discard the seven $B$ candidates. Each remaining candidate represents at most $9s$ voters per unused ordinary column and at most $3s$ voters in $Z$, since it is a $D$, a private candidate, or inactive at the indicated rank.

Thus each unused ordinary column retains at least
$$
3st-9s(t-7)=(63-6t)s\ge9s
$$
unrepresented voters, and $Z$ retains at least
$$
2st-3s(t-7)=(21-t)s\ge12s.
$$
In case 2, using three unused columns at $r_D$ now yields a $D_I$ violation. In case 3, using two unused columns at $r_E$ yields an $E_J$ violation. This proves both restrictions.

## From ballots to the count conditions

In [the formal argument](../../lean/RankCuts.lean), `project` counts the $B,D,E$ and private winners. The set `unused` records the ordinary columns having no $B$ winner. At each of the three cutoffs take `Remaining` to be the actual numbers of unrepresented pool voters and unrepresented voters from the missing rows in each column.

The pool bound above gives the first inequality of `Coverage`. In an unused ordinary column, the losses from the $3st$ voters are at most $9s$ per active $D$ or $E$ member and one per private member. The losses from $2st$ voters in $Z$ are at most $3s$ per active $D$, $12s$ per active $E$, and one per private member. These give the other two inequalities. The all-subsets construction implies `Safe`. Whenever the remaining populations fit a prescribed support, the resulting common name forces that support to be strictly smaller than $\alpha q$ on any $\alpha$-rank-JR path. This argument needs only arrivals with $t\le10$.

## The separating step

Suppose a path from $W$ to $W'$ existed in $\alpha_s$-rank-JR. Stop at its first committee with $b=7$, which must exist since $b$ goes from zero to $k$ in unit steps. Up to and including this committee, $t\le9$. Indeed, reaching $t=10$ would have required $b\ge9$ by restriction 1.

The preceding committee had $b=6$, so by restriction 2 it had no $E$. The single entering candidate must be a $B$, so the new committee cannot contain the $E$ required by restriction 3. Hence no path exists, even allowing arbitrary detours and the use of private candidates.

Finally,
$$
\alpha_s=\frac{59s-10}{29s+1}\longrightarrow\frac{59}{29}
\quad\text{from below}.
$$
For every $1\le\alpha<59/29$, choose $s$ with $\alpha_s\ge\alpha$. Every $\alpha$-rank-JR path would then also be an $\alpha_s$-rank-JR path. At $s=12$ the threshold equals $2$, which suffices because equality counts as a violation. At $s=13$ the threshold is $757/378>2$. $\square$
