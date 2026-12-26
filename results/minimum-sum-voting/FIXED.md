# Five voter types allow arbitrarily many minimum-sum representations

**Theorem.** For every integer $k\ge3$ there is a weighted game with $5k$ voters in exactly five equivalence classes and exactly $2k-2$ minimum-sum integer representations. All of these representations preserve the classes, even when unequal weights within a class are allowed in the optimization.

Josep Freixas and Sascha Kurz, [*On minimum integer representations of weighted games*, §3.2, Conjecture 3.8, p. 14](https://arxiv.org/pdf/1103.0868v2#page=14), proposed an upper bound of $t-2$ for $t$ classes. The theorem rules out **any finite bound depending only on $t$**. Section 6 gives unbounded multiplicity separately for every fixed $t\ge5$. The relevant [definitions appear on pp. 7–8](https://arxiv.org/pdf/1103.0868v2#page=7). An integer representation has nonnegative integer weights and integer quota. A coalition wins exactly when its weight is at least the quota. The minimized sum counts all voters with multiplicity and excludes the quota. Preserving types means giving equal weights to voters whose exchange never changes the outcome.

For $k=3$ the example has quota $72$, three voters of weight $20$, four of weight $13$, six of weight $12$, and two more voters with respective weights
$$
(28,44),\quad(29,43),\quad(30,42),\quad(31,41).
$$
These are the four minimizing assignments, each of total weight $256$. The conjecture permits only three.

## 1. The game

Write
$$
d=2k-2,\qquad z=kd,\qquad y=z+1,\qquad x=2z-d,\qquad q=2kz.
$$
Take three groups of voters $A,B,C$ and two further voters $P,R$.

| Group or voter | Number | Weight per voter |
| --- | ---: | ---: |
| $A$ | $k$ | $x$ |
| $B$ | $d$ | $y$ |
| $C$ | $2k$ | $z$ |
| $P$ | $1$ | $p$ |
| $R$ | $1$ | $q-p$ |

Use quota $q$ and any integer
$$
p_0=3z-2d\ \le p\le\ 3z-d-1=p_1.
$$
There are $d$ choices. The five weights are strictly ordered as $z<y<x<p<q-p$.

## 2. Why the choices are equivalent

A coalition from the first three groups has a weight of the form
$$
s=i x+j y+\ell z=(2i+j+\ell)z-id+j,
\quad 0\le i\le k,\quad 0\le j\le d,\quad 0\le\ell\le 2k.
$$
If both $P,R$ are present, the coalition wins. If both are absent, $p$ is irrelevant. With $R$ alone added, the threshold for $s$ is $p$. With $P$ alone added, it is $q-p$. We check the two gaps between the possible thresholds.

**Lower gap.** There is no attainable $s$ in $[p_0,p_1-1]$. With no $A$ voter, at most two voters weigh at most $2z+2<3z-2d$ and at least three weigh at least $3z$. A lone $A$ voter weighs $x<p_0$, and an $A$ voter together with any other voter from the three groups weighs at least $x+z=3z-d>p_1$.

**Upper gap.** Put $b=2k-3$. There is no attainable $s$ in
$$
[q-p_1,q-p_0-1]=[bz+d+1,bz+2d-1].
$$
Write $u=2i+j+\ell$. If $u\le b$, then $s\le bz+d$. If $u\ge b+2$, then $s\ge(b+2)z-kd=(b+1)z>bz+2d-1$. In the remaining case $u=b+1=2k-2$, so $i\le k-1$ and
$$
s=bz+(k-i)d+j.
$$
For $i\le k-2$ this is at least $bz+2d$. For $i=k-1$ it forces $j=\ell=0$ and gives $bz+d$.

These exclusions prove that every choice gives the same outcome for every coalition, with the identities of $P$ and $R$ fixed.

## 3. Exactly five types

Equal weights give equivalence within each group. The following exchanges separate consecutive weights. Profiles in parentheses give the counts from $A,B,C$.

- The coalition $(1,d,0)$ weighs $q$. Replacing a $B$ voter by a $C$ voter makes it lose.
- The coalition $(k,0,1)$ weighs $q$. Replacing an $A$ voter by a $B$ voter makes it lose.
- The coalition $(k-2,0,2)$ weighs $q-p_0$. Adding $P$ wins, while adding another $A$ voter loses.
- The coalition $(1,0,1)$ weighs $3z-d=p_1+1$. Adding $R$ wins, while adding $P$ gives at most $6z-2d-1<q$.

Since the order by weight is a desirability order, the strict comparisons separate all five classes. All voters are non-null. Each lies in a positive-weight coalition of exact weight $q$, using $(1,d,0)$, $(k,0,1)$, $(0,0,2k)$ or $\{P,R\}$.

## 4. A lower bound for arbitrary integer representations

Take an arbitrary integer representation of the game, with quota $Q$, mean weights $X,Y,Z$ in $A,B,C$ and individual weights $P',R'$ on the last two voters. Averaging over all coalitions of any specified group profile gives its score at these means. For a winning profile the average is at least $Q$. For a losing profile it is at most $Q-1$ by integrality, even though the means may be fractional.

The profile $L=(1,d-1,1)$ weighs $q-1$ originally. Compare it with the three winning profiles $(1,d,0)$, $(0,0,2k)$ and $(k,0,1)$, each originally of weight $q$. Subtracting the losing inequality gives
$$
Y-Z\ge1,\qquad
-X-(d-1)Y+(d+1)Z\ge1,\qquad
(k-1)X-(d-1)Y\ge1.
$$
The first two imply $X\le2Y-(d+2)$. Combining with the third gives
$$
1\le(k-1)X-(d-1)Y\le Y-(k-1)(d+2).
$$
Hence $Y\ge (k-1)(d+2)+1=z+1=y$. Substitution into the third inequality gives $X\ge x$, and then the second gives $Z\ge z$, since the displayed inequalities are equalities at $(x,y,z)$. Applying the losing inequality to $L$ now yields
$$
Q\ge X+(d-1)Y+Z+1\ge q.
$$
Finally $P'+R'\ge Q$ since this pair wins. The total weight is therefore at least
$$
kX+dY+2kZ+P'+R'\ \ge\ kx+dy+2kz+q,
$$
attained by all $d$ displayed assignments.

## 5. Exhaustion of minimizers

Equality forces $X=x$, $Y=y$, $Z=z$, $Q=q$ and $P'+R'=q$. The coalitions of profile $L$ have average weight $q-1$ and each has weight at most $q-1$. Hence every one weighs exactly $q-1$. Each group contributes a positive proper subset to $L$, so exchanging any two voters of the same group shows that their individual weights coincide. Thus every minimizing representation uses the displayed weights on the first three groups.

The profile $(k-2,0,2)$ wins with $P$, forcing $P'\ge p_0$. The profile $(k-1,0,0)$ weighs $bz+d$ and loses with $P$, forcing
$$
P'\le q-1-(bz+d)=p_1.
$$
As $R'=q-P'$, the list is exhaustive, with $p_1-p_0+1=d=2k-2$ solutions. All preserve types. The strict order of the five weights ensures distinct multisets even under relabelling. This proves the theorem.

## 6. Every fixed number of types at least five

**Corollary.** For any $t\ge5$ and $k\ge3$, there is a game on $5k+t-5$ non-null voters of exactly $t$ types with exactly $2k-2$ minimum-sum integer representations, all preserving types.

For an arbitrary representation of total weight $T$ and quota $Q$, write $D=T-Q$. In our five-type game both have simultaneous lower bounds
$$
Q\ge q,\qquad D\ge kx+dy+2kz
$$
by §4. The simultaneous minimizers are exactly the representations in §5. Write the two lower bounds in general as $q_*,D_*$ and suppose they are simultaneously attained. Then $T\ge q_*+D_*$, with equality precisely at their simultaneous minimizers.

There are two ways to add a voter of weight $v$.

1. Make the new voter win alone and otherwise keep the old game. Every representation restricts to an old representation of quota $Q$ on the other voters, and $v\ge Q$. The new quota and total minus quota are $Q$ and $D+v$, bounded below by $q_*$ and $D_*+q_*$. Simultaneous equality is equivalent to old simultaneous equality and $v=q_*$. Conversely that choice implements the rule.
2. Require the new voter to be present and the remaining coalition to win in the old game. In every representation, subtract $v$ from the new quota to obtain the old quota $Q$ on coalitions containing that voter. It is positive since the new voter alone loses. All old voters together lose without the new voter, so $T<Q+v$, or $v\ge D+1$. The new quota and total minus quota are $Q+v$ and $D$, bounded below by $q_*+D_*+1$ and $D_*$. Simultaneous equality is equivalent to old simultaneous equality and $v=D_*+1$. Conversely that choice implements the rule.

Thus each operation extends every minimizer in exactly one way. Start with operation 1 and alternate. Originally nobody wins alone. After operation 1 no voter is required in every winning coalition, and after operation 2 nobody wins alone. Thus each new voter has a type distinct from all existing types. Old equivalences and distinctions persist, as is seen by fixing the added voter absent in operation 1 or present in operation 2. The new voter and all old voters remain non-null. After $t-5$ operations the count is unchanged, proving the corollary.

## Checks and scope

[fixed.py](fixed.py) verifies every coalition profile for $3\le k\le12$, finds witnesses separating every pair of types, recovers the full interval of admissible values of $p$ from the outcomes, and independently produces nonnegative rational linear combinations certifying the three lower bounds. Run `python3 -B fixed.py` to reproduce. For $k=3$ the script also compares all labelled coalitions and checks the added-voter construction up to eleven types. The proof for all $k$ uses no computation.

These results do not determine whether fewer than five types suffice for unbounded multiplicity, or the smallest electorate giving a counterexample.
