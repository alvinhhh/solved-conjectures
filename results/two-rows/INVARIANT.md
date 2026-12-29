# A finite bound for the invariant test

[Overview](README.md) · [Ordinary trades](BOUND.md) · [Starting game](verify_seed.py)

**Theorem.** If a finite complete simple game with $r$ shift-minimal winning profiles has no invariant trade of length two, its number $t$ of intrinsic voter types satisfies
$$
 t\le r(r+1)^2+1.
$$

Consequently the fixed-row extension in [Freixas, Freixas and Kurz, arXiv:1603.00329v2, Lemma 6.4, p. 19](https://arxiv.org/pdf/1603.00329v2#page=19) is false even as an existence assertion. The bound applies to the invariant test itself. It does not require ordinary two-trade robustness.

## Conventions

[An invariant trade](https://arxiv.org/pdf/1603.00329v2#page=5) balances each voter individually between lists of equally many winning and losing coalitions. Every winner must be shift-minimal. Repetitions are allowed. We describe a coalition by its **omission** vector in the $t$ voter types, ordered from strongest to weakest and of sizes $n_i$. Types include vetoers and nulls when present.

A row $q$ below is the omission vector of a shift-minimal winner. Write $Q_j=\sum_{i\le j}q_i$, and similarly for other vectors. By the [prefix characterization](https://arxiv.org/pdf/1603.00329v2#page=9), $x$ wins exactly when $X\le Q$ pointwise for at least one row. The $r$ row paths are pairwise incomparable.

If two rows $q,p$, possibly equal, and two feasible losing omissions $x,y$ have $q+p=x+y$, this gives the prohibited trade. Indeed in each class take successive cyclic blocks of voters of sizes $q_i,p_i$ on one side and $x_i,y_i$ on the other, starting at the same voter on the two sides. There is no repetition within one block, and equal total lengths give equal incidence counts. Take complements. The two winning profiles have stayed exactly at rows.

For each row $q$, choose a set of marks $M_q$ by marking, for each other row $p$, a position $j$ with $Q_j>P_j$. Thus $|M_q|\le r-1$. A feasible omission whose path is at least $Q$ on $M_q$ and exceeds $Q$ somewhere loses. No other row can dominate it, and neither can $q$.

## Interior entries

A row $q$ has at most $r+2$ indices with $0<q_i<n_i$. In fact, list these indices as $a_1<\cdots<a_s$. The claim is immediate for $s\le1$, so suppose $s\ge2$. Of the $s-1$ disjoint integer intervals $[a_j,a_{j+1})$, at most $r-1$ can contain a mark of $q$. If at least three were unmarked, choose the first and last of these, written $[a,b)$ and $[c,d)$. Then $a<b<c<d$. Put
$$
 v=e_a-e_b-e_c+e_d.
$$
Both $q+v$ and $q-v$ are feasible, both preserve the marks and each rises above $Q$ in one of the two intervals. This gives two losses against two copies of $q$, a contradiction. Thus $s-1\le r-1+2$.

## Disappearances

At each boundary $i<t$ select one witnessing row $q$ with
$$
 q_i<n_i,\qquad q_{i+1}>0.
$$
Such a row exists by strict desirability. A winning omission that loses after transferring one omission from $i+1$ to $i$ is dominated in prefixes by some row. That row must agree at prefix $i$, since the transfer raises only this prefix and causes a loss. It therefore also has the two required inequalities.

Fix a row $p$. A **disappearance** of $p$ is a boundary $i$ with
$$
 p_i>0,\qquad p_{i+1}=0.
$$
We assign it to the selected witness $q$ of this boundary, necessarily different from $p$. First set aside the at most $r-1$ disappearances at marks of $p$. This cost is paid once for $p$, irrespective of the witness.

For a fixed $q\ne p$ there are at most $|M_q|+2$ remaining disappearances assigned to $q$. Indeed, suppose there are more and let $a$ be the first. No two disappearances of $p$ are consecutive. Among the indices after $a$, successive pairs $b<c$ thus give disjoint, nonempty intervals $[b+1,c)$. There are more of these intervals than marks of $q$. Choose one containing no such mark. Set
$$
 v=e_a-e_{a+1}-e_{b+1}+e_c .
$$
The omissions $q+v$ and $p-v$ are feasible. At $a,c$ the row $q$ has space and $p$ has an omission. At $a+1,b+1$ the row $q$ has an omission and $p$ has none. The four positions are distinct.

In prefixes $v$ rises by one at $a$, falls by one throughout $[b+1,c)$, and vanishes elsewhere. The path for $q+v$ exceeds $Q$ at $a$ and does not decrease at any mark of $q$. The path for $p-v$ exceeds $P$ on the nonempty interval and does not decrease at any mark of $p$. Thus both lose, again a contradiction.

## Counting all boundaries

We have bounded the number of disappearances of $p$ by
$$
 |M_p|+\sum_{q\ne p}(|M_q|+2)\le (r-1)+(r-1)(r+1)=(r-1)(r+2).
$$
A **birth** of $p$ is a boundary $i$ with $p_i=0$ and $p_{i+1}>0$. Since births and disappearances alternate, there is at most one more birth than disappearance. Every boundary selected for $p$ is either a birth of $p$ or has $0<p_i<n_i$. Hence each row is selected at most
$$
 1+(r-1)(r+2)+(r+2)=(r+1)^2
$$
times. Counting all $t-1$ boundaries proves the theorem. $\square$

## Why an extension need not exist

Use the [eleven-voter example](BOUND.md) with capacities $(3,3,5)$ and **participation** rows $R=(1,1,2)$ and $S=(0,1,4)$ from [the display on p. 20](https://arxiv.org/pdf/1603.00329v2#page=20). In omissions these rows are $u=(2,2,3)$ and $v=(3,2,1)$. Their prefixes are $(2,4,7)$ and $(3,5,6)$. Both adjacent type boundaries have a witness in $u$.

For an omission $(a,b,c)$ write $s=a+b+c$. Its score is
$$
 5a+4b+3c=a+(a+b)+3s.
$$
Every winning omission scores at most $27$, with equality only at $u$ since $v$ scores $26$. Every losing omission scores at least $27$, with equality requiring $a\in\{0,3\}$. Indeed, $s\le5$ always wins by $v$. At $s=6$ a loss requires $a+b=6$, so $a=b=3$. At $s=7$ a loss requires $a=3$ or $a+b\ge5$, the latter giving $a\ge2$ and score at least $28$. For $s\ge8$ we have $a+b\ge3$ from $c\le5$, so equality forces $a=0$.

In an ordinary two-trade every score would therefore be $27$. The two winners together omit four voters of the first type, while the two losers omit zero, three or six, counting repetitions. This rules out even an ordinary two-trade. In contrast, an invariant three-trade exists in omissions.
$$
 3u=(0,3,5)+(3,0,4)+(3,3,0).
$$
All three terms on the right lose by the two prefix tests. The same cyclic-block argument realizes the equality with named voters. See also [Section 9](PROOF.md#9-sharpness) and [the finite verification](verify_seed.py).

If [Lemma 6.4](https://arxiv.org/pdf/1603.00329v2#page=19) were true, iterating with robustness parameter $m=2$ would give games with two rows, no invariant two-trade and an invariant three-trade for every $t\ge3$. Yet $r=2$ gives $t\le19$. Taking the greatest attainable $t$ in $[3,19]$ gives a step at which even unrestricted choice of a replacement game fails. The identical argument applied to the ordinary test disproves Lemma 6.5, since every invariant two-trade is an ordinary two-trade and the starting game works for both tests. This argument does not determine either last step. The [sharper ordinary bound](COUNT.md) reduces the ordinary upper limit to nine.

More generally, for fixed $r$ and $t>r(r+1)^2+1$, every complete game with these parameters has an invariant two-trade. The unbounded invariant hierarchy cannot hold throughout the large-$t$ region of [Table 3](https://arxiv.org/pdf/1603.00329v2#page=20).

The [earlier counterexample of rgoldman73-dev, Section 2](https://github.com/Okidoki9903/unsolved-science/blob/5728824b31ab8c6b7f40d8ff07a00880057ab131/submissions/solutions/ARXC-30163/artifacts/rgoldman73-dev-conj-itr-t3-lean4-complete-resolution/ARXC30163_SOLUTION.md) already refutes the proposed construction for the invariant lemma. That work also gives valid lifts by adjoining a missing veto or null type. These lifts and the three-type hierarchies are compatible with the finite bound above.
