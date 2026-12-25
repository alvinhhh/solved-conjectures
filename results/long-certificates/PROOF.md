# A weighted game with shortest $g$-certificate of length $r$

## The question

[Kvasov and Slinko, *Compositions of Weighted Games and Almost Homogeneity*, §3, p. 11](https://arxiv.org/pdf/2612.30266v1#page=11) ask whether some constant bounds the shortest $g$-certificate in every weighted game failing almost homogeneity. The answer is **no**, even with no dummies. Every length $r\ge3$ occurs as a minimum.

Recall the [definitions on pp. 2–5](https://arxiv.org/pdf/2612.30266v1#page=2). A coalition wins when its weight meets a quota. The distinguished player $g$ is least desirable if replacing $g$ by any absent player preserves a win. Almost homogeneity asks for a weighted representation making all minimal winning coalitions containing $g$ equally heavy. Equivalent least players can be interchanged, so it suffices to fix $g$.

A coalition without $g$ is **pre-swing** if it loses alone and wins with $g$. A $g$-certificate of length $j$ consists of two lists of $j$ coalitions without $g$, allowing repetitions. Each player occurs equally often on the two sides. Every left coalition wins with $g$, every right coalition loses alone, and at least one coalition is not pre-swing.

## The square

Use the strongly rigid magic square construction of [Taylor and Zwicker (1995), Lemma 2.1](https://doi.org/10.1016/0097-3165(95)90016-0). We give the short integer version used in [Lean](../../lean/VoteGrid.lean). In an $r\times r$ square we want positive integral weights $w$ and a target $T$ such that
$$
w(S)=T\quad\Longleftrightarrow\quad S\text{ is one entire row or one entire column}.
$$

Initially give each cell weight one and put $T=r$. For the indicator $x$ of a set impose, one rectangle at a time,
$$
x_{ij}+x_{ab}-x_{ib}-x_{aj}=0 .
$$
Multiply the current weights and target by five, then add the coefficients of this equation to the corresponding weights. The correction on any subset lies between $-2$ and $2$, so equality to the new target holds precisely when equality held before and the new equation holds. Weights stay positive.

A set surviving all tests has size $r$. Pick one occupied cell. If its row and column both have missing cells, take those as the adjacent corners of a rectangle. Its contrast is at least one. Hence its row or its column is full, exhausting the set. Conversely each line survives every test.

The [supplemental checker](verify.py) uses just the rectangles based at one fixed corner and distinct powers of three for their coefficients, with leading weight $3^{(r-1)^2}$ on each cell. Successive reduction modulo three forces each contrast to vanish because its absolute value is at most two. The anchored equations express each entry as a row term plus a column term, implying all rectangle equations. The leading weight exceeds the sum of the powers used for corrections.

## Turning the square into a vote

Scale the cell weights by $2r$ and add one to each cell in the first row $R$. Give $g$ weight $r$ and use quota $2rT+r$. Then every cell weighs at least as much as $g$, so $g$ is least desirable. For a cell coalition $S$ the decisions are

| Base mass | Without $g$ | With $g$ |
|---|---|---|
| $w(S)<T$ | loses | loses |
| $w(S)=T$ | wins only for $R$ | wins |
| $w(S)>T$ | wins | wins |

Indeed the bonus is at most $r$, and at mass $T$ only $R$ receives all $r$ bonus votes. Even adding $g$ cannot bridge the shortfall when the base mass is at most $T-1$.

Every column and every other row is pre-swing. Adjoining $g$ to such a line gives a minimal winning coalition. Removing $g$ loses, and removing a cell reduces the weight by at least as much. The columns together cover every cell, so no player is a dummy.

Suppose a real representation makes the minimal winners containing $g$ equally heavy. Without $g$ all columns and all rows except $R$ then have the same weight. The row $R$ must weigh strictly more because it wins and the columns lose. But summing the rows and summing the columns give the same total. This proves failure of almost homogeneity directly.

## Exact minimum

All rows on the left and all columns on the right form a certificate of length $r$. For the converse, take any certificate. Each left coalition has base mass at least $T$, each right coalition at most $T$. Player counts agree, so the sums of the base masses agree. Equal list lengths now force **every entry to have base mass exactly $T$**.

All entries are therefore lines. The only line that is not pre-swing is $R$. It must occur somewhere and cannot occur on the right. Every cell of $R$ must consequently occur on the right. Each line allowed there covers at most one such cell, which requires at least $r$ entries. This argument works with repeated lines.

## A consequence for substitution

The same examples also rule out a single fixed weighted substitute that detects all failures of almost homogeneity. Fix such a game $H$ with nonnegative weights, total $W$, positive quota $h$, and minimum shortfall $\delta>0$ among losing coalitions. Choose $r>h/\delta$. With $H$ substituted for $g$, retain its weights. Scale the original cell weights $w$ by $M>W+h$, add a bonus of $h/r$ per first-row cell and take quota $MT+h$.

Below level $T$, even the whole substitute and all bonuses are insufficient. Above level $T$, the cells already win. At level $T$ the first row wins alone, and every other line has bonus at most $h/r<\delta$. On those lines exactly the winning coalitions of $H$ suffice. These are precisely the decisions of the composition. A constant substitute, if allowed, just fixes the vote of $g$. This consequence is proved in writing.

## Attribution and verification

Taylor and Zwicker used the square for long certificates of **nonweightedness**. See also [Blanco (2026), §1.1](https://arxiv.org/abs/2606.16172) for balanced families. The game here is weighted. The extra player and the single winning row at the target level turn the line constraint into a lower bound for the different certificates in Kvasov and Slinko’s question. A bounded search found no earlier answer. Priority is unconfirmed.

In [VoteModel](../../lean/VoteModel.lean) a set of cells and the presence or absence of $g$ encode every coalition. `Weighted` requires positive integer weights with $g$ of least weight. `Almost` allows arbitrary real weights. `Cover` requires every player to occur in a minimal winner containing $g$. [VoteWeight](../../lean/VoteWeight.lean) establishes the decision table, [VoteMinimal](../../lean/VoteMinimal.lean) the replacement and minimality laws, and [VoteTrade](../../lean/VoteTrade.lean) and [VoteLines](../../lean/VoteLines.lean) the two list bounds. [VoteAnswer](../../lean/VoteAnswer.lean) rules out all real representations of the required kind and proves the two final theorems.
