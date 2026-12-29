# Which intermediate numbers of voter types occur?

[Sharp bound](COUNT.md) · [Weighted construction](CLASSES.md) · [Three-row examples](COMMON.md)

Write $r$ for the number of shift-minimal winning profiles and $t$ for the number of intrinsic voter types. The attainable pairs for weighted games are exactly
$$
 r=1,\quad 1\le t\le4,\qquad\text{or}\qquad r\ge2,\quad 2\le t\le(r+1)^2.
$$
The same list holds under the weaker requirement that there be no ordinary two-trade.

There is also a large range with specified trade lengths. For every $m\ge3$ and $r\ge3$, all values
$$
 4\le t\le (r-1)^2+2
$$
occur with the set of positive ordinary trade lengths exactly $m\mathbb Z_{>0}$. Here we assert existence throughout the interval. The upper endpoint is a construction bound.

## Attaching groups to a terminal game

Fix any complete simple game $H$ with $J$ shift-minimal winning profiles and $w$ intrinsic types. For each $g\ge1$ the [weighted construction](CLASSES.md) allows us to add $g$ rows and
$$
 \sum_{K=2}^{g+1}(2K+1)=(g+2)^2-4
$$
types while retaining exactly the same set of ordinary trade lengths.

Use its groups $j=1,\ldots,g$ with $K_j=g-j+2$ and the same three digits per stage. Replace the final six voters by the voters of $H$. An omission wins on the first strictly smaller digit and loses on the first strictly larger digit. On equality throughout, use the decision of $H$ on its own voters.

These groups act as a single leading integer score, with the players of $H$ at price zero for this score. All group prices are positive and have the same ordering as before. Thus additions and upgrades between groups or toward a group preserve victory, and comparisons within $H$ are unchanged since full equality is attainable. If $H$ is weighted, choose integer weights for it and put its omitted weight last in the test, choosing a sufficiently large base. Integer weights always exist for a finite weighted game, since the strict gap between winning and losing scores survives sufficiently small rational perturbations that preserve nonnegativity.

For each first strict victory the old proof gives one maximal winning omission, taking the entire remaining electorate. For equality in all groups, take the same earliest possible omissions in each list as in the final row of that proof. This gives a common initial part followed by any one of the $J$ maximal winning omissions of $H$. These last rows are incomparable because their initial parts coincide. The two class endpoints in the first differing group still distinguish rows making different decisions there. The boundary witnesses inside each group work unchanged. At the last seam, use the row deciding strictly in the last group. It omits all of $H$, and moving one of those omissions up to the vacant place in the pair of price six in that group takes the digit strictly above its target. Conversely, any boundary witness within $H$ can be used on equality. This proves both counts.

In any ordinary trade the leading integer scores sum to the same value on both sides. All winning omissions score at most the leading target and all losses at least that target. Thus every omission is tied and restriction to the voters of $H$ gives a trade of the same length. Conversely extend every coalition of a trade in $H$ by a fixed choice attaining equality in the groups. The extension balances every voter individually.

## Varying the first group

Assume $H$ has no winning singleton. Fix $g$ and leave the last $g-1$ groups intact, with list parameters $g,g-1,\ldots,2$. Together with $H$ these form a game $F$ with no winning singleton. Indeed if there is any group, even after one voter is retained its first group still omits at least $2K-2>K-1$ list voters, or its selector is omitted. We can add a first group contributing one extra row and any specified number $k$ of new types from $1$ to $2g+3$.

* **For $k\ge4$**, use $K=\lfloor k/2\rfloor$ in that first group. Include its selector exactly when $k$ is odd. If absent, set the selector digit to zero. Use only the $K-2$ later corrections belonging to its list. That is, include its pair in the correction sum at stages $2$ through $K-1$, subtracting one in the target for each included pair, and omit it at subsequent stages. Every correction target remains the sum of the individual minima. In a row deciding at stage $i>1$, or $i=g+1$ for final equality, the formula for the first list in [the construction](CLASSES.md) now uses $f=\min(i-1,K-1)$. This follows by counting the fixed pairs. Each necessary $f$ occurs since $K\le g+1$. All boundary witnesses other than that of the omitted selector are retained. The two incomparability positions in the first list and just after its $y$ are unchanged.
* **For $k=1$**, put two equivalent voters ahead of $F$ and compare their omitted count to one. Accept zero, reject two and consult $F$ at one. The new maximal omission takes zero from this pair and all of $F$. The others take one from the pair and a maximal winning omission of $F$. They lead in the pair and trail in total because $F$ has no winning singleton. Moving one omission from the first type of $F$ to the pair in the new row loses, also by the singleton condition.
* **For $k=2$**, add a vetoer before the pair in the preceding rule. There is no further row because the vetoer has to participate. The pair contains no vetoer, as the tied case shows.
* **For $k=3$**, use three classes of capacities $(2,1,2)$ with omitted counts $(l,y,u)$ and compare $11l+10y+6u$ to $21$. Consult $F$ on equality. Only $(1,1,0)$ ties. The greatest strictly accepted omission on these three classes is $(1,0,1)$. Indeed $l\le1$ and $l+y\le1$ for strict acceptance, and the cheapest three positions cost $22$. The strict row takes all of $F$, so it leads the tied rows in total but trails after $y$. For the first boundary move the omission at $y$ up in the tied row. For the second move one omission at $u$ up to $y$ in the strict row, giving equality with empty participation in $F$. For the seam move an omission of the first type of $F$ into the vacant place at $u$ in the strict row, raising the score to $23$. Every one of the three moves loses.

These rules all preserve the trade lengths by the same score argument. They preserve weightedness when the terminal game is weighted, and leave no winning singleton. For $k=3$ this last fact follows since the total new price is $44$ and no new voter has weight above $11$. Thus with $g$ new rows we realize all type counts from $w+(g+1)^2-4+1$ to $w+(g+2)^2-4$.

## The two applications

For weighted games the upper bound follows from [the sharp theorem](COUNT.md), and a one-type game has only one row. For one row we realize one or two types by unanimity of two voters, without or with a null voter. Three or four types are supplied by the six-voter tail of [the construction](CLASSES.md), dropping or keeping its null voter. None of these games has a winning singleton.

Induct on $r\ge2$. Two types are furnished by $r-1$ voters of weight two and $2r$ of weight one, with quota $2r$. The minimal rows are $(j,2r-2j)$ for $0\le j<r$. They are incomparable and exhaust the minimum profiles at each first count, and replacing a weight-two participant at equality by an available weight-one voter proves strictness. No singleton wins. Applying the $k=1$ rule to each example for $r-1$ covers $3$ through $r^2+1$ types and also gives two types when $r=2$. The first-group variation with $g=r-1$ and the four-type tail supplies $r^2+1$ through $(r+1)^2$.

For prescribed lengths use [the three-row game](COMMON.md), or [the four-type game for any larger number of rows](MORE.md). Each has neither a winning singleton nor a vetoer nor a null voter. Indeed its maximal winning omissions miss at least two places of the electorate, one row omits voters of the first type, and removing a last-type participant from the tied winner complementary to $A$ causes defeat. We may add one vetoer and one null, separately or together, with no change in the row count or trade lengths. Every winning coalition must include the vetoer, so balance forces this on the losing side as well. Nulls can just be projected away. In the maximal winning omissions the extra coordinates are fixed at zero for the vetoer and full for the null, preserving the old comparisons.

Put $G=r-3$. For each $g=0,\ldots,G$, start with $J=r-g$ rows and $w=4,5,6$ types as just described. For $g=0$ this gives $4,5,6$. For $g\ge1$ the first-group variation fills the intervals from $(g+1)^2+1$ through $(g+2)^2+2$, using the three choices of $w$. Their union has the claimed endpoints. $\square$
