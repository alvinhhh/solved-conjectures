# A symmetry that moves every component

[Question and sources](README.md) · [Formal theorem](../../lean/NeutralRule.lean) · [Finite check](verify.py)

**Theorem.** There is a profile of 54 strict rankings on 2,958 candidates for nine seats with the following properties.

1. Some committees satisfy rank-PJR+.
2. A permutation of the candidates preserves the multiset of rankings and sends every rank-JR committee to a different connected component of the rank-JR graph.

Consequently no anonymous neutral rule with nonempty rank-PJR+ outputs can always connect its outputs through rank-PJR+ committees. The same impossibility holds even if both outputs and intermediate committees are required only to satisfy rank-JR.

## The selection problem

At rank $r$ a voter approves the first $r$ candidates of her ranking. Call a voter represented if she approves a winner. The quota here is $q=54/9=6$. A committee satisfies rank-JR if at every rank there is no group of at least six unrepresented voters who all approve the same candidate. For rank-PJR+, whenever at least $6\ell$ voters all approve some unelected candidate at a common rank, at least $\ell$ distinct winners must appear in the union of their approved sets. Taking $\ell=1$ gives rank-JR, since voters sharing an elected candidate are already represented.

Two size-nine committees are adjacent when they exchange one member. A rule returns a nonempty set of committees. Its outputs can be connected through a given axiom even when the intermediate committees are never selected by the rule. If a candidate permutation $T$ preserves the multiset of rankings, anonymity and neutrality together require that selecting $W$ also selects $TW$. It therefore suffices to establish property 2 for **every** rank-JR committee.

## A strict profile with symmetry

Use a $3\times3$ grid with coordinates modulo three. Each cell $(i,j)$ has three pairs of voters, one grid pair and two private pairs distinguished by layers 1 and 2. Call each pair a block. There are 27 blocks.

The six line candidates are the rows $r_i$ and columns $c_j$. Each cell $s=(i,j)$ has three further names $h_s,f_s,g_s$. The first three positions are as follows.

| Voters in the cell | First | Second | Third |
|---|---|---|---|
| First grid voter | $r_i$ | $c_j$ | $h_s$ |
| Second grid voter | $c_j$ | $r_i$ | $h_s$ |
| All four private voters | $h_s$ | $f_s$ | $g_s$ |

For each three-element set $A$ of blocks, introduce one candidate $z_A$. Each voter next lists exactly the triple candidates whose sets contain her block. This ends at rank $R=3+\binom{26}{2}=328$. Complete each order with all remaining names. There are $6+27+\binom{27}{3}=2958$ candidates.

Partition the 18 private blocks into six triples, fixing the layer and the difference $j-i$ within each triple. Put each private voter's partition triple first in her triple segment, at rank four.

Define $T$ on cells by

$$
T(i,j)=(j,i+1).
$$

It sends $r_i$ to $c_{i+1}$ and $c_j$ to $r_j$. Carry local names and blocks with their cells, retaining the name type and block layer. Send $z_A$ to $z_{TA}$. The difference $j-i$ becomes $1-(j-i)$, so this permutes the six partition triples.

Number the two voters of each block by bits, using zero for the row-first voter in a grid block. Send voter $(u,e)$ to $(Tu,1-e)$. All voter orbits have length six. A return needs an even number of steps and $T^2$ translates both coordinates by one. Choose a compatible full order at one voter of each orbit and transport it successively by $T$. After six steps every candidate is back where it started. The ranking prescriptions are preserved, including the order of the two lines and the designated fourth positions. This gives the required symmetry of **complete** strict rankings.

## A proportional outcome

Elect the three rows and six private partition triples. No candidate has six first places. At ranks two and three each candidate has at most six supporters, so only $\ell=1$ can matter. Every candidate with six supporters there has a grid voter among them, and that voter already approves an elected row.

From rank four onward, assign each grid voter to her row and each private voter to her partition triple. Every assignment is approved and each elected candidate receives exactly six voters. Thus any $6\ell$ voters collectively see at least $\ell$ elected candidates. This proves property 1.

## What a single swap can change

Fix an arbitrary rank-JR committee $W$. Only three ranks will be used.

* **Rank two.** If no column is elected, all three rows must be elected. The three grid blocks of any missing row would otherwise be unrepresented and would share that row. The converse with rows and columns exchanged also holds.
* **Rank three.** If neither line through a cell is elected, at least one of its three local names must be elected. Otherwise all six voters in the cell are unrepresented and share $h_s$.
* **Rank $R$.** At most two blocks are unrepresented. Any three such blocks give six unrepresented voters approving their common triple candidate.

Give each candidate a set of three blocks. For a line use its three grid blocks, for a triple candidate its defining triple, and for a local name all three blocks of its cell. This last convention enlarges the actual support of $f_s$ and $g_s$, which appear only at the two private blocks by rank $R$. The union of the nine assigned sets must cover **at least 25 blocks**. Consequently each winner has at least one block that no other winner covers, since eight sets cover at most 24.

**Swap lemma.** If an exchange removes a line while preserving rank-JR, the incoming candidate cannot be a parallel line. The eight retained candidates have pairwise disjoint assigned sets.

Suppose row $r_i$ leaves. In the new committee all three cells of row $i$ need a column or a local winner by rank three. Each possible incoming candidate can fill this need at at most one cell, and a different row cannot fill it anywhere. Some grid block of row $i$ was covered by no other old winner. Its cell must therefore be served by the incoming candidate. This rules out a parallel line. The retained winners cover at least two of the three grid blocks of the removed row, so removing it decreases the covered union by at most one. Eight sets of size three must now cover at least 24 blocks, forcing pairwise disjointness. The column case is identical.

## No component survives the symmetry

Whether at least two rows are elected is invariant along a path. Indeed, at a transition from two rows to one, the two-row endpoint must contain a column by rank two. The retained row intersects this column, violating the swap lemma. Reversing paths rules out the opposite transition. The same holds for columns.

Suppose $W$ reaches $TW$. Since $T$ interchanges rows and columns, the two invariants must agree throughout this path.

* If both are true, removing any line would leave an intersecting row and column. This contradicts the swap lemma.
* If both are false, removing a row cannot insert another row by the lemma. This would leave no rows and would require three columns, a contradiction. The same argument applies to columns.

Therefore no line is removed anywhere along the path, including the reverse path. The set of elected lines must be invariant under $T$. But $T$ acts as a single six-cycle on lines. Electing none violates rank two. Electing all six leaves every row covered by the three columns, contrary to the existence of a block covered only by that row. This proves property 2 and the theorem.
