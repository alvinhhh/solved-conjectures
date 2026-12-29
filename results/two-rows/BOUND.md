# A bound on voter types and a failure of the fixed-row extension

[Overview](README.md) · [The two-row theorem](PROOF.md) · [Example checker](verify_seed.py)

**Theorem.** In a finite complete simple game with $r$ shift-minimal winning profiles and no ordinary trade of length two, the number $t$ of voter types satisfies

$$
 t\le 1+2r(r+1).
$$

Consequently the existence assertion of [Freixas, Freixas and Kurz, arXiv:1603.00329v2, Lemma 6.5, p. 19](https://arxiv.org/pdf/1603.00329v2#page=19) is false. The contradiction already occurs for $r=2$ and robustness parameter $m=2$.

## Conventions and earlier work

Types are the actual equivalence classes of voter desirability, in decreasing order. Vetoers and null voters count when present. The $r$ rows in the source are the minimal winning participation profiles under comparison of all prefix sums. A profile is a vector of counts, one per type. This is the [Carreras–Freixas parametrization](https://doi.org/10.1016/0165-4896(96)00815-3).

An ordinary trade of length $j$ consists of $j$ winning and $j$ losing coalitions with the same multiplicity of each named voter on the two sides. Repetitions are allowed. The parameter $m$ in Lemma 6.5 means absence of trades of lengths through $m$ and existence of one of length $m+1$. The lemma claims that one may increase $t$ by one while preserving both $m>1$ and $r$. The argument below uses arbitrary winning coalitions. A [separate argument](INVARIANT.md) disproves the corresponding existence assertion for the invariant test in Lemma 6.4.

The [binary-prefix lifting lemma of s66lem, Lemma A.2](https://github.com/Okidoki9903/unsolved-science/blob/0ffa5535b675677d2d66b45827fe9b9a8aa14ffd/submissions/solutions/ARXC-30163/artifacts/s66lem-freixas-kurz-section-8-trade-robustness-theorems/SOLUTION.md) already addresses the extension issue. It preserves the ordinary robustness level as the number of voter types increases. It imposes no fixed row count. The bound here shows why that distinction is necessary.

## How many boundaries can one row witness?

Let $n_i$ be the size of type $i$. Work with **omissions**, the counts of voters left out of a coalition. An omission is winning when the retained voters win. For a vector $x$ write $X_j=\sum_{i=1}^j x_i$, with $X_0=0$. Winning omissions form a down-set under the prefix order. Its maximal elements are the complements of the $r$ source rows. In the next two paragraphs a row $q$ means one of these maximal omissions.

Put
$$
 I(q)=\{i:1\le i<t,\ q_i<n_i,\ q_{i+1}>0\}.
$$
Every boundary between consecutive types lies in some $I(q)$. Indeed, strict desirability gives a winning coalition that loses on exchanging one voter of type $i$ for one of type $i+1$. Its omission $x$ has $x_i<n_i$ and $x_{i+1}>0$. The exchange increases just prefix $i$ by one. Choose a row $q$ dominating $x$. We must have $Q_i=X_i$, since otherwise $q$ would also dominate the losing omission. Hence $q_i\le x_i$ and $q_{i+1}\ge x_{i+1}$.

Fix $q$. For every other row $p$, mark one prefix $j$ with $P_j<Q_j$. Such a prefix exists by incomparability. A feasible omission keeping at least $Q_j$ at every marked prefix and strictly exceeding $Q$ somewhere must lose. No row dominates it.

Suppose $I(q)$ contains $2r+3$ indices $i_1<\cdots<i_{2r+3}$. Take the $r+1$ triples
$$
 (a,b,c)=(i_{2s-1},i_{2s},i_{2s+1}),\qquad 1\le s\le r+1.
$$
The intervals of class indices $[a+1,c]$ are pairwise disjoint. Since there are at most $r-1$ marks, at least two intervals contain none. For each of those two triples use the changes
$$
 U=e_b-e_{b+1},\qquad V=e_c-e_{a+1},
$$
where $e_i$ is the $i$th unit vector. Both changes are feasible separately at $q$ by the defining inequalities at $a,b,c$. They are feasible together because $a+1\le b<b+1\le c$ and coincident endpoints cancel. In prefixes $U$ adds one just at $b$, and $V$ subtracts one on $[a+1,c-1]$, including $b$. Thus $q+U+V$ is dominated by $q$ and wins.

Label the two triples by 1 and 2. We have
$$
 (q+U_1+V_1)+(q+U_2+V_2)
 =
 (q+U_1+V_2)+(q+U_2+V_1).
$$
On the right the changes are feasible by disjointness. Each crossed omission exceeds $Q$ at its own $b$ and keeps every mark unchanged, so both lose. To lift this equality to named voters, fix a cyclic ordering in each class. On each side start at the same voter and take successive blocks of the specified lengths without resetting between coalitions. Feasibility prevents repetitions inside a block. Equal class totals ensure equal multiplicities for every voter. Complementing the omissions gives an ordinary two-trade.

Thus each $|I(q)|\le2r+2$. Covering all $t-1$ boundaries proves the theorem.

## A starting game and the existential contradiction

Use the eleven-voter $M_2$ [displayed on p. 20](https://arxiv.org/pdf/1603.00329v2#page=20) and generalized in [Lemma 8.3, p. 22](https://arxiv.org/pdf/1603.00329v2#page=22). In **participation** coordinates take
$$
 n=(3,3,5),\qquad R=(1,1,2),\qquad S=(0,1,4).
$$
Winning means dominating $R$ or $S$ in prefixes. The two rows are incomparable. In $R$ either adjacent downgrade causes a loss, so all three types are distinct. The identity
$$
 3R=(3,0,0)+(0,3,1)+(0,0,5)
$$
gives a three-trade by cyclic assignment. The absence of a two-trade follows by the short size argument in [Section 9](PROOF.md#9-sharpness). The [finite check](verify_seed.py) also tests every pair of named coalitions on each side, including repeated coalitions.

In particular, the set of type counts realized with exactly two rows and shortest ordinary trade three is nonempty. The theorem bounds it by 13. Let $t_*$ be its largest member and take a game realizing it. Applying Lemma 6.5 to that game would put $t_*+1$ in the same set. Equivalently, eleven successive applications starting from $M_2$ would produce 14 types. This disproves the universal existence assertion without needing the exact value of $t_*$. It does not single out the first step from three types to four as impossible.

## The projection in the proposed proof

There is also a separate defect in the proposed construction. Read the no-null case on p. 19 as adjoining a weakest class of size two and appending a one to each row, correcting the repeated index in the display. With $M_2$ this gives
$$
 A=(1,1,2,1),\qquad B=(0,1,4,1).
$$
Then
$$
 2A=(0,1,3,2)+(2,1,1,0).
$$
The right-hand profiles have prefixes $(0,1,4,6)$ and $(2,3,4,4)$. Neither dominates $(1,2,4,5)$ or $(0,1,5,6)$, the prefixes of the two rows. They both lose. Yet deleting the last coordinate of the second profile gives an old winner. This invalidates the projection step under that reading of the construction. The bound and the maximality argument above are independent of how the display is read.
