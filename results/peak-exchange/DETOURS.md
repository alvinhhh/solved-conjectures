# Arbitrarily many extra exchanges can be necessary

[Connectivity theorem](README.md) · [Finite checker](verify.py)

**Example.** For every positive integer $h$ there are two rank-PJR+ committees on a strict single-peaked profile whose distance under unrestricted swaps is $2h$ and whose distance through rank-PJR+ committees is exactly $3h$. This supplement is a written argument. The Lean theorem proves connectivity and the general upper bound.

## One block

Use six voters, four seats and candidates $1,\ldots,16$ on that axis. The first six positions of three ballots are as follows.

| Voter | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| $L_1$ | 6 | 7 | 8 | 9 | 10 | 5 |
| $L_2$ | 8 | 7 | 6 | 9 | 10 | 5 |
| $L_3$ | 2 | 3 | 4 | 5 | 6 | 1 |

Complete each ballot by taking all remaining names on the left in decreasing order, then those on the right in increasing order. Reflect each whole ballot by $j\mapsto17-j$ to get $R_1,R_2,R_3$. Every prefix is an interval. Call the voters with indices 1 and 2 the four central voters.

Consider

$$
\{1,8,9,16\}\longrightarrow\{6,8,9,16\}
\longrightarrow\{6,8,11,16\}\longrightarrow\{1,6,11,16\}.
$$

A group of size $1,2,3,4,5,6$ can demand at most $0,1,2,2,3,4$ winners respectively. We check all four committees.

* At rank 1 all peaks are distinct. At ranks 2 and 3 only the two central voters on the same side share a candidate. The corresponding union on the left is $[6,8]$ and on the right $[9,11]$. Both meet each committee.
* At rank 4 the two outside voters are still isolated. A group of central voters from both sides has union $[6,11]$, with at least two winners. Each same-side central pair sees at least one.
* At rank 5 the central sets are $[6,10]$ and $[7,11]$. A group of central voters spanning both sides still sees at least two winners. Any other group with a common candidate lies on one side. Pairs see a winner in a central set. For each triple the only common name is 6 on the left or 11 on the right. Whenever that name is omitted, both 8 and 9 are elected and lie in the triple's union.
* At rank 6 it suffices to check the union count for every group regardless of common names, since unions can only grow. At each endpoint the two outside voters see 1 and 16, respectively, outside the central prefixes. Each represented central side adds a distinct winner, either 8 and 9 at the first endpoint or 6 and 11 at the last. For $s\le 5$ this gives at least $\lceil s/2\rceil$ winners, enough for each size. The union for all six contains all four winners. For each intermediate committee a single central voter sees at least two winners, and central voters from both sides together see three. The outside pair sees 16. These counts suffice through size four, every size-five group meets both central sides, and the whole electorate sees all four seats.

In two unrestricted swaps one can replace 8 and 9 by 6 and 11. Any two-swap path must start with one of these four possible replacements.

* $8\to11$ leaves the rank-2 pair $L_1,L_2$ with omitted 7 and no winner in $[6,8]$.
* $8\to6$ leaves the three right voters at rank 5 with omitted 11 and only 9 in $[7,15]$.
* Reflecting these two violations rules out $9\to6$ and $9\to11$.

Thus the displayed path is shortest among valid paths.

## Independent copies

Concatenate $h$ such candidate blocks on the axis. Take $6h$ voters and $4h$ seats. Each voter first finishes the ranking inside the voter's own block, then extends the interval leftwards to the end of the axis and finally rightwards to the other end. All rankings remain single-peaked.

At rank 16 the six voters in a block can demand four seats. With fewer than four elected there, they would share an omitted candidate and violate the requirement. Every valid committee therefore has exactly four winners in each block. For ranks at most 16, a common name requires all voters in the group to belong to one block. The quota calculation agrees with the one-block calculation. For a larger rank, a group meeting $b$ blocks sees at least $4b$ winners in its union and has at most $6b$ voters. This suffices even without checking for a common omitted name.

It follows that a valid committee is exactly a choice of one valid four-seat committee per block. Each exchange stays inside one block. Copy the two endpoints in all blocks. Project any valid path onto each block and drop the stationary steps. The resulting paths have at least three exchanges each and their lengths sum to the original length, while performing the displayed path in one block at a time achieves $3h$. Without the proportionality constraints, the $2h$ differing seats can be changed directly.
