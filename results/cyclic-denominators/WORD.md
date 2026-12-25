# A hand calculation of the two convolutions

Use the word and notation of the [uniform construction](UNIFORM.md). This proves its three word properties without a finite search. Write
$$
 A_n=a_{6n},\qquad x_n=2^n-1,\qquad
 a_{6n+r}=A_n+x_n(r-4\mathbf{1}_{r\ge5})\quad(0\le r\le6).
$$
Thus $A_{n+1}=A_n+2x_n$. The endpoint 6 is also the start of the next block.

Fix $h=2,3$, a total $6hn+t$ with $0\le t\le6h$, and $0\le n<N$. Subtract $hA_n$ from costs. At $n=0$ distribute the total in $[0,6]$ at zero cost. For $n\ge1$ write $x=x_n,\ y=x_{n-1}$, so $x=2y+1$.

## Balancing two indices

Choose a minimum with least sum of squared indices. Its indices occupy at most two adjacent blocks, where a block has residues 0 through 5. Count the final endpoint as residue 0 in block $N$. Indeed, in blocks $u<v$ move six units of index from the larger to the smaller. At residue $r$ the price of moving up six is $2^u c_r-2$, while the saving from moving down at residue $s$ is $2^{v-1} c_s-2$, where $c=(2,3,4,5,6,3)$. We only use this move when the block indices differ by at least two. The new indices are then in range and closer together. For a gap of three or more the saving exceeds the price. For gap two the same exchange works weakly and reduces the sum of squares unless $s=0$ and $r=3,4$. In those exceptions move one unit instead, saving $x_{v-1}>x_u$ at a cost of at most $x_u$.

Subtract $6n$ from the indices. The mean offset belongs to $[0,6]$, so either the offsets are in $[-6,5]$, or they are nonnegative. In the latter case, if one exceeds 6 then another lies in $[0,5]$, and the largest is at most 11. At offsets 7 through 10 transfer one to a lower block at cost at most $x$, saving $2x+1$. At 11 there is only one such large entry since $t\le18$. Its excess cost alone is $4x+1$. For two entries, offsets in $[0,6]$ can achieve every total 11 through 12 at cost at most $4x$. For three entries, if any offset is zero the six-unit transfer from 11 to zero strictly improves cost. Otherwise the excess cost is at least $6x+1$, whereas all totals 11 through 18 are possible at cost at most $6x$ by using as many fives as possible, turning them into sixes if necessary. Thus all offsets are in $[-6,6]$.

If one is negative, each positive offset must be 5. From 1 through 4 or from 6, transferring one unit to a negative offset saves $x$ at a cost of at most $y$.

## Three scalar expressions

For offsets in $[0,6]$, an offset 5 or 6 gives a discount of four units. The least-cost choice therefore has cost
$$
 x f_h(t),\qquad f_h(t)=t-4\min(h,\lfloor t/5\rfloor).
$$
This number of discounted digits is attained by taking as many fives as possible and using the remainder as an extra digit below 5 or to change fives to sixes.

In the other case take $z\in\{1,\dots,h-1\}$ fives, leaving $m=h-z$ nonpositive offsets with total $-D=t-5z$, where $0\le D\le6m$. Count these from the previous block start. Their minimum combined cost, including the fives, is
$$
 zx+y\big(f_m(6m-D)-2m\big)
 =zx+y\big(4\lceil\max(0,D-m)/5\rceil-D\big).
$$
All witnesses lie in range even at the two end blocks. A tuple consisting of zeros is already included in the nonnegative case.

Taking the smaller feasible costs gives the following list. In both rows columns are indexed by $t=0,\ldots,5$.
$$
\begin{array}{c|rrrrrr}
h=2&0&x&x+y&x+2y&x-y&x\\
h=3&0&x&x+y&x-2y&x-y&x
\end{array}
$$
From $t=5$ onward the three-entry list is $x$ plus the two-entry list at $t-5$ through $t=17$, followed by $6x$ at 18. For two entries at $5\le t\le12$ the cost is $xf_2(t)$. To see the comparisons directly, for three entries the two-five option begins at 4 with $2x-2y$, at 5 costs $2x-y$, and gives the shifted two-entry one-five option through 10. Beyond 10 only nonnegative digits are possible.

## Transfers and ties

For each step choose an optimal list from which increasing one digit gives an optimal list for the next total. The list may change between steps. For two entries from 5 up to 10, hold one 5 and increase the other digit from 0 through 5. From 10 up to 12 increase each 5 to 6. For three entries from 5 up to 17 retain one more 5, then turn the remaining 5 into a 6. At the beginning use the following witnesses per step. The leftmost digit increases by one.
$$
\begin{array}{c|ccccc}
 t&0&1&2&3&4\\
 h=2&(0,0)&(-4,5)&(-3,5)&(-2,5)&(-1,5)\\
 h=3&(0,0,0)&(-4,0,5)&(-2,-1,5)&(-1,-1,5)&(-1,0,5)
\end{array}
$$
At $n=0$ all steps follow by filling successive digits to 6. The displayed costs immediately give all required triangle pairs at totals 5 to 11, including the ties with one digit 6. The tie at 1 has costs $x$ both ways. At total 9 in a positive-index block the pair $(-2,11)$ costs $2y+4x+1=5x$ whenever the second index is available. For $n=0$ the two recurrence ties involving negative offsets are not required.

Finally for $0\le i=6u+r\le j=6v+s\le L$ with $0\le r,s<6$,
$$
 b_i\le a_{6u}+a_r=A_u\le A_v\le a_j.
$$
Splitting a minimizer of $b_j$ gives the asserted comparison for the third convolution as in the [uniform construction](UNIFORM.md).
