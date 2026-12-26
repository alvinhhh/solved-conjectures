# A limitation of the unique row maximum argument

**Proposition.** Let $n$ be even. In a Latin square $L$ of order $n$ suppose integers $D(r,c)$ satisfy
$$
L(r,c)\equiv r+c+D(r,c)\pmod n,\qquad
\sum_r\min_c D(r,c)>-n/2,\qquad
\sum_r\max_c D(r,c)=n/2 .
$$
The number $p$ of rows with a unique maximum is at most $\lfloor(n-2)/4\rfloor$.

This bounds the number of pins certified directly by the unique row maximum test. It makes no assertion that all common entries of transversals arise in this way. A transversal is not required for the bound. The examples at $n\equiv4\pmod{24}$ in [UNIVERSAL.md](UNIVERSAL.md) attain it.

## Cutting the cyclic residues into intervals

Put $M_r=\max_c D(r,c)$ and $N=n/2$. Every column has displacement sum divisible by $n$ since its symbols permute the residues. This sum belongs to $(-N,N]$, hence is zero. In column $c$, descend on the directed cycle of residues, from each $r+M_r$ to $r+D(r,c)$ in $M_r-D(r,c)$ unit steps. All paths together use $N$ steps. Their starts form the same multiset in every column and their ends are all residues once each, since the ends are $L(r,c)-c$.

Consequently the number of traversals of each edge is independent of the column. Indeed the difference between two columns' edge counts has zero divergence, so is constant around the cycle, and its sum is zero. There are unused edges because $N<n$. Cut at all unused edges. Within each resulting interval of $k$ vertices, label the vertices $0,\ldots,k-1$ in increasing cyclic order. Every path stays within its interval. As every vertex is an end once per column, exactly $k$ rows start in this interval.

Write $A_r$ for a row's starting label and $B_r(c)$ for its ending label, so
$$
B_r(c)=A_r-M_r+D(r,c),\qquad \max_c B_r(c)=A_r.
$$
The $k$ labels in each column form a permutation of $0,\ldots,k-1$. Also $\sum_c B_r(c)$ is divisible by $n$ for each row, because $B_r(c)$ is congruent to $L(r,c)-c$ minus a fixed origin. The unique maxima are unchanged.

## Counting traversals of the internal edges

Fix a nontrivial interval, $k\ge2$. For $1\le i<k$ let $c_i$ count the paths traversing $i\to i-1$ in each column. These counts are positive. Let $p_i$ be the number of rows starting at $i$ with a unique maximum, $p_* = \sum_i p_i$, and $H=\sum_i c_i$. No row starting at zero has a unique maximum. Since all but one entry of every row counted by $p_i$ traverses the edge,
$$
nc_i\ge(n-1)p_i,\qquad c_i\ge p_i.
$$
For the second inequality, $k-1\le H\le n/2$ gives $k<n$ for $n\ge4$. Order 2 cannot satisfy the hypotheses, since both rows of a Latin square of order 2 have constant $L(r,c)-c$ modulo 2 and a displacement range strictly less than 2, forcing constant displacement in each row and total maximum sum zero.

Set $d_i=c_i-p_i\ge0$. We claim that every zero $d_i$ satisfies
$$
i p_i\ge n .
$$
To see this, exactly $i-c_i$ rows start below $i$, since the other $c_i$ of the $i$ ends below $i$ arrive from above the cut. If $c_i=p_i$, take the fixed set $S$ of these $i-c_i$ rows together with the $p_i$ uniquely maximizing rows starting at $i$. Its $i$ distinct ending labels are in $0,\ldots,i$. Except when one of the latter rows attains its maximum, they are precisely $0,\ldots,i-1$. At each exception the sum exceeds $i(i-1)/2$ by an integer between 1 and $i$, according to the missing label. There are exactly $p_i$ exceptional columns because two such rows cannot both end at $i$ in the same column. The total excess over all columns is a positive multiple of $n$ by the row sums. This proves the claim.

It follows that $p_i\ge3$ at every zero. Indeed $i<n$ rules out $p_i=1$, and for $p_i=2$ we would have $H\ge(k-1)+1=k$ and $2i\le2(k-1)<n$. In particular $i\ge2$ at a zero because $p_i<n$.

At vertex $i-1$, flow conservation gives
$$
d_{i-1}=c_i-1+\#\{\text{rows starting at }i-1\text{ without a unique maximum}\}.
$$
So $d_i=0$ implies $d_{i-1}\ge2$. Different zero entries have different predecessors, and none of these predecessors is itself zero. Pairing them gives
$$
H-p_* = \sum_{i=1}^{k-1}d_i\ge k-1.
$$

At least one row starting at $k-1$ lacks a unique maximum, since $k<n$ rows cannot supply the top label in all $n$ columns by single occurrences. Hence $p_*\le k-1$. If $p_*\le k-2$ the preceding inequality gives $H\ge2p_*+1$. Otherwise the only row without a unique maximum starts at the top. Thus $c_{k-1}=p_{k-1}$, since the edge count there is the number of starts at the top minus one. Moreover
$$
n\ge2H\ge4(k-1),
$$
so $p_{k-1}\ge4$ by the excess claim. The predecessor $d_{k-2}$ is at least three, giving an extra unit in the pairing inequality. Again $H\ge2p_*+1$.

Singleton intervals contribute neither steps nor unique maxima. At least one interval is nontrivial as $N>0$. Summing gives $n/2\ge2p+1$, as claimed. ∎
