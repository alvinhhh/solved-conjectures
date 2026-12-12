# The last occurrence of a support gap

[Question and verification](README.md) · [Checker](verify.py) · [Lean theorem](../../lean/LastAnswer.lean)

Take $G=(128,192,224,264,272,290,324,847)$ and let $S$ be the set of its nonnegative integer combinations. The eight generators are minimal. All seven even ones are less than $3\cdot128$, and the only pair sums at most $324$ are $256$ and $320$. Neither is on the list. The odd generator cannot be a sum of the even ones. The set is closed under addition and includes zero. The consecutive block below will also prove cofiniteness.

A factorization of $x$ is a nonnegative integer vector $z$ such that $G\cdot z=x$. Its support size is the number of positive coordinates. Our claim is that $3$ occurs for the last time as a gap between consecutive support sizes at $2541$, even though there is a larger gap at that element.

## The three factorizations

At $2541=3\cdot847$ the complete list, using the order of $G$, is

$$
\begin{array}{c|c}
z & \text{support size}\\ \hline
(0,0,0,0,0,0,0,3)&1\\
(0,0,0,1,3,1,1,1)&5\\
(1,1,1,1,1,1,1,1)&8
\end{array}
$$

To check completeness, parity forces the last coordinate to be one or three. In the former case the remaining value is $1694$. Let $u,v,w$ count $290,324,264$ respectively. The remaining generators $128,192,224,272$ are divisible by $16$. Requiring $290u+324v+264w\le1694$ and divisibility of the remainder by $16$ gives

$$
\begin{array}{c|rrrrrr}
(u,v,w)&(1,1,1)&(1,1,3)&(1,3,0)&(3,0,1)&(3,0,3)&(3,2,0)\\
(1694-290u-324v-264w)/16&51&18&27&35&2&11 .
\end{array}
$$

For instance, reduction modulo four forces $u$ odd, leaving $u=1,3,5$. Then reduction modulo eight fixes the parity of $v$, and modulo sixteen fixes that of $w$. After division by sixteen we need a sum of $8,12,14,17$. Values $2$ and $11$ are impossible. For $18,27,35$ removing respectively zero, one, one copies of $17$ is forced by parity and size, leaving $18,10,18$, none representable by the even terms. The value $51$ is either $3\cdot17$ or $17+8+12+14$. In the second case the even terms must sum to $34$, forcing exactly one $14$ modulo four and leaving $20=8+12$. This proves that $L_0(2541)=\{1,5,8\}$ and $\Delta_0(2541)=\{3,4\}$.

The equalities $2\cdot272=128+192+224$ and $2\cdot847=3\cdot272+264+290+324$ explain why all three vectors occur.

## Excluding a later three

For positive $x$ all support sizes are between one and eight. A gap of three therefore has lower endpoint $j\in\{1,2,3,4,5\}$. It occurs precisely when $j$ and $j+3$ occur and neither $j+1$ nor $j+2$ does.

For each $x$ from $0$ through $8323$ compute a set $L(x)$, initially $\{0\}$ at zero and empty elsewhere. Insert the generators from largest to smallest. To insert $a$, compute a fresh table $U$ in increasing order of $x$, with negative arguments interpreted as empty, using

$$
U(x)=U(x-a)\ \cup\ \{k+1:k\in L(x-a)\}.
$$

Then replace $L(x)$ by $L(x)\cup U(x)$ simultaneously. Indeed, $U$ requires a positive coefficient of $a$. Removing one copy either leaves a positive coefficient, preserving the support size, or removes the last copy, reducing the size by one. The old $L$ accounts for coefficient zero. This proves the recurrence by induction. The weights are positive, so the truncation is exact. After the last step $L=L_0$ on this range and $U$ records sizes with a positive coefficient of $128$.

The finite calculation in [verify.py](verify.py) gives the following counts over $2542\le x\le8195$. An unblocked pair is one with neither intermediate size. The final column is obtained over $1\le x\le8323$.

| Lower size $j$ | Both endpoints | Unblocked pairs | Last unblocked value |
|---:|---:|---:|---:|
| 1 | 152 | 0 | 1694 |
| 2 | 2812 | 0 | 1822 |
| 3 | 5360 | 0 | 1987 |
| 4 | 5541 | 0 | 2277 |
| 5 | 4509 | 0 | 2541 |

The other finite check is

$$
\{3,5,7\}\subseteq U(y)\qquad(8196\le y\le8323).
$$

For every $x\ge8196$ there is a unique such $y$ with $x=y+128q$ for some integer $q\ge0$. Each witness at $y$ already uses $128$, so adding $q$ more copies leaves the support size unchanged. Hence $3,5,7$ all occur at every such $x$, proving cofiniteness as well. Size three blocks lower endpoints one and two, size five blocks three and four, and size seven blocks five. No gap of three occurs above $2541$.

## Two ways to verify the finite computation

The Lean proof stores a bit row for each support size, with bit $x$ indicating that $x$ is attainable. At width $W$ only values below $W$ are kept. To insert $a$ positively, shift by $a$ first, then at each step $i=0,\ldots,s-1$ take the union of the current bits with a copy shifted by $2^ia$. This gives exactly the shifts by $a,2a,\ldots,2^sa$. Choosing $W\le a2^s$ makes these sufficient. The shifted positive row adds one to the support size. The unshifted row keeps it unchanged. [LastSpread](../../lean/LastSpread.lean) and [LastRows](../../lean/LastRows.lean) prove the equivalence with actual coefficient vectors.

For the finite exclusion [LastRange](../../lean/LastRange.lean) checks that the intersection of the endpoint rows is contained in the union of the two intermediate rows, ignoring bits below $2542$. [LastAnswer](../../lean/LastAnswer.lean) uses $W=8196$ for this test and $W=8324$ for the final block, both with $s=7$. [LastTail](../../lean/LastTail.lean) proves the passage to all larger elements.

The Python checker also uses a separate shortest-path calculation. For each nonempty support $T\subseteq G$, start with one of each generator in $T$, of total weight $\sum T$. On residues modulo $\min T$ an edge of cost $a$ adds $a$ for each $a\in T$. Each walk gives a factorization with exactly that support, and every such factorization is obtained by a walk. In each reachable residue all attainable values form the progression from its shortest total in steps of $\min T$, since that generator is already present. Taking the union over supports of each size reproduces both finite tables, restricting to supports containing $128$ for the second one.
