# A finite test for global arm reduction

[Question and sources](README.md) · [Main theorem](../../lean/StarReduction.lean) · [Table check](verify.py)

Fix $N\ge1$ and put $m=N+1$. Let $v(A)$ be the normal-play Grundy number of the subdivided star whose arm lengths form the list $A$. Write $\bar A$ for coordinatewise reduction modulo $m$. Zero slots add no vertices. We prove

$$
\bigl(\forall A,\ v(A)=v(\bar A)\bigr)\quad\Longleftrightarrow\quad N\le5.
$$

The obstruction to a direct induction is that subtracting $m$ from one arm can make a previously impossible deletion of the center legal. We show that only a finite family needs to be checked.

## 1. From the graph to the recurrence

A move deletes a connected set of between 1 and $N$ vertices and leaves a connected induced graph or the empty graph. The empty graph has value 0. For a path of order $n$, the possible remaining orders are exactly $\max(0,n-N)$ through $n-1$. The residues modulo $m$ exclude $n\bmod m$ and include each smaller integer, by subtracting the difference. Induction gives the path value $n\bmod m$.

In a tree, two nonempty connected sides of a partition meet along exactly one edge. A second edge would create a cycle. Conversely, either component of an edge cut can be kept if the size of the other permits. In a star the component away from the center is a distal segment of one arm. With $s=1+\sum A$ and $M=\max(A\cup\{0\})$, the option values are therefore

1. $v(B)$ for every $B$ made by shortening a single occurrence $a$ by $d$ with $1\le d\le\min(a,N)$,
2. $r\bmod m$ for every $\max(0,s-N)\le r\le M$.

Every positive $r$ in the second range can be kept on a longest arm. The case $r=0$ means deleting everything, including the center. An empty range contributes no values. The mex, or least excluded nonnegative integer, gives $v(A)$. This rule is invariant under permuting arms or inserting zeros, by induction on $\sum A$. In particular $v([])=1$. At most two positive arms give a path of order $s$.

[StarGraph](../../lean/StarGraph.lean) proves the graph move equivalence and [StarGame](../../lean/StarGame.lean) derives this mex rule and the invariances.

## 2. Sufficiency of a finite family

**Criterion.** It suffices to test the identity for all lists $(a,b,T)$ with

$$
0\le a,b\le 2N+1,\qquad T\text{ a list of positive integers},\qquad \sum T<N.
$$

The empty tail is allowed. Necessity follows by restriction. For sufficiency use strong induction on the original sum. If all arms are at most $N$ there is nothing to do. Otherwise move a largest arm to the front and compare

$$
B=(x+m,A),\qquad C=(x,A).
$$

They reduce to the same list. We first prove $v(B)=v(C)$ in two cases.

* If no center move exists in $C$, none exists in $B$. Increasing a length increases the maximum by at most the increase in total size.
* If $x>N$, a center move must keep part of that arm. If $\sum A\ge N$ even removing the center and all of $A$ costs too much. Otherwise $x$ is longest and the possible remaining orders in $C$ range from $1+x+\sum A-N$ to $x$. Both endpoints increase by $m$ in $B$.

Thus in either case the center option **values** agree. Put $g=v(C)$. No option of $B$ has value $g$. Cutting an arm of $A$ gives the same value as the corresponding option of $C$ by the induction hypothesis on both children. A cut of the long arm leaves its length in $[x+1,x+N]$, so the child itself can move to $C$ and cannot have value $g$.

Every value below $g$ occurs among the options of $C$. Center moves and cuts within $A$ already transfer. A cut from $x$ to $y$ lifts to a cut from $x+m$ to $y+m$. Both children have smaller sum than $B$ and identical reductions. This gives $v(B)=g$ by mex. Induction on $C$ finishes the step.

In the remaining case $x\le N$ and a center move exists in $C$. Write $A=(b,T)$ after moving a largest remaining arm first, padding by a zero if necessary. Then

$$
x+m\le 2N+1,\quad b\le x+m,\quad
\sum T\le x+b+\sum T-\max(x,b)< N.
$$

The last inequality expresses legality of some center move in $C$. After deleting zero slots from $T$, the test applies directly to $B$. This closes the induction for arbitrarily many arms.

[StarStructural](../../lean/StarStructural.lean) proves the induction with zero slots allowed. [StarCriterion](../../lean/StarCriterion.lean) passes to positive tails and proves `finite_criterion`.

## 3. Certifying the small values

For a rectangle $0\le a\le u$, $0\le b\le w$, $\sum T\le s$, store proposed values by rows indexed by $a$. For a positive tail $T=(t_1,\dots,t_k)$ use the offset

$$
b\,2^s+\sum_{j=1}^k 2^{t_1+\cdots+t_j-1}.
$$

Read the hexadecimal digit at this offset, starting at zero from the right. A tail corresponds to a subset of $\{1,\dots,s\}$ via its partial sums, including the empty subset. This gives $2^s$ tails. The Lean enumeration starts at the empty list and at each step prepends 1 or increases the first part, with the latter operation fixing the empty list. Every positive tail of bounded sum is included by reversing the appropriate operation.

For **each** entry form the option list of §1, using stored values for arm cuts and the path formula for center cuts. Reject if the proposed value occurs or if any smaller integer is missing. All arm children stay within the rectangle after dropping zeros in the tail. Zeros in the first two slots keep their places. By induction on total arm sum every accepted entry is the true value, independently of any reduction hypothesis. Even an encoding collision would have to pass both recurrence checks.

| $N$ | $u$ | $w$ | $s$ | Entries | Purpose |
|---:|---:|---:|---:|---:|---|
|1|3|3|0|16|criterion|
|2|5|5|1|72|criterion|
|3|7|7|2|256|criterion|
|4|9|9|3|800|criterion|
|5|11|11|4|2,304|criterion|
|6|8|5|3|432|one witness pair|
|7|8|7|4|1,152|one witness pair|
|8|2|5|1|36|low-order values|

For the first five rectangles, the second check compares the digit at $(a,b,T)$ to that at $(a\bmod m,b\bmod m,T)$. Every tail in those rectangles is already reduced. All 3,448 comparisons agree, proving the positive cases. The next two rectangles give

| $N$ | Original arms | Value | Reduced arms | Value |
|---:|---|---:|---|---:|
|6|$(8,5,1,1,1)$|4|$(1,5,1,1,1)$|7|
|7|$(8,7,2,2)$|6|$(7,2,2)$|8|

At 7 the first slot reduces to zero and is then dropped. Both discrepancies concern nonzero nimbers, so a check of win/loss outcomes alone would miss them.

[StarTable](../../lean/StarTable.lean) proves soundness of the checks. [StarFinite](../../lean/StarFinite.lean) and [StarLarge](../../lean/StarLarge.lean) contain the literals and closed computations using `decide +kernel`. The [Python reproduction](verify.py) recomputes all 61 rows by cutting actual rooted trees in both orientations and allowing whole deletion. It never uses the path formula to calculate a game value.

## 4. Failure for every $N\ge8$

Write $W(x,y)=v(1,x,y)$. We give the argument in [StarNegative](../../lean/StarNegative.lean) and [StarLarge](../../lean/StarLarge.lean) in full, since the related published formulas have a domain issue.

**Diagonal.** If $x,y<N$ and $x+y+2=m+i$ with $i\ge0$, then $W(x,y)=i$. Indeed $i\le\min(x,y)$. A unit-arm deletion or a center move leaves a path whose order differs from $m+i$ by 1 through $N$, so its residue differs from $i$. After a cut in $x$ or $y$, the remaining order is at most $N+i$ and the unchanged arm can retain $i$ vertices by a center move. This includes whole deletion when $i=0$. Hence such a child cannot have value $i$. For every $j<i$ shorten $x$ by $i-j$. Induction on $i$ gives the child value $j$, proving the claim.

**Square.** $W(N,N)=0$. No center move exists. Unit removal gives value $N$. After shortening an $N$ to $t<N$, shorten the other to $N-1-t$ to obtain zero by the diagonal. Every child thus has nonzero value.

**Small positions.** The final rectangle gives $W(2,y)=4,5,3,7,8$ for $y=0,1,2,3,4$, respectively, and $W(1,5)=6$. These six positions have order at most 8. Their games are identical for all $N\ge8$ by induction on order. The order-nine corner $(2,5,1)$ of the table is never transferred.

Three consequences suffice.

1. $W(2,N)>6$. Cut $N$ to $N-3,N-2,N-1$ for $0,1,2$ by the diagonal, or to 2 for 3. A center move gives every path order from 4 through $N$.
2. $W(2,y)\ne6$ for $y<N$. The low values handle $y\le4$. At $y=5$ shorten 2 to 1. For $6\le y<N$ leave a path of order 6. In the last two cases the position has a move to 6.
3. $W(t,N)\ne6$ for $0\le t\le N$. For $t\le4$ leave a path of order 6. At $t=5$ cut $N$ to 1. For $6\le t<N$ cut $N$ to $N+5-t$, which lies between 6 and $N-1$, and apply the diagonal. At $t=N$ use the square.

Suppose global reduction holds. Then $W(N+3,N)=W(2,N)>6$, so it must have an option of value 6. A center deletion costs at least $N+2$. The unit cut gives $2$ modulo $m$. By the assumed reduction, cutting $N$ gives some $W(2,y)$ with $y<N$, and cutting $N+3$ gives some $W(t,N)$ with $t\le N$. Each possibility has been excluded. This contradiction proves failure for every $N\ge8$.

The assumption was applied to children as well. This argument proves the negation of the universal identity. It does not compute $W(N+3,N)$ unconditionally.

## 5. Even allowing a different pure period in each row

Let $F_A(x)=v(x,A)$. Global reduction gives period $m$ from zero in every row. Conversely suppose every $A$ admits some positive period $q_A$ from zero. Induct on $\sum A$ to prove period $m$ for each row.

For $x>N$, center option values agree at $x$ and $x+m$ by §2. The fixed-arm cuts agree by induction on the smaller rows. Each child from cutting the variable arm at $x+m$ can move to $(x,A)$. Hence $F_A(x)$ is absent from the options at $x+m$, and $F_A(x+m)\le F_A(x)$. By translating both arguments forward by a large multiple of $q_A$ this inequality holds for every $x\ge0$. Iterating $q_A$ times returns to the initial value, forcing equality at every step. Repeatedly subtracting $m$ from each long arm proves global reduction.

Thus for each $N\ge6$ there is **one fixed list** $A$ such that for every $q>0$ some $x\ge0$ has $F_A(x+q)\ne F_A(x)$. This quantifier order allows a different $x$ for each $q$. [StarRows](../../lean/StarRows.lean) and [StarReduction](../../lean/StarReduction.lean) prove this assertion. A period starting after a nonzero prefix is compatible with it.
