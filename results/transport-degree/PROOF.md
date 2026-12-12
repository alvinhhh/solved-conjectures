# The exact maximum number of targets reached by one source

[Question and prior work](README.md) · [Lean theorem](../../lean/TransportExact.lean) · [Average degrees](AVERAGES.md)

Let $1\le m\le n$. A plan $P$ is an $m\times n$ nonnegative matrix with row sums $1/m$ and column sums $1/n$. It is optimal for a real matrix $C$ if it minimizes $\sum_{i,j} C_{ij}P_{ij}$ among these plans. Require

$$
C_{ij}+C_{i'j'}\ne C_{ij'}+C_{i'j}
\qquad (i\ne i',\ j\ne j').
$$

Write $d_i(P)$ for the number of positive entries in row $i$.

**Theorem.** The maximum of $d_i(P)$ over all such $C$, all optimal $P$ for $C$, and all rows $i$ is

$$
D(m,n)=
\begin{cases}
n & m=1,\\
\lfloor (n-1)/m\rfloor+m-1 & m\ge 2.
\end{cases}
$$

The row attaining it can be chosen in advance by relabelling the sources.

**Proof.** The single row for $m=1$ has every entry equal to $1/n$. Assume $m\ge2$. Use column units, multiplying the entire plan by $n$. Each source now sends $n/m$ units and each target receives one. This scales every objective by the same positive constant and preserves the support.

## Upper bound

No rectangle of an optimal plan has four positive corners. If one did, we could add $\varepsilon$ on one diagonal and subtract $\varepsilon$ on the other. For $\varepsilon$ smaller than all four entries, either orientation preserves feasibility. The two changes in objective are nonzero opposites by the cost condition, so one strictly improves the plan.

Fix a row and consider the targets it reaches. Call a target private if it receives its entire unit from this row, and shared otherwise. For each shared target, choose another row that contributes to it. These rows must be distinct, since repetition gives a rectangle with four positive corners. There are at most $m-1$ shared targets.

If at least one target is shared, the number $p$ of private targets satisfies $p<n/m$. Hence $mp\le n-1$, which gives the desired bound. If all are private, the degree is $n/m$, an integer. In this case $\lfloor(n-1)/m\rfloor=n/m-1$, and the bound follows from $m\ge2$.

## A plan attaining the bound

Put

$$
k=\left\lfloor\frac{n-1}{m}\right\rfloor,\quad
t=n-km,\quad L=m-1,\quad R=n-k-L.
$$

Then $1\le t\le m$ and $R\ge1$. Indeed, if $k=0$ then $n=m$ and $R=1$. Otherwise $R=(k-1)L+t$.

Distinguish one central source and label the other $L$ sources as leaves. Reserve $k$ private targets for the center and one further target for each leaf, called its spoke. This leaves $R$ targets unassigned.

1. The center sends one unit to each private target and $a=t/(mL)$ to each spoke. Its total is $k+La=n/m$, and its degree is $k+L$.
2. Each leaf sends $1-a$ to its own spoke. This is nonnegative since $t\le m$ and $L\ge1$. When $a=1$, the spoke is supplied entirely by the center and the construction still applies.
3. Each leaf has $n/m-1+a=R/L$ units left. Divide this remaining mass into $LR$ slots, each of mass $1/L$. Number the leaves and the remaining targets from zero. For $0\le s<LR$, send slot $s$ from leaf $\lfloor s/R\rfloor$ to remaining target $\lfloor s/L\rfloor$. Each leaf supplies $R$ slots and each remaining target receives $L$.

The center shares at most one target with any leaf, and two leaves share no spoke. Among the remaining targets, both slot indices are nondecreasing with $s$. A rectangle with leaves $i<i'$ and targets $j<j'$ would require slots for both $(i,j')$ and $(i',j)$. Their row indices require the first slot to come earlier, while their column indices require it to come later. This proves that the support contains no full rectangle.

## A cost matrix making the plan optimal

Give every positive entry cost zero. Number the other cells by distinct nonnegative integers $h$ and give them cost $4^h$. The plan has cost zero, the minimum possible. Every rectangle contains at least one positive cost. Its largest cost occurs just once and each of the two costs on the opposite diagonal is at most a quarter of it. The two diagonal sums therefore differ.

Dividing the plan by $n$ restores the required probability margins. The center has degree $k+L=D(m,n)$, as claimed. $\square$

## Why ties matter

For $m=n=3$ take

$$
P=\frac16
\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix},
\qquad
C=\begin{pmatrix}0&0&1\\0&4&0\\16&0&0\end{pmatrix}.
$$

Every rectangle satisfies the cost condition. The plan has zero cost and degree two at every source. It is the average of two optimal plans of degree one, given by the permutations $(1,3,2)$ and $(2,1,3)$ in one-line notation, each carrying mass $1/3$ per selected cell. The cost condition rules out ties on rectangles while allowing a tie around a six-cycle.
