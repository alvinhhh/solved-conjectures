# Slow coloring and induced claws

On each round Lister marks a nonempty set $M$ of uncolored vertices and scores $|M|$. Painter gives a new color to an independent subset of $M$. We can require a nonempty reply. Passing would leave the position unchanged after paying a positive score. A finite guarantee always exists since coloring one vertex per round suffices.

For a set $S$ of uncolored vertices let $s(S)$ be the least total score Painter can guarantee from there. The underlying graph is finite and simple. The value is zero for $S=\varnothing$, and for nonempty $S$ it is

$$
s(S)=\max_{\varnothing\ne M\subseteq S}
\left(|M|+\min_{\substack{\varnothing\ne I\subseteq M\\ I\text{ independent}}}
s(S\setminus I)\right).
$$

Let $\Sigma(S)$ be the least sum of a proper coloring of $S$ by **positive integers**. Lister can mark every uncolored vertex at every step. The total score then equals the sum of the round numbers in which the vertices were colored. This gives the known lower bound $s(S)\ge\Sigma(S)$.

**Theorem.** A graph has $s(S)=\Sigma(S)$ for every vertex subset $S$ if and only if it has no induced claw, a vertex with three pairwise nonadjacent neighbors.

## 1. Two colors

Let $A$ and $B$ be disjoint independent sets in a claw-free graph, currently assigned colors 0 and 1. For any $Z\subseteq A$ we can reassign these two colors to move every member of $Z$ to color 1, keeping the coloring proper and increasing its sum by at most $|Z|$.

Indeed, in the bipartite graph on $A\cup B$ every vertex has degree at most two. Each component is a path, possibly a single vertex, or an even cycle. Interchange the colors on each component meeting $Z$. The two sides of each component differ in size by at most one, and there are at most $|Z|$ components to change.

Here is an alternative argument used in [SlowFlip](../../lean/SlowFlip.lean). For $X\subseteq A$ let $Y(X)$ be the vertices of $B$ with a neighbor in $X$, and $T(X)$ those with at least two. Choose $X$ of maximum size subject to

$$
Z\subseteq X\subseteq A,\qquad |X|\le |Z|+|T(X)|.
$$

One can start with $X=Z$. No $y\in Y(X)$ has a neighbor $a\in A\setminus X$. Otherwise $y$ has exactly one neighbor in $X$ by the claw condition. Adding $a$ increases $|T(X)|$ by at least one, contradicting maximality. We may therefore swap $X$ and $Y(X)$. The increase is $|X|-|Y(X)|\le |Z|$.

## 2. Keeping specified vertices out of color zero

Suppose $f$ is any proper coloring of $S$ by **nonnegative** integers and $N\subseteq S$. Then there exists a proper nonnegative coloring $g$ such that

$$
g(x)>0\quad(x\in N),\qquad
\sum_{x\in S}g(x)\le\sum_{x\in S}f(x)+|N|. \tag{1}
$$

Induct on a strict upper bound for the colors on $S$. Bound zero forces $S$ empty. In the induction step set $A=\{x\in S:f(x)=0\}$. Apply the assertion to $f-1$ on $S\setminus A$, keeping $N\setminus A$ out of color zero. Add one to every resulting color and restore color zero on $A$.

So far the increase is at most $|N\setminus A|$. The **new** class $B$ of color 1 avoids $N$. Apply the two-color operation to $A,B$ with $Z=N\cap A$. Every vertex entering color zero comes from $B$, and every member of $Z$ leaves color zero. The extra cost is at most $|N\cap A|$, proving (1). Empty classes and gaps between used colors cause no exception.

## 3. A strategy and an obstruction

Fix a positive coloring of $S$ attaining $\Sigma(S)$. After Lister marks $M$, lower all colors by one and use (1) with $N=S\setminus M$. The resulting coloring has sum at most

$$
\Sigma(S)-|S|+|S\setminus M|=\Sigma(S)-|M|.
$$

Its zero class $I$ is contained in $M$. It cannot be empty, since the sum is strictly below the minimum for positive colorings. Painter takes $I$. Restriction to $S\setminus I$ now gives a positive proper coloring, so

$$
|M|+\Sigma(S\setminus I)\le\Sigma(S).
$$

Induction on $|S|$ proves the required upper bound. The only use of claw-freeness was the two-color operation.

Conversely, on an induced claw the three leaves can receive 1 and the center 2 for a sum of 5. Lister can mark the center and two leaves. A reply containing the center leaves all three leaves. Any other reply leaves the edge from the center to the unmarked leaf. Either way at least three more points are available, so the cost is at least 6. In fact these values are exact. An edge forces an extra unit above four positive colors. For the game, when only leaves are marked Painter takes them all. When the center and at least two leaves are marked Painter takes the marked leaves. When the center and at most one leaf are marked Painter takes the center. In the first two cases the residual graph has at most two leaves and thus is claw-free, with chromatic sum at most its order plus one. The last case leaves three independent vertices. Each choice yields total at most 6.

This proves the characterization. It requires equality on **all** induced subgraphs. For example $P_3\square K_3$ has equality by the next paragraph but contains a claw. Take a middle-row cell, its two vertical neighbors and another cell in its row.

## 4. Rook boards and products

On an arbitrary finite board join any two distinct cells that share a row or column. The neighbors of a cell are covered by its row clique and column clique. This rules out a claw, regardless of missing cells. In particular equality holds on every Ferrers board, proving [Conjecture 3.12](https://arxiv.org/pdf/2612.32287v1#page=16).

Labeling the rows and columns by initial segments of the integers preserves all marks, independent replies and coloring sums. Now let $H$ be any graph on $m$ vertices and $n\ge m$. In $H\square K_n$ the $m$ rows are cliques, so the chromatic sum is at least $m\binom{n+1}{2}$. The complete $m$ by $n$ rectangle attains this bound with colors

$$
1+((i+j)\bmod n),\qquad 0\le i<m,\quad 0\le j<n.
$$

Every row uses all $n$ colors once and each column has distinct colors. The empty board has value zero. Deleting edges only gives Painter more legal replies, so the complete rectangle supplies the upper bound even if $H\square K_n$ has a claw. Hence

$$
m\binom{n+1}{2}\le\Sigma(H\square K_n)
\le s(H\square K_n)\le s(K_m\square K_n)=m\binom{n+1}{2}.
$$

These are Conjectures 3.10 and 3.11. The static rectangle value and this implication between the conjectures are already noted by Mahoney and Rose IV.
