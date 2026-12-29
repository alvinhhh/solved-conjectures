# Shared histories for complete unidirectional order graphs

[Problem 3, p. 14](https://arxiv.org/pdf/2610.39311v2#page=14) · [Implementation](verify.py) · [Lean theorem](../../lean/SharedAnswer.lean)

Let $u_d$ be the least number of edges of a complete unidirectional order graph of dimension $d$. We prove
$$
 L_d\ \le\ u_d\ \le\
 L_d+2^{d-1}+O\left(\frac{2^d\log d}{\sqrt d}\right),
 \qquad L_d=d\binom{d-1}{\lfloor(d-1)/2\rfloor}.
$$
In particular $u_d=(1+O(d^{-1/2}))L_d$.

## The requirement

A vertex is an order of $[d]$. An edge labelled $a$ moves $a$ to the front, retaining the order of all other labels. Loops are excluded. For every set $S$ and $x\notin S$ the graph must contain a path that moves each member of $S$ once in some order, then moves $x$. Different paths can start in different orders. The construction below even gives paths with distinct vertices.

The lower bound is Becker, Gómez-Brandón, Navarro and Prezza's Theorem 7. For fixed $x$ and $|S|=k$, the order immediately before the final move has $S$ as its first $k$ entries, read as a set. Each edge with label $x$ covers at most one such set. Take the middle rank of $[d]\setminus\{x\}$ and sum over $x$.

## The construction

Let $r=\lfloor\log_2 d\rfloor$, $D=d-r$. Assume $d\ge5$, so $D\ge3$. Reserve $r$ labels, written as an ordered list $T$, and use the other $D$ as the core. Take a symmetric chain decomposition of the Boolean lattice on the core as in §4 of the paper. For completeness, when adding a coordinate $a$, split a chain $A_0\subset\cdots\subset A_h$ into
$$
 A_0,\ldots,A_h,A_h\cup\{a\}
 \quad\text{and}\quad
 A_0\cup\{a\},\ldots,A_{h-1}\cup\{a\}.
$$
Drop an empty second chain. The sets are partitioned and each new chain's endpoint ranks sum to the new dimension. Start with the empty set in dimension zero.

For each chain write $B$ for its bottom set. Choose an extending order $p_1\ldots p_D$ of the core. List $B$ first, then the successive additions, then the unused core labels. Each member of the chain is now a prefix set.

* Start at $p_2p_1p_3\cdots p_D T$. Insert the path of moves $p_D,\ldots,p_1$, ending at $p_1\cdots p_D T$. This is the **one history** for this chain.
* For every subset $R$ of $T$, start from this common endpoint and move the members of $R$ once in any fixed order. At the resulting vertex add the outgoing edges with labels outside $B\cup R$, skipping loops.

Take the union of these edges. The prefix chains copied across $R$ need not be symmetric in the larger cube.

## Why this is complete

For $S\ne\varnothing$, take the chain containing the core part of $S$, of size $k$, and put $R=S\cap T$. Use just the last $k$ moves of the common history, then the $R$ moves. Their labels are exactly $S$. Since $B\cup R\subseteq S$, the last edge labelled $x$ is available. It cannot be a loop since the current front belongs to $S$. For $S=\varnothing$, any core label occurs on a history and any reserved label occurs on a singleton branch.

All moves in each chosen path are distinct. Hence after the start, the visited orders have pairwise distinct fronts. Only a return to the start needs checking.

* If $k=D$, the starting front pair is $p_2p_1$. When $p_2$ is moved, the front pair is $p_2p_3$.
* If $1\le k<D$, the starting front is $p_{k+1}$. Its successor in the starting order is $p_{k+2}$ if $k\le D-2$ and $p_2$ if $k=D-1$. This second entry is a core label different from $p_1$. Only the last move could restore the first entry, and its second entry would be a reserved label or $p_1$.
* If $k=0$, the start has front pair $p_1p_2$. Here $R$ is nonempty, so only the final move might restore $p_1$, followed by a reserved label.

Thus even the stronger simple-path convention is satisfied.

## Cost

Every symmetric core chain meets the middle level once, so there are $M_D=\binom D{\lfloor D/2\rfloor}$ histories. A history costs $D$ edges. A branch including its outgoing choices costs at most
$$
 |R|+(d-|B|-|R|)=d-|B|.
$$
Since chain lengths $D+1-2|B|$ sum to $2^D$, the size is at most
$$
 D M_D+2^r\left[\left(\frac{D-1}2+r\right)M_D+2^{D-1}\right]. \tag{1}
$$
There is no assumption that edges in different paths are distinct.

For explicit error bounds, write $M_j=\binom j{\lfloor j/2\rfloor}$. The ratio $2M_{j-1}/M_j$ is $1$ for even $j$ and $1+1/j$ for odd $j$. Multiplication from $D+1$ to $d$ gives
$$
 (D+1)2^r M_D\le(d+1)M_d.
$$
Since $d+1\le2^{r+1}$, the history costs at most $2M_d$. Also $D\le d\le2D$, so
$$
 (D-1+2r)(d+1)\le(d+4r)(D+1).
$$
Use these inequalities in (1) and $dM_d\le2L_d$ to get
$$
 L_d\le u_d\le L_d+2^{d-1}+(2r+2)M_d. \tag{2}
$$

For clarity, the elementary estimates used in [the formal calculation](../../lean/SharedCentral.lean) are
$$
 4^d\le 2(d+1)M_d^2,\qquad (d+1)M_d^2\le2\cdot 4^d.
$$
Indeed, $(2k+1)M_{2k}^2\le16^k$ for $k\ge0$, and $16^k\le4k M_{2k}^2$ for $k\ge1$. Induct using $M_{2k+2}/M_{2k}=2(2k+1)/(k+1)$ and $4k(k+1)\le(2k+1)^2\le4(k+1)^2$, with $(2k+3)(2k+1)\le4(k+1)^2$ for the first bound. For odd indices use $M_{2k+1}=M_{2k+2}/2$.

These bounds give the stated additive error. For the ratio, $2^{d-1}\le\sqrt{(d+1)/2}\,M_d$ and $r^2\le2\cdot2^r\le2d$ by induction. Substituting in (2) gives $0\le u_d/L_d-1\le30/\sqrt d$ for $d\ge5$. This proves asymptotic optimality. It leaves open exact equality in each dimension.
