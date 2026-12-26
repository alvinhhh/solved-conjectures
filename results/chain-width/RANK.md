# A polynomial bound from binary trees

**Claim.** The answer to Question 11.2 of Yang Cao, Haoran Qi and Hanzhi Wang, [Directed k-Disjoint Shortest Paths in Polynomial Time, arXiv:2611.34013v1](https://arxiv.org/pdf/2611.34013v1#page=62) (CQW), is yes. For every configuration in Definitions 5.1, 5.3 and 5.4, with $k\ge2$,
$$
 w(X)\le 4k + \big(6144 k^5 +64(k+1)^4\big)
 \big(k^2+\tbinom{k}{2}\big).
$$
In particular this is $O(k^7)$. The proof uses CQW's lemmas as cited below. It changes the induction parameter and the scale constants in their Section 10. No assumption about realizability by paths in a graph is needed.

Write $p_{ij}=\pi_i-\pi_j$ and $d(x,y)=\max_{a,b}|p_{ab}(x)-p_{ab}(y)|$ as in CQW §8.1. Distinct vertices may have distance zero. On chain $i$ each $p_{ij}$ is nondecreasing. All subsets inherit the chains and potentials, with the same ambient $k$. Write $X_i$ for chain $i$ of $X$.

## A rank from binary trees

A tree of height $h$ has all leaves at depth $h$, with two children at every internal node. Its nodes are nonempty subconfigurations, its leaves are nonsortable in the sense of CQW §6, and children $U,V$ are subsets of their parent satisfying
$$
 d(U,V)>8\max\{\operatorname{diam} U,\operatorname{diam} V\}, \qquad (1)
$$
where the left side is the minimum cross distance. Children need not exhaust the parent. Define $r(X)$ as the largest $h+1$ for a tree rooted at any subset of $X$, or zero if none exists. It is finite since siblings are disjoint. It is monotone under inclusion. By CQW Lemma 6.3, $r(X)=0$ iff $X$ is sortable. Two subsets satisfying (1) each of rank at least $t\ge1$ force rank at least $t+1$ in their union. Take trees of height $t-1$ inside them (pass to descendants if needed), and join them beneath a new root. Condition (1) persists under shrinking.

## Two observations about a split

For a node $Z$ record its support $T(Z)=\{i:Z_i\ne\varnothing\}$. Record also the set $E(Z)$ of unordered pairs $\{i,j\}$ in the support such that the two closed interval hulls
$$
 \operatorname{hull}p_{ij}(Z_i),\qquad \operatorname{hull}p_{ij}(Z_j)
$$
overlap in **positive length**. Reversing the notation for the pair reflects both intervals, so the test is symmetric. Both recorded sets can only shrink when passing to a subset.

At a split $U,V$ of $Z$, each chain meeting both has one direction, either all of $U_i$ before all of $V_i$ or conversely. Indeed a point between two others along chain $i$ is at distance at most the endpoints' distance from the first, by CQW Lemma 8.1 (36). Thus no interleaving is possible by (1).

1. **Equal directions.** If $i,j$ have the same direction, $\{i,j\}$ cannot belong to both $E(U)$ and $E(V)$. Relabel the children so $U$ comes first. The values of $p_{ij}$ on $U_i$ are all at most those on $V_i$, and those on $U_j$ are all at least those on $V_j$. Hence every point of the interval intersection for $U$ is both at most and at least every point of that for $V$. Both intersections cannot have positive length.

2. **Opposite directions.** If $i$ goes from $U$ to $V$ and $j$ from $V$ to $U$, then $\{i,j\}\in E(Z)$. Choose $u_i,u_j$ on the indicated chains in $U$ and $v_i,v_j$ in $V$. Put $a=\operatorname{diam} U$, $b=\operatorname{diam} V$ and $D=d(u_i,v_i)$. Since all $p_{it}$ increase weakly from $u_i$ to $v_i$, for some $t$ the increase in $p_{it}$ is $D$ (the maximum minus the minimum potential increment). The increase in $p_{jt}$ from $u_j$ to $v_j$ is nonpositive, so from $u_i$ to $v_i$ it is at most $a+b$ by the Lipschitz bound for pair coordinates. By subtraction,
$$
 p_{ij}(v_i)-p_{ij}(u_i)\ge D-a-b.
$$
Thus $\min_{s=i,j}p_{ij}(v_s)-\max_{s=i,j}p_{ij}(u_s)\ge D-2(a+b)>0$. Both hulls in the parent contain this whole intervening interval.

## Bounding the height

Put $L=k^2$ and $M=\binom{k}{2}$. Regard $E(Z)$ as the edge set of a graph on all $k$ indices, including isolated indices of absent chains.

If this graph is not bipartite at an internal node, some child loses an edge. Indeed, color the indices meeting both children by their direction, extending arbitrarily to the others. There is a monochromatic edge. If an endpoint fails to meet one child, that child loses the edge. Otherwise observation 1 gives the loss in at least one child. Since edges never return, in any tree of height at least $M+L$ we can descend at most $M$ edges to a node with bipartite graph and at least $L$ further levels below it.

Fix a bipartition $A,B$ there. At every split in that subtree, any two indices of the same color meeting both children must have the same direction, by observation 2 and monotonicity of the edge sets. Consequently, for two nodes at relative depth $L$, their order agrees on all chains of $A$ present in both, as seen at their lowest common ancestor. The same holds separately for $B$. No common support across the subtree is required.

All $2^L$ nodes at relative depth $L$ are nonsortable, since each contains a nonsortable leaf and sortability is hereditary. For each such node $Y$, choose a cheaper cyclic permutation on a subset of $A$ or of $B$. This is possible by CQW Lemma 7.1 and the definition of sortable. In detail, if $f_i,e_i$ are the first and last points of $Y_i$ and $\ell(x,y)=\max_j(\pi_j(y)-\pi_j(x))$, the chosen cycle $\sigma$ on $C$ has $|C|\ge2$ and
$$
 \delta_\sigma(Y)=\sum_{i\in C}\big(\ell(f_i,e_{\sigma(i)})-\ell(f_i,e_i)\big)<0.
$$
There are at most $k^k$ choices, by extending each cycle by fixed points. Since $k\le2^{k-1}$, we have $2^L>k^{k+1}$. Thus some cycle occurs at least $|C|$ times. Order $|C|$ such nodes by any one chain of $C$. They follow one another in that order on **all** chains in $C$, as proved above. CQW Lemma 7.2 says their deficits sum to at least zero, a contradiction.

Thus no tree has height $M+L$, so
$$
 r(X)\le M+L. \qquad (2)
$$

## Turning rank into width

We prove $w(X)\le 4k+Cr(X)$ with $C=6144 k^5+64(k+1)^4$. Rank zero is CQW Lemma 6.6. For $t=r(X)>0$, take a smallest-radius closed ball $Y_* =\{x\in X:d(o,x)\le \rho\}$ of rank $t$ with center $o\in X$. It exists by finiteness and has $\rho>0$ by CQW Lemma 6.3(3).

Set $R_j=32\cdot 2^j\rho$ and $h_j=R_j/64$ for integers $j\ge0$. By CQW Lemma 9.4 choose $c_j\in(R_j,2R_j)$ so $S_j=\{x:d(o,x)<c_j\}$ has interface size at most $s_k=32(k+1)^4$ in $X$. Stop when $S_J=X$. Partition into $V_0=S_0$ and $V_j=S_j\setminus S_{j-1}$, omitting empty blocks. Each $V_j$ has diameter at most $4R_j$. Inside each block as its own configuration, use CQW Lemma 9.5 with spacing $h_j$ and diameter bound $4R_j$. Every union of its cells then has interface size at most $256 q_k$ within the block, where $q_k=12k^5$. As in CQW §10, block witnesses and whole-configuration witnesses are separate.

Each nonempty cell $Y$ has diameter $<2h_j=R_j/32$. In $V_0$ this is $<\rho$, so centering at any vertex of the cell gives a ball of radius less than $\rho$ containing it. Hence $r(Y)<t$. For $j\ge1$,
$$
 d(Y,Y_*)>R_j/2-\rho>R_j/4,\qquad
 \operatorname{diam}Y_*\le2\rho\le R_j/32.
$$
Here $R_j\ge64\rho$. Thus (1) holds, and $r(Y)\ge t$ would force $r(X)\ge t+1$ by joining two trees. Again $r(Y)\le t-1$.

Every cell has width at most $4k+C(t-1)$ by induction. CQW Lemma 8.8 applied first to the cells of each block in arbitrary order, then to the blocks in increasing $j$, adds at most
$$
 2\cdot256 q_k+2s_k=6144 k^5+64(k+1)^4=C.
$$
The second application uses precisely the interfaces of the prefix balls $S_j$. This proves the induction and, by (2), the claim. For $k=1$ the chain order itself has width at most one.

## Correspondence to the formal proof

The [Lean model](../../lean/ChainSweepGeometry.lean) uses a linearly ordered type with a map to $\mathrm{Fin}\ k$. For a finite configuration, take the concatenation of the chain lists. Only each list's induced order matters. When all pair coordinates agree at two vertices their potential increments are equal to one another, so the tie comparison is independent of the reference index. Relabel the indices once, sending the paper's last index to index zero. This fixes the reference axis of the grid without changing a comparison. The passage from lists to this representation is a written step.

[The tree proof](../../lean/ChainSweepHeight.lean) descends along strict edge losses. After a proper coloring is reached, the construction groups the leaves by the chosen cheaper permutation extended by fixed points. For each such permutation it builds a list of occurrences consistent on all moved chains, with the lists' lengths summing to the leaf count. Different lists may concatenate the children in different orders. [Selector existence](../../lean/ChainSweepSelector.lean) and [the deficit inequality](../../lean/ChainSweepDeficit.lean) are proved within the model. Thus [`rank_bound`](../../lean/ChainSweep.lean) needs no width hypotheses.

The formal width induction makes two choices differently. Its core minimizes diameter $\rho$ among subsets carrying a tree of the required height. This diameter is positive, and a cell of diameter below $\rho$ has smaller rank by minimality. The first scale is $32\rho$. For each subsequent shell choose twice the distance of a nearest remaining vertex from the center, starting at a scale at least $64\rho$. The corresponding open ball contains the nearest vertex, and every new vertex is at distance at least half the scale from the center. This preserves the separation estimate and skips empty shells. Finiteness ensures that a maximal prefix is the whole set.

[`polynomial_width`](../../lean/ChainSweep.lean) assumes [`WidthInputs`](../../lean/ChainSweepWidth.lean) for a single family of witnesses. For each finite ambient set independently, fix the choices in CQW §8.2, use Definition 8.3 on this set and give off-set vertices empty witness sets. A block has its own choices. The external inputs are as follows.

* Lemma 6.6 bounds sortable restrictions by $4k$.
* Lemma 8.8 combines the widths of successive differences. Drop any repeated prefixes. The empty set has the empty order.
* Lemma 9.4 supplies a radius in $(R,2R)$ for any center, using its potential vector even if the center lies outside the set.
* Lemma 9.5 gives one shifted grid and a single interface cover for all unions of cells at diameter bound $4R$ and spacing $R/64$. Use integer floors as cell labels and add a constant zero axis at the reference index. Labels off the ambient set are immaterial.

The witness construction and these four inputs are used from the paper. They remain hypotheses of the formal width theorem. The [stronger bounds](PROOF.md), the one-chain observation and the graph algorithm are outside this formalization.
