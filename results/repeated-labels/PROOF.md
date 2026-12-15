# One extra move suffices for asymptotically optimal order graphs

Ruben Becker, Adrián Gómez-Brandón, Gonzalo Navarro and Nicola Prezza ask in [Open problem 5, p. 14](https://arxiv.org/pdf/2610.39311v2#page=14) whether Theorem 6 continues to hold when labels may repeat and whether repetitions can ever save edges.

**The bound fails, and repetitions save edges.** In dimension 14 we give a graph with at most 13,116 edges. Theorem 6 requires at least 13,728 with distinct labels. The finite separation is [verified in Lean](../../lean/OrderSaving.lean).

We also determine the asymptotic minimum. Write $B_d=\binom d{\lfloor d/2\rfloor}$. If the designated letter can occur first or last, the answer with repetitions is
$$
(1+o(1))B_d.
$$
Even the upper bound needs only vertex-simple paths and at most one extra use of the first letter. This asymptotic statement is a written result. The lower bound permits arbitrary repetitions.

## 1. The last edge

The vertices are permutations of $[d]$. An edge $(v,a)$ moves $a$ to the front of $v$, preserving the order of the other letters. Self-loops are excluded. A requirement is a nonempty set $U$ and a letter $x\in U$. Its path uses precisely the label set $U$, with $x$ first or last. This is the paper's $(U\setminus\{x\},x)$.

As the authors observe, the final permutation starts with the distinct letters moved, in reverse order of last use. Hence for every $m\ge1$ the last edge determines $U$ among sets of size $m$. This gives at least $\binom dm$ edges even when repetitions are unrestricted.

With distinct moves, the same prefix determines the entire word, so at most two choices of $x$ are possible. Summing the per-set lower bounds gives
$$
|E|\ge \binom dm\lceil m/2\rceil.
$$
This is the total-edge consequence of [Theorem 6](https://arxiv.org/pdf/2610.39311v2#page=4). Violating it suffices to violate the stronger bound there on a subset of the edges.

## 2. Shared prefixes

Use a symmetric chain decomposition of the Boolean lattice, as in [§4 of the paper](https://arxiv.org/pdf/2610.39311v2#page=5). Each chain on a $p$-letter set has one set at each rank from $l$ through $p-l$ and grows by one letter at each step. To add a letter, keep the old chain and extend its largest set by that letter. The copies of all but the largest old set with the letter adjoined form a second chain if nonempty. Starting with the empty set gives a partition by induction. There are exactly $B_p$ chains since each passes through the middle rank once.

Extend each chain to a permutation $a_1,\ldots,a_p$ by listing the smallest set in any order, then the successive additions, then any remaining letters. **Assign each subset to its unique chain in the partition**, even if it is also a prefix of another permutation. Using a prefix of length $r$ lets us hide the value of $r$ once the prefix has been put back into its assigned order.

## 3. Vertex-simple paths

Split the alphabet into $A$ and $B$, of sizes $p$ and $k\ge2$. For now serve all requirements with $x\in A$. Write $P=a_1\ldots a_r$ for the assigned prefix of $U\cap A$, and $R=a_{r+1}\ldots a_p$. In lists, take $B$ in increasing order. Start at

$$
 R,\ B,\ P\text{ with }x\text{ removed},\ x.
$$

Move $x$, then move $a_r,\ldots,a_1$, coalescing the two consecutive copies of $x$ if $x=a_r$. The result is exactly $P,R,B$, regardless of $r$ and $x$ on this chain. Now move the members of $U\cap B$ in increasing order.

There is no loop. After the start, only the two moves of $x$ could produce the same vertex. The letter after the first $x$ is outside $P$, while the one after its second move is in $P$. Returning to the start would put $x$ last. This is impossible before a second move of $x$ since no letter of $B$ has moved yet. After that second move some letter of $P$ stays behind $x$ forever. If $x$ only moves once, returning would require moving every other letter, reversing the order of $B$. As $k\ge2$, this also rules out a return.

For a fixed nonempty active subset of size $r$, the first phase costs at most $r(r+1)-1$ edges over all markers, since the marker $a_r$ saves a move. For the second phase every nonempty subset of $B$ processed so far determines the last move and its source, once the chain is fixed. The number of edges for this orientation is at most
$$
 \sum_{r=1}^p\binom pr\bigl(r(r+1)-1\bigr)+B_p(2^k-1)
 =(p^2+3p-4)2^{p-2}+1+B_p(2^k-1)
$$
for $p\ge2$, by summing $r(r-1)$ and $2r$ separately.

Take $p=k=7$ and use both orientations. Each costs at most $2113+35\cdot127=6558$ edges. The union costs at most $13\,116<4\binom{14}7=13\,728$. This proves both answers to Open problem 5. No minimality of dimension 14 is needed.

## 4. The cost if the marked letter must come first

This section concerns a stricter convention. Require $x$ first, with at most one extra move of $x$ and no other repetition. Choose two disjoint possible sets $B$ of size $k=\lceil4\log_2 d\rceil$. For large $d$ each marker lies outside at least one of them. Apply §3 with $p=d-k$ twice. Stirling's formula gives $2^k B_p=(1+o(1))B_d$, and the two first-phase costs are $o(B_d)$. The bound is $(2+o(1))B_d$.

To see the matching lower bound, fix one witness per requirement. At level $m\ge2$, call an $m$-set exceptional if all its witnesses have the same last edge, say with label $y$. Its witness for marker $y$ must move $y$ first and last. All $m-1$ other letters occur between these two moves, exactly once each. The position of $y$ in the source of the last edge is therefore $m$. This determines the level, and §1 then determines the set. Thus across all levels there are at most $|E|$ exceptional sets.

Sum $|E|\ge 2\binom dm-\#\{\text{exceptional }m\text{-sets}\}$ over $L=\lfloor d^{1/4}\rfloor$ consecutive central levels. For these levels successive binomial-coefficient ratios give $\binom dm=(1+o(1))B_d$ uniformly since $L^2/d=o(1)$. Hence $(L+1)|E|\ge (2-o(1))LB_d$. This proves the claimed constant 2. The paper calls the **last-only** convention unidirectional. That is a different condition.

## 5. The bidirectional minimum

We now get the smaller constant 1 by permitting the designated letter to be last. The idea is to leave several selected letters for the end. If the requested letter would be last anyway, we do not move it first. All earlier extra moves are forgotten before the last edge. We must make the penultimate edges inexpensive too.

### A small family of predecessors

On a $k$-letter set there exists a family $\mathcal F$ of size $O(2^k\log k/k)$ such that every nonempty $T$ has a designated $j(T)\in T$ with $T\setminus\{j(T)\}\in\mathcal F$. For large $k$, include each subset independently with probability $8\ln(k)/k$. Add a predecessor for each missed nonempty set. Each $T$ of size at least $k/4$ is missed with probability at most $k^{-2}$, and smaller sets number $2^k\exp(-\Omega(k))$ by the binomial tail bound. Taking expectations proves existence. Fix the choices once for each group.

### The path

Take $L=10$, $k=\lfloor d^{3/4}\rfloor$ and $p=d-Lk$. For large $d$, split the letters into a core of size $p$ and disjoint groups $G_1,\ldots,G_L$ of size $k$. Assign the selected core subset to its chain as in §2. Write $P=a_1\ldots a_r$ and $R=a_{r+1}\ldots a_p$, and let $T_i=U\cap G_i$.

Set aside $r=0$, $r=p$ and any case with an empty $T_i$. There are at most $2^d(2\cdot2^{-p}+L2^{-k})$ such sets. For each use the simple paths of §3 with two nearly equal halves in both orientations. Even charging $d(d+1)$ edges per set gives $o(B_d)$.

Otherwise put $j_i=j(T_i)$, $S_i=T_i\setminus\{j_i\}$, and list $S=\bigcup_i S_i$ in increasing order. The ordinary word is
$$
 a_r,\ldots,a_1,\quad S,\quad j_L,\ldots,j_1 .
$$
Put $y=x$ unless $x=j_1$, in which case put $y=a_r$. Prepend $y$ only if $y\ne a_r$. Thus $x$ is either first or last.

Use the following starting order, concatenating all four lists.

1. The unused core suffix $R$.
2. All letters of the groups outside $S$, except $y$, in increasing order.
3. The letters of $P$ and $S$ other than $y$, together in increasing order.
4. The single letter $y$.

This order depends only on the core subset, the $S_i$ and $y$. In particular the future $j_i$ are mixed with unselected letters in list 2, except for a possible $y$.

The starting head $a_{r+1}$ is never moved. Consecutive moves differ. If $y$ is repeated its first appearance at the front is followed by $a_{r+1}$, while its second is followed by a moved letter. All remaining post-move heads are distinct. The path is vertex-simple.

### Counting the union of edges

Write $\delta=C\log k/k$ with $C$ large enough that $|\mathcal F|\le\delta 2^k$ for each group. Before the last $L$ moves there are at most $O(2^p(\delta 2^k)^L d^2)$ edges. Indeed, choose the core subset, the $S_i$, the one first letter $y$ and the move index. These choices determine the word so far and its starting vertex.

After processing the reverse core prefix and $S$, the order starts with $S$ reversed and $P$, followed by $y$ if its ordinary occurrence is still pending, then $R$ and the remaining group letters in increasing order. Each subsequent move removes its letter from the remaining list or from the pending position, and places it at the front.

Just before moving $j_i$, for $i\ge2$, the source and label are determined by

* the core subset, including its assigned ordering,
* $T_i,\ldots,T_L$ and $S_1,\ldots,S_{i-1}$,
* the pending letter, if any.

For $i=2$ the only possibilities are no pending letter and $j_2$ itself. In particular $j_1$ can never be pending. This costs at most $2\delta 2^d$ edges. For $i\ge3$ there are at most $1+Lk$ possibilities, at a cost of at most $(1+Lk)\delta^{i-1}2^d$ for that step. In total, all nonterminal costs for these paths are
$$
 O\bigl(2^d(d^2\delta^L+\delta+k\delta^2)\bigr)=o(B_d),
$$
since $k$ is of order $d^{3/4}$ and $B_d$ is of order $2^d/\sqrt d$.

After $j_2$ the pending letter is gone. The source of the last edge consists of $j_2,\ldots,j_L$, the reverse of $S$, the whole core permutation $P,R$, and all group letters outside $S\cup\{j_2,\ldots,j_L\}$ in increasing order. **Only the chain and the $T_i$ matter.** The position separating $P$ and $R$ no longer matters. The number of terminal edges is at most
$$
 B_p 2^{Lk}=(1+o(1))B_d
$$
by Stirling and $p/d\to1$. Together with §1 this proves the sharp asymptotic minimum.

## Sources and scope

The move-to-front convention, last-occurrence observation, Theorem 6 and the use of symmetric chains come from [Becker et al.](https://arxiv.org/pdf/2610.39311v2). The common-prefix construction for [the last-only question](../order-graphs/PROOF.md) is related. The smaller leading constant here uses the choice of either endpoint and the small predecessor families. The [earlier elementary proof](EARLIER.md) gives another way to disprove the same bound. See the [verification scope](README.md) for the distinction between the finite theorem and the asymptotic arguments.
