# A finite test for recolourability of all clique blowups

## Statement

Huang, Ma and Zhang, [Frozen colorings and recolorability of blowups, §8, p. 13](https://arxiv.org/pdf/2610.27527#page=13), ask which finite graphs have every blowup recolourable. They replace each vertex by a nonempty clique, joining cliques completely across edges. A graph is recolourable if for every $k$ strictly greater than its chromatic number, the proper colourings with palette $[k]$ form a connected graph under single-vertex changes.

We give a finite test on the base graph, a bound on witnesses to failure, and a uniform linear bound on recolouring distance for graphs passing the test. A second test gives an equivalent certificate using the incidence matrix of maximal independent sets. The problem of describing the class by graph structure, for example by forbidden induced subgraphs if the class is hereditary, remains open.

Let $G$ be a finite simple graph with $n\ge1$ vertices. Define

$$
D=3^n(n+1)n!,\qquad B=D+n+1.
$$

**Theorem.** The following conditions are equivalent.

1. Every positive clique blowup of $G$ is recolourable.
2. For each $1\le k\le B$ and positive integer weighting $w$ with $w(v)\le k-1$ for every $v$, if $G(w)$ is $(k-1)$-colourable, its $k$-colourings are connected.
3. For each $1\le k\le B$, group all ordered lists of $k$ independent sets of $G$ (empty sets allowed) by their vector of vertex counts. Within each group with all counts positive and at least one list having an empty entry, all lists are connected by transfers of one vertex occurrence between two entries preserving independence and distinctness within each entry.
4. For some $c_G$ and every positive $w$, the distances between any two proper $k$-colourings of $G(w)$ are finite and at most $c_G\sum_v w(v)$ whenever $k>\chi(G(w))$.

One may take $c_G=4(2^{n B}-1)+6$. For $n=0$ every colouring space is a singleton. The witness bound is deliberately coarse.

## Correspondence with transfers

Use the independent sets $I_i$ introduced by Huang, Ma and Zhang just before Lemma 2.1 in §2. Entry $i$ records the cliques using colour $i$, indexed by base vertices. Each list with count vector $w$ can be realised by independently assigning the $w(v)$ distinct colours appearing at $v$ to its labelled vertices. A transfer of $v$ from $i$ to $j$ requires $v\in I_i$, $v\notin I_j$ and no neighbour of $v$ in $I_j$. It lifts to recolouring the unique vertex of the clique at $v$ currently coloured $i$. Conversely every legal change projects to such a transfer.

A group contains a list with an empty entry exactly when a colour can be spared. In that case every count is at most $k-1$. Thus (1) implies (2) and (2) implies (3). We will lift a path to a target with a spare colour before correcting the permutations inside cliques. This avoids identifying different labelled colourings without justification.

## Two cutoffs

The argument below uses $D=3^n(n+1)n!$. The [Lean proof](../../lean/ColourAnswer.lean) uses $D=F(n,1)$ instead, where
$$
F(0,a)=1,\qquad F(n+1,a)=(2a+1)F(n,a(2a+1)).
$$
In both cases $B=D+n+1$. The only input that changes is the zero-sum lemma.

Here is the recursive version. In a zero-sum list of integers from $[-a,a]$, mark a position and take a shortest zero-sum sublist containing it. Start with the marked term. If the running total is positive, choose a remaining nonpositive term. If it is negative, choose a nonnegative one. The remaining terms sum to the negative of the current total, so these choices are possible. Every total stays in $[-a,a]$. The nonempty prefix sums, including the final zero, are distinct. Otherwise delete the block between two equal sums, retaining the first position and contradicting minimality. Thus the sublist has at most $2a+1$ terms.

For vectors, partition the list into blocks of this size or smaller, each balancing the first coordinate. This is possible by repeating the scalar argument on the rest of the list. Sum the other coordinates in each block. The resulting vectors have entries bounded in absolute value by $a(2a+1)$ and sum to zero. Mark the block containing the designated position. Induction on dimension selects at most $F(n,a(2a+1))$ blocks including that block and balancing the remaining $n$ coordinates. Take their union. In dimension zero a single marked term suffices. This proves the recurrence directly, with positions kept distinct even when vectors repeat.

### Finite labels and connectivity

In the [formal model](../../lean/ColourGraph.lean), a surjection $p:U\to V$ specifies the cliques. A map $f:U\to C$ is proper when equal colours on two distinct copies force their images under $p$ to be distinct and nonadjacent. If a proper colouring exists, $x\mapsto (p(x),f(x))$ is injective, giving $|U|\le n|C|$. Numbering $U$ and $C$ therefore reduces the bounded cases to a finite set of surjections between fixed finite types. [Renaming](../../lean/ColourLabels.lean) preserves properness, an unused colour, and every single-copy move in both directions.

For the [Boolean check](../../lean/ColourDecision.lean), consider every set of colourings closed under legal moves. Such a set that contains one proper colouring must contain all proper colourings exactly when the recolouring graph is connected. One direction follows by following a path. For the other, the set reachable from the chosen colouring is itself closed. This removes even the quantifier over arbitrary path lengths from the test.

## A bounded zero-sum lemma

Every finite list of vectors in $\{-1,0,1\}^n$ summing to zero splits into nonempty zero-sum sublists of length at most $D$, except that the empty list needs no sublists.

It suffices to bound a nonempty list admitting no proper nonempty zero-sum sublist. Form a matrix $M$ with the distinct vector types as columns and let $a$ be their positive integer multiplicities. Thus $Ma=0$ and no nonzero integer vector $b$ with $0\le b\le a$ and $Mb=0$ exists other than $a$.

Every nonnegative real kernel vector supported on these types is a sum of at most $3^n$ positive multiples of nonnegative integer kernel vectors with norms $\|u\|_1\le(n+1)n!$. Indeed, inside its support choose a nonzero nonnegative kernel vector of smallest support $T$. The columns on $T$ have nullity one. Otherwise perturb in an independent kernel direction, choosing its sign to decrease some positive coordinate, and go to the first zero. This retains a nonzero vector by independence and shrinks the support. Now $r=|T|-1\le n$. On $r$ independent rows the signed maximal minors give a nonzero kernel vector for the entire restriction. Choose its overall sign to make it positive on $T$ and extend by zeros. Each entry is at most $r!$ by the determinant expansion. This also covers a zero column, using the empty determinant $1$. Subtract the largest multiple of this vector that leaves the given kernel vector nonnegative. At least one support coordinate vanishes. Iteration terminates within the claimed number of steps.

Apply the decomposition to $a$. If a coefficient is at least one, its integer vector is bounded by $a$, hence equals $a$ by minimality. Otherwise the norm is at most $3^n(n+1)n!$. This proves the bound. Repeatedly splitting off a minimal nonempty zero-sum sublist proves the lemma.

## Patching the transfers

Assume (3). Fix positive $w$, write $N=\sum_v w(v)$, and choose any $k>\chi(G(w))$. Fix a target colouring omitting some colour $i_0$. Let $X$ be the list of an arbitrary source colouring and $Y$ that of this target. Apply the lemma to the indexed list

$$
d_i={\bf1}_{X_i}-{\bf1}_{Y_i},\qquad i\in[k].
$$

This partitions the colour indices into blocks of size at most $D$ on each of which the source and target have equal count vectors.

First treat the block containing $i_0$. For a block to be treated, form two shorter lists with its current and target columns. If the target on that block has no empty entry, also borrow the fixed empty column $i_0$ on both sides. This is possible because the first block had an empty target, and later stages restore every borrowed column. For each vertex missing from the shorter lists pick one current column outside the block containing it. Such a column exists because $w$ is positive and the block has equal counts on its two sides. Adjoin the distinct columns so chosen unchanged to both shorter lists. There are at most $n$ of them. Borrowed columns are taken from the current global list, regardless of what their ultimate targets are.

The augmented lists have identical positive counts, length at most $D+n+1$, and an empty entry in the target. By (3) they are connected by transfers. The same transfers work in the full lists because legality uses only the two columns involved. At the end, every column outside the selected block is restored as a set, so the next block has its original counts and columns. This proves by induction that the target list is reached.

Each block path can be chosen simple in a space of at most $2^{n B}$ lists. Blocks already matching their target need no steps. There are at most $2N$ nontrivial blocks, since each has an index with a nonempty source or target and each whole list has only $N$ occurrences. Lifting the paths gives at most $2N(2^{nB}-1)$ moves to a colouring with the target list.

The spare colour is now unused globally. Within any replacement clique swap two colours by moving the first vertex to the spare, the second to the first colour and the first to the second colour. Both original colours were present in that clique, so no adjacent clique uses either one. The spare is free again after each swap. At most $N$ swaps put every labelled vertex in its target colour. Connecting two arbitrary colourings through this same target gives (4), which implies (1).

## Related results and scope

[Ohsugi and Tsuchiya, Theorems 1.1 and 3.3 and Remark 3.5](https://arxiv.org/html/2303.12824v3) relate the stable set ring to colourings of replication graphs. Their equivalence uses Kempe changes, allows induced subgraphs and includes the chromatic threshold. They also give a palette cutoff for that equivalence on perfect graphs. Here a move changes just one vertex. We use a spare at the target and only test positive counts, since all replacement cliques must be nonempty. This explains the extra covering columns. The decomposition into small relations is a standard finite-generation argument, for which we included an explicit elementary bound.

The test can enumerate all lists of lengths at most $B$ and run graph search in each required count group. The bound makes this a decidability statement. Even for $n=4$ the displayed $B$ is 9,725.

## An obstruction in the incidence matrix of maximal independent sets

Let $G$ be a nonempty finite simple graph. Let $\mathcal M$ be the family of its maximal independent sets. Repetitions are allowed in a multiset of members of $\mathcal M$. Write $m_P(v)$ for the number of members of $P$ containing $v$, counted with multiplicity. Say $P$ covers $G$ if every such count is positive.

The following is a static forbidden configuration in this incidence matrix. Use the bound $B$ in the finite test. Choose

* an integer $2\le k\le B$ and a cover $T$ of size $k-1$,
* a nonempty family $\mathcal F$ of covers of size $k$, containing none of the multisets $T+\{J\}$ for $J\in\mathcal M$.

For each $P\in\mathcal F$, each member $I$ of $P$, and each $J\in\mathcal M$ for which $P-\{I\}+\{J\}$ lies outside $\mathcal F$, require that some $v\in I\setminus J$ satisfy

$$
m_P(v)=\min_{L\in \mathcal F\cup\{T\}}m_L(v).
$$

The requirement includes replacements that cease to be covers.

**Incidence criterion.** All positive clique blowups of $G$ are recolourable if and only if its maximal independent sets contain no such configuration.

For any positive integer vector $w$, say a multiset is sufficient if $m_P\ge w$ coordinatewise. Take $k$ members of $\mathcal M$ in some order, say $P_1,\ldots,P_k$. The lists $X_i\subseteq P_i$ of count $w$ exist exactly when $P$ is sufficient. For each $v$ just choose $w(v)$ of the positions containing $v$. These choices are independent across vertices. All such lists are connected by transfers, since for each $v$ one can exchange positions one at a time to match any other choice.

If one member is replaced and both multisets are sufficient, align the common members and put the change in one position. The available positions for each vertex before and after have an intersection of size equal to the smaller of their sizes. Hence there is a common list. Conversely any two ordered maximal extensions of the same indexed list can be changed into each other one position at a time while still containing that list. Each single transfer belongs to one common ordered extension, by extending the larger of the two sets at each affected position. It follows that a transfer path induces a sequence of single-member replacements through sufficient multisets connecting any chosen extensions of the endpoints. In particular, the component of an extension is independent of the choice of extension.

In the other direction any sequence of sufficient replacements lifts from an arbitrary list in the first extension to any list in the final extension, with the ordering of the final extension determined by the successive replacements. A prescribed endpoint may therefore come out with a permutation of the colours.

If the configuration exists, take $w$ to be the displayed minima. Starting at any $P\in\mathcal F$, every replacement leaving the family drops some count below $w$. Yet $T$ is sufficient and so gives a $(k-1)$-colouring of $G(w)$. A list from $P$ cannot reach a list from $T$ with an additional empty position, for the latter has an extension $T+\{J\}$ outside the family. Since each recolouring projects to a transfer, lifting the two lists to labelled colourings gives a failure at $k>\chi(G(w))$. This direction holds without the bound on $k$.

Conversely suppose no such configuration exists. Take a count group in condition (3), with positive count $w$ and target list having an empty position. Extend an arbitrary source list to a multiset $P$ of maximal independent sets. Extend the target after deleting its empty position to a cover $T$ of size $k-1$. Form $\mathcal F$ of all multisets obtainable from $P$ by replacements through sufficient multisets. An exit lowers a count below $w(v)$, so it loses some vertex with current count exactly $w(v)$. This equals the minimum over $\mathcal F\cup\{T\}$. Thus $\mathcal F$ must contain $T+\{J\}$ for some $J$, or it would give the forbidden configuration. Lift the replacements to transfers. The resulting target up to permutation can be put in the prescribed order. Exchange the empty entry with any other by moving all occurrences from that entry to the empty one. These exchanges permit arbitrary permutations, since a swap of two other entries can be made with three exchanges using the empty one. This proves (3). The implication from (3) to (1) proved above takes care of labels inside each clique. This direction uses the bound on $k$.

The family in this certificate describes a cut under single-member replacements. Its size can be very large. The certificate need not arise from a frozen colouring, as the following example illustrates.

### A six-cycle and a separate edge

Consider $G=C_6\sqcup K_2$. For unit weights and three colours, give the three opposite pairs of the cycle distinct colours. The cycle is frozen, since each vertex sees both other colours. The separate edge always has a move. No recolouring path can change the cycle to a two-colouring. This is the frozen induced subgraph mechanism of Huang, Ma and Zhang, Lemma 2.3.

Write $a,b$ for the edge endpoints. For $T$ take the bipartition classes of the cycle with $a$ added to one and $b$ to the other. For $\mathcal F$ take the six ways to attach one endpoint to each of the three opposite pairs while using both endpoints. All these sets are maximal independent sets. The minimum at every vertex is one. Changing the cycle part of a member must lose a cycle vertex, since an opposite pair is maximal on the cycle. Changing only its endpoint leaves the family exactly when the lost endpoint appeared once.

In fact no singleton family can witness failure on this graph, at any $k$. Every maximal independent set uses exactly one endpoint, so in any size-$k$ cover $P$ some endpoint has greater count than in $T$. Switching that endpoint in one member gives an exit from $\{P\}$ whose only lost vertex is above the minimum.

## Related decision method

There is another route to decidability via [Ganardi, Majumdar, Pavlogiannis, Schütze and Zetzsche, Theorem 4.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol229-icalp2022/LIPIcs.ICALP.2022.124/LIPIcs.ICALP.2022.124.pdf#page=9). Their theorem computes a semilinear description of a congruence from a semilinear generating relation. The following is an application to the graph question.

Give a vector $x$ one coordinate for each independent set, including the empty set, and count colours with each support. Put $A_I=(1,{\bf1}_I)$ for the column of $A$ indexed by $I$. Use the finite generating pairs
$$
 e_I+e_J \ \longleftrightarrow\ e_{I\setminus\{v\}}+e_{J\cup\{v\}},
 \qquad v\in I\setminus J,\quad J\cup\{v\}\text{ independent}.
$$
Adding an arbitrary vector of nonnegative counts keeps the unused colours of the move unchanged. The generated congruence is therefore precisely reachability on multisets of supports. The condition that all $x,y$ with $Ax=Ay$, positive vertex counts and $y_\varnothing>0$ be congruent is expressible in Presburger arithmetic.

To recover the ordered target, lift each multiset step by choosing colour names carrying the two prescribed supports. At the end a colour is empty. One can move a whole colour class into an empty name one vertex at a time, since the class is independent. With the empty name as a buffer these operations permute all classes into their target positions. Correct the copy labels inside each clique as in the transfer proof. This decision method does not require the explicit palette cutoff.
