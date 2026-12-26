# Complete mappings of finite Rees zero-matrix semigroups

## Criterion

Let $G$ be a finite group and let $I,\Lambda$ be finite nonempty sets of sizes $m,n$. Let $P=(p_{\lambda j})$ have entries in $G$ or an extra symbol $0$. In $S=M^0(G,I,\Lambda,P)$ we have an absorbing zero and the rule
$$
(i,g,\lambda)(j,h,\mu)=(i,gp_{\lambda j}h,\mu)
$$
when $p_{\lambda j}\ne 0$, and zero otherwise. We identify nonzero positions with edges of the bipartite support graph between $\Lambda$ and $I$. A complete mapping is a bijection $f$ such that $x\mapsto xf(x)$ is also bijective.

First find **one** nonnegative integer array $H$ supported on the edges, with row sums $m$ and column sums $n$. If none exists there is no complete mapping. Otherwise the following is a necessary and sufficient test.

1. If $G$ admits a complete mapping, or if $mn$ is even, the answer is yes.
2. In the remaining case take a surjective group homomorphism $\pi:G\to C_q$ with odd kernel onto a cyclic group of order $q=2^d$, $d\ge1$. Write $\ell_{\lambda j}=\pi(p_{\lambda j})$ additively on the support. Direct each support edge from $\lambda$ to $j$ with label $\ell_{\lambda j}$. Wherever $H_{\lambda j}>0$, also include the reverse arc with label $-\ell_{\lambda j}$. The answer is yes if and only if some directed cycle has **nonzero label sum** in $C_q$.

This answers [Araújo, Bentz, Cameron, Hendrey and Kinyon, Problem 15.9](https://arxiv.org/pdf/2608.25092v1#page=60). The support test is their Theorem 6.2 and Lemma 7.3. The positive cases in step 1 follow from their Theorems 6.2 and 7.5. By Hall–Paige the remaining groups have a nontrivial cyclic Sylow 2-subgroup, and their Lemma 5.3 supplies $\pi$. Our task is step 2. It works for **every** allowed choice of $H$ and $\pi$.

## Why a cycle is necessary

The bijection $x\mapsto xf(x)$ fixes zero, so $f$ must fix zero as well. For a complete mapping count the nonzero rows $(i,g,\lambda)$ for which $f(i,g,\lambda)$ has first index $j$. The resulting array $A_{\lambda j}$ is supported on the edges and has margins $m|G|, n|G|$. In particular $A/|G|$ is a fractional support weighting and integral flow gives $H$.

Suppose step 2 applies. In the lists of nonzero rows, assigned columns and products, the projected group coordinates each have sum
$$
B=mn|\ker\pi|\sum_{x\in C_q}x=q/2\quad\text{in } C_q.
$$
This uses the oddness of all three factors and cancellation of inverse pairs. The multiplication rule gives $B=2B+\sum A_{\lambda j}\ell_{\lambda j}$. Hence the label sum weighted by $A$ is $-B\ne0$.

The signed array $A-|G|H$ has zero margins. It gives a circulation using forward arcs for positive differences and reverse arcs for negative ones. Its label sum is still $-B$ since $q$ divides $|G|$. Decompose this integer circulation into directed simple cycles by following positive flow until a vertex repeats and subtracting a unit cycle. At least one cycle has nonzero label sum.

## Reducing the construction to three margins

By [Lemma 6.3 of the same paper](https://arxiv.org/pdf/2608.25092v1#page=19) it suffices to construct a complete mapping over $C_q$, since the identity on the odd kernel $K$ is a complete mapping. Its product map is squaring, with inverse $x\mapsto x^{(|K|+1)/2}$. An unsupported position stays unsupported. A supported position of label zero is allowed.

Consider reduced rows $(\lambda,g)$ and columns $(j,h)$ over $C_q$. Each supported cell carries symbol $g+\ell_{\lambda j}+h$. We seek a **multiset** of cells with each row used $m$ times, each column used $n$ times and each symbol used $mn$ times.

These counts suffice. Regard the occurrences as distinct edges between rows and symbols. Split the $mn$ occurrences at each symbol into $n$ vertices of degree $m$ in any way. The resulting $m$-regular bipartite multigraph factors into $m$ perfect matchings by Hall's theorem and repeated deletion. Indeed the $m|X|$ edges from a vertex set on one side meet at least $|X|$ vertices on the other. Use the matchings to label the occurrences by $i\in I$. Each row sees each $i$ once, and each symbol sees each $i$ exactly $n$ times.

Now use the occurrences as edges between columns and pairs $(i,\text{symbol})$. Both sides have degree $n$, so another factorization labels these edges by $\mu\in\Lambda$, once per label at each endpoint. An occurrence with these labels pairs $(i,g,\lambda)$ with $(j,h,\mu)$ and has product $(i,g+\ell_{\lambda j}+h,\mu)$. Every full nonzero row, column and product occurs once, even if a reduced cell was repeated. Add the zero pair.

## Setting up the trade

Choose a directed simple cycle of nonzero sum. It has length $2r$, $r\ge2$, since the two opposite arcs on one edge cancel. Number its rows and columns so that the diagonal edges $(i,i)$ are used in reverse and the other edges are $(i+1,i)$ for $i<r$ and $(1,r)$ forward. Each diagonal edge has $H_{ii}\ge1$.

We may add row and column constants to the labels. Subtract the corresponding constants from the reduced row and column coordinates to preserve every symbol and all three margins. Along the path obtained by removing $(1,r)$, choose the constants successively to make all labels zero. The remaining label is the nonzero cycle sum. Multiplying all labels and coordinates by the inverse of its odd part, we may assume this label is $s$, a power of two dividing $q/2$.

For every edge $(\lambda,j)$ take $H_{\lambda j}$ copies of its block. Among the $mn$ copies, prescribe an offset $\delta=0$ for $(mn+1)/2$ and $\delta=1$ for the rest. Include one distinguished copy of each diagonal cycle edge among the zero offsets. This is possible since $r\le\min(m,n)\le(mn+1)/2$. Within each copy take every $g$ once with
$$
h=g+\delta-\ell_{\lambda j}.
$$
This gives the required row and column margins. The symbols in each copy are $2g+\delta$. Thus every even symbol appears $mn+1$ times and every odd symbol $mn-1$ times. We will replace one occurrence of each even symbol by one of each odd symbol without changing the margins. All deletions use only the distinguished diagonal copies, where $h=g$.

## Unit step

If $s=1$, for each $0\le a<q/2$ remove the $r$ pairs $((i,a),(i,a))$ for $1\le i\le r$. Pair each column $(i,a)$ with row $(i+1,a)$, taking $r+1$ to mean 1. This replaces one copy of $2a$ by $2a+1$ and leaves the other $r-1$ symbols unchanged.

## Larger steps

If $s\ge2$, divide the integers $0,\ldots,q/2-1$ into consecutive intervals $[a,a+s-1]$ of length $s$. On each interval remove the diagonal pairs indexed by the points
$$
(1,a+1),\ldots,(1,a+s-1),\qquad (2,a),\ldots,(r,a).
$$
Here a point $(i,g)$ indexes both the row and column with those coordinates. Reconnect the same rows and columns as follows.

| Row | Column | Symbol | Range |
|---|---|---|---|
| $(2,a)$ | $(1,a+1)$ | $2a+1$ | once |
| $(1,g)$ | $(1,g+1)$ | $2g+1$ | $a+1\le g\le a+s-2$ |
| $(1,a+s-1)$ | $(r,a)$ | $2a+2s-1$ | once |
| $(i+1,a)$ | $(i,a)$ | $2a$ | $2\le i<r$ |

The second line is empty when $s=2$ and the last is empty when $r=2$. The third line uses the entry $s$. After cancelling $r-2$ common copies of $2a$, the old symbols are precisely $2a,2a+2,\ldots,2a+2s-2$ and the new ones $2a+1,2a+3,\ldots,2a+2s-1$.

Different intervals use disjoint deletion lists. Their union corrects every multiplicity. This gives the required multiset and proves sufficiency.

## Testing the criterion

The array $H$ is found by a bipartite flow with capacities $m$ from the source to each row, $mn$ on each support edge, and $n$ from each column to the sink. Look for value $mn$. For the cycle test, work separately in each strongly connected component. Assign to each vertex the sum along one directed path from a chosen root. If all internal arc labels are differences of their endpoint values, all cycle sums vanish. Otherwise the offending arc gives two directed walks to its head with differing sums. Append the same return path to both and decompose the resulting closed walks. One contains a nonzero simple cycle. Thus one maximum flow followed by linear-time graph processing suffice once the group projection is known.

## A distinction from the sufficient routing tests

Take $G=C_8$ and $m=n=3$. Support the top left $2$ by $2$ square and the entry $(3,3)$. Use label 1 at $(1,2)$ and label 0 on all other supported entries. The weighting $H=3I_3$ gives a directed four-cycle of sum 1, so the semigroup has a complete mapping.

In contrast, multiplying condition (7) of [Theorem 7.11](https://arxiv.org/pdf/2608.25092v1#page=30) over its orbits requires two routing label totals differing by 4 modulo 8. Each routing uses $(1,2)$ at most three times, since only three input index pairs have the required last index. The difference cannot be 4 modulo 8. The same obstruction applies to condition (9) of [Theorem 7.14](https://arxiv.org/pdf/2608.25092v1#page=32) and hence to the anchored specialization in [Theorem 7.17](https://arxiv.org/pdf/2608.25092v1#page=34).
