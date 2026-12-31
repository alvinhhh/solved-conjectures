# A linear excess for claw-free graphs of maximum degree three

For a graph $G$ write $I_n(G)$ for the simplicial complex of vertex sets containing no independent set of size $n$. Use the [elementary collapse convention](PROOF.md) of Kim and Lew. Write $C,L$ for the collapsibility and Leray numbers, using real coefficients.

**Theorem.** For integers $k\ge2$ and $s\ge0$, let $n=7k+1+s$. There is a connected claw-free graph $G$ of maximum degree three with
$$
             \alpha(G)=n,\qquad C(I_n(G))=L(I_n(G))=2n+k-2 .
$$
Consequently for every $n\ge15$ the maximum over claw-free graphs of maximum degree at most three is at least
$$
                  2(n-1)+\left\lfloor\frac{n-1}{7}\right\rfloor .
$$
The coefficient $2$ proposed by the natural odd-degree extension of the even-degree bound thus fails by a linear amount. This concerns the collapsibility question immediately before [Kim and Lew, Problem 8.2](https://arxiv.org/pdf/1912.12605v1#page=32). The rainbow question is separate.

## The chain

Build a graph $H$ from $k$ rows, each with four terminals in two pairs $L_i=\{\ell_{i,0},\ell_{i,1}\}$ and $R_i=\{r_{i,0},r_{i,1}\}$. Use distinct internal vertices for all paths below.

* In row $i$ join every left terminal to every right terminal by a path of length three.
* Between successive rows $i,i+1$ put a path of length two from $r_{i,j}$ to $\ell_{i+1,j}$ for $j=0,1$.
* Join the two terminals in $L_1$ by a path of length $3+2s$. Join the two terminals in $R_k$ by a path of length three.

The graph has $14k+2+2s=2n$ vertices and $16k+2+2s=N$ edges. The terminals have degree three and the other vertices degree two. Every edge has at most one terminal. Thus its line graph $G=L(H)$ is connected of maximum degree three and is claw-free because the neighbors of any edge are covered by its two endpoint cliques. An independent $n$-set of $G$ is a perfect matching of $H$.

An odd path here either matches both terminals along the path or matches neither, with the odd or even edges forced respectively. This follows by alternating at its internal vertices. A length-two path matches exactly one terminal. Call a terminal covered externally when matched on a path other than a path inside its row between left and right.

The two terminals in $L_1$ have the same external status. In any row the numbers of externally covered left and right terminals agree, since internal paths covering terminals each take one on each side. If the left pair have a common external status, so do all four terminals in that row. The two paths to the next row then force the opposite status on its left pair. This proves alternation through the chain.

Call a row **active** if all four terminals are covered internally. In each active row there are two choices, the two perfect matchings of $K_{2,2}$. In every other row all four internal paths use their middle edges. The end paths allow either status. Thus there are exactly two phases, specified by which parity of rows is active, and within each phase the choices in active rows are arbitrary and independent. This proves $\alpha(G)=n$.

Write $A,B$ for the two sets of rows of common parity, with $a=|A|$, $b=|B|$ both positive. The two sets of perfect matchings are indexed by the two parts of the disjoint union
$$
                       P=\{0,1\}^A,\qquad Q=\{0,1\}^B .
$$
Each edge of $H$ belongs to a nonempty set of these matchings. On a path inside a row its two outer edges occur exactly when that row is active and the corresponding bit has one specified value. Its middle edge occurs for all matchings in the other phase and for the other bit in the active phase. Every edge between rows or at an end occurs in just one entire phase.

For each row $i$ and bit $d$ reserve one outer edge on an internal path selected by that bit. These $2k$ distinct vertices of $G$ are the **representatives**. Each occurs exactly in the matchings of its phase with bit $d$ at $i$. The set of matchings containing any one vertex of $G$ contains the set of matchings containing some representative.

## The lower bound

The Alexander dual of $I_n(G)$ on its $N$ vertices is the union of the simplices on the complements of the perfect matchings. The nerve $K$ of this cover consists of the collections of matchings which miss some edge of $H$. Every nonempty intersection in the cover is a simplex, so the nerve theorem gives a homotopy equivalence. By the last observation about representatives, it suffices to test whether the collection misses a representative.

Write $\Delta(P)$ for the full simplex on $P$. Let $D_A$ be the union of the simplices on the sets of strings in $P$ having one particular bit fixed to one particular value, over all positions and values. Define $D_B$ on $Q$ in the same way. Missing a representative means that within its phase the chosen strings have one such bit fixed, with no restriction on the other phase. Hence
$$
  K=(D_A*\Delta(Q))\ \cup\ (\Delta(P)*D_B).
$$
The two pieces are contractible. Their intersection is $D_A*D_B$.

The cover defining $D_A$ has a nonempty intersection precisely when it prescribes at most one value at each position. All such intersections are simplices. Its nerve is the join of $a$ two-point spaces, a sphere of dimension $a-1$. Similarly $D_B\simeq S^{b-1}$. It follows that $D_A*D_B\simeq S^{k-1}$. Reduced Mayer–Vietoris gives $\widetilde H^k(K)\ne0$. By combinatorial Alexander duality
$$
              \widetilde H_{N-k-3}(I_n(G))\ne0.
$$
Therefore $C\ge L\ge N-k-2$ by [Kim and Lew, Section 2](https://arxiv.org/pdf/1912.12605v1#page=5).

## The matching upper bound

Query all $N-2k$ nonrepresentatives first, paying one for a link and zero for a deletion by [Kim and Lew, Lemma 3.1](https://arxiv.org/pdf/1912.12605v1#page=7). Fix a leaf of these queries. A perfect matching still imposes a restriction exactly when all its nonrepresentatives have been retained by linking.

In phase $P$, each nonrepresentative is used always, never, or according to a single bit. Consequently the surviving strings of that phase either form the empty set or form a product $\prod_{i\in A} E_i$, with $\varnothing\ne E_i\subseteq\{0,1\}$. The same holds independently as a description of the surviving strings in $Q$, even though the fixed decisions may affect both phases.

If no string survives in $P$, its representatives are unrestricted. Otherwise a set of representatives avoids every remaining forbidden set from $P$ exactly when **some** row $i\in A$ has none of its representatives with bit in $E_i$ selected. This condition can be decided at cost at most $a-1$. Process rows in order. Within a row, query allowed representatives until the first acceptance or until all are rejected. In the latter case the condition is satisfied and all further representatives of this phase are unrestricted. After the first acceptance in a row, the other representatives of that row have no effect. If the first $a-1$ rows each have an acceptance, the allowed representatives of the last row are absent and only a simplex remains on the unrestricted ones. This includes $a=1$.

The two conditions involve disjoint sets of representatives, so concatenate their decision trees, carrying the unconstrained vertices along as simplex factors. The remaining cost is at most $(a-1)+(b-1)=k-2$. Thus $C\le N-2k+k-2=N-k-2=2n+k-2$, proving equality. Taking $k=\lfloor(n-1)/7\rfloor$ gives the asserted bound for all $n\ge15$.
