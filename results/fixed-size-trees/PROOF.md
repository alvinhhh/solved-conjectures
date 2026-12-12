# Fixed-size connected subtraction on trees

[Source, prior work and verification](README.md) · [Lean proof](../../lean/FixedTree.lean)

**Question.** Antoine Dailly, 2018, [doctoral thesis, §5.6.2, Open Question 5.37, printed p. 138](https://daillya.github.io/Manuscrit.pdf#page=147), following Theorem 5.36 on p. 137. Does the theorem for size 2 extend to every fixed N ≥ 3, and if not, to which sizes? Precisely, must every nonterminal finite tree have either all options of outcome N or all options of outcome P, with Grundy value 0 or 1 respectively? In this paragraph outcome N means a win for the next player.

**Yes for every positive size.** In fact every maximal play from the same tree has exactly the same number of moves. This is a short extension of the persistence argument for size 2. It does not require that terminal vertex sets coincide.

## Proof

Fix a positive integer d. We use normal play, so a player with no move loses. A legal move deletes exactly d connected vertices leaving a connected remainder or nothing. In a tree a proper such deletion consists of one side of a single cut edge, because two edges between the connected parts would form a cycle.

Induct on the number n of vertices. Terminal trees, including the empty position, have length zero. For d ≤ n < 2d every available move ends play. For n=2d any move leaves a connected tree of order d which can and must be taken in one more move.

For n>2d take any two distinct legal deleted sets A,B. Pick a vertex outside their union, which exists by counting, and root there. Both sets are full descendant subtrees. They are disjoint since two such subtrees are nested or disjoint and they have the same order. After deleting either one, the other remains a legal move. Both orders give the same tree T minus their union. This remainder contains the root and every path from a surviving vertex to the root. By induction the lengths from the two first options are therefore both one plus the unique length from that common tree. Since the first options were arbitrary, the length from T is unique.

A terminal tree has Grundy value 0, and all moves reduce this unique length by one. The Grundy value is the least nonnegative integer missing among the values of the options. For positive length L, all options have value (L−1) mod 2 by induction, so the missing value is L mod 2. Thus every option is winning for the next player when L is even, and every option is losing when L is odd. For a forest played as a disjunctive sum the value is the parity of the sum of the component lengths.

## Counting the length in linear time

For a temporary root r, prune bottom-up. A vertex has residual size one plus the sum of its children's residual sizes. When this equals d, delete that whole residual subtree and pass zero to the parent. At the root include a last deletion if its total is d. This is a legal play, possibly incomplete because it never removes r while leaving a nonempty tree.

For any maximal play choose r in its terminal tree, or in its last removed set if the tree is exhausted. Every deletion before a possible final whole-tree move is then a descendant subtree. Bottom-up pruning realizes the same count. If a vertex is deleted, any deletions strictly below it must already have occurred, since a surviving descendant could no longer reach the root. If it survives, consider its residual at termination. To see why, process vertices from leaves toward r. Once all required deletions strictly below a vertex have occurred, a residual subtree of size d cannot be swallowed by a proper ancestor's size-d move, which would need at least one extra vertex. Nor can it persist to the end, as it would be playable. A residual size other than d cannot be taken with this vertex as the top. This determines all deletions inductively. For every other root the computed play can be extended to a maximal play, so its count is no larger. Maximizing over r therefore gives the actual length.

For each oriented edge u→v compute the residual on u's side with parent v. One postorder and one preorder traversal suffice. At u sum all incoming messages plus one, then subtract the individual contribution from v to form the subtotal for the outgoing message to v. Replace a subtotal of d by zero. If the total at root u before a possible last deletion is t, its count is (n-t)/d plus the indicator t=d. All sums are at most n. After reading d, replace it by min(d,n+1), which changes no move. With adjacency lists and words holding integers through n+1, the two traversals take linear time and space in n, in addition to reading the input.

**Verification.** [The checker](verify.py) generated all unlabelled trees through order 10 by attaching one leaf in all possible ways, deduplicating by the minimum rooted parentheses encoding. Deleting a leaf proves coverage by induction. For each tree and d from 1 to n+1 it tried every subset of d vertices, checked both connectivity tests and compared the set of complete play lengths with the single computed length. All 2,010 pairs passed. The argument above covers arbitrary orders.
