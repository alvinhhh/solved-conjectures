# An error bound uniform in the path order

Use the notation of [the tree construction](PROOF.md). Put
$B=41t+70$ and $\rho=(60t+95)/B$. Then
\[
             h(n,k)\le \rho n+40(k-1)
             \qquad(k\ge9,\ n\ge15(k-2)).
\]
The argument uses a shorter block with a cycle in place of the center of each tree, and an explicit version of the [padding argument](../bounds/PROOF.md) based on [Davoodi, §5.3](https://arxiv.org/pdf/2612.23384#page=8).

## A block of order linear in $k$

Take five cycles of length $u=D-1=q-4$. At each cycle vertex attach one pendant vertex, called a leaf. Replace the five copies of the tree in the construction by these five graphs. Each cycle vertex plays the role of an internal vertex and is a parent. A hub joins the five cycle vertices in each position. Attach three supports at each leaf and insert lows between corresponding supports exactly as before.

Within one copy a simple path uses at most $u$ cycle vertices and two leaves, or at most one leaf if ending at a cycle vertex. Hence its order is at most $D+1$, or $D$ in the second case. At any specified leaf a path of order $D+1$ ends by traversing the full cycle starting at either adjacent position, with a leaf at each end of the traversal. The initial leaf therefore has two possible choices. Stopping at the last cycle vertex gives order $D$ to the specified parent. Every hub has parents in five different copies. These are exactly the path properties used in the single-raise and insertion proof, which thus applies unchanged. With $5u$ leaves and $5u$ cycle vertices this gives a ready saturated graph of maximum degree five on $41u$ vertices with $60u$ edges.

## Padding

Here is a useful cycle construction. Take $4h$ vertices in cycles of lengths between three and $s$, with at least $2h$ vertices in cycles of length $s$. Partition them into groups of four, each meeting at least two different cycles of length $s$. Give each group a separate hub adjacent to all four members and no other edges. Its maximum increasing order is $s+1$ and it is ready saturated for paths of order $s+2$.

Indeed, the cycle vertices have degree three and the hubs are independent of degree four. A raised hub ends a path of order $s+1$ through a full cycle, so two hubs can use their inserted edge last. A raised cycle vertex uses a different full cycle, its own hub and itself, giving order $s+2$. This also handles insertion to a nonneighbor hub. For two raised cycle vertices use a full cycle at the first hub avoiding both vertices, if possible. Otherwise the two vertices are on distinct full cycles. Traverse the cycle of the first ending at that vertex, then use the new edge and the hub of the second vertex. All paths use the current degrees. This graph has $5h$ vertices and $8h$ edges.

The groups exist for $h\ge2s$ and $s\ge5$. Divide $4h$ by $s$ and use as many full cycles as possible. A remainder at least three gives one more cycle. For a remainder of one or two, replace the last full cycle and the remainder by two cycles of lengths three and $s+\text{remainder}-3$. At least $4h-2s\ge2h$ vertices are in full cycles. List the vertices consecutively by cycles, full ones first. Group positions $j,j+h,j+2h,j+3h$ for $0\le j<h$. The first two are in distinct full cycles since $s\le h$. We can also take $h=s\ge3$ by using four full cycles.

Now suppose $15(q-1)\le r<56q$. For $q\ge10$ take $d\in\{2,3,4,5,6\}$ congruent to $r$ modulo five. Start with four full cycles as above at $s=h=q-d-1\ge3$ and join the entire graph to a clique of $d$ new universal vertices. The result $J$ has order $5s+d\le5(q-1)$ and minimum degree at least five. The universal vertices have strictly larger degrees than the old ones even after one old edge is added. They can occur only at the end of an increasing path and can all be appended. The old maximum $s+1=q-d$ becomes $q$, and every insertion gives order $q+1$. The size of $J$ exceeds $8|J|/5$ by
\[
                    5sd+\binom d2-8d/5\le30q.
\]
For $q=8,9$ use instead zero to four copies of $K_q$ with total order congruent to $r$ modulo five. They again use at most $5(q-1)$ vertices and at most $16q$ edges.

In either case the remainder is $5h$ with $h\ge2(q-1)$. Use the cycle construction with $s=q-1$. The padding has at most $8r/5+30q$ edges. For $q=8,9$ all the blocks are ready, including the cliques. A raised clique vertex can end a path spanning its clique. For $q\ge10$ only $J$ might lack readiness. Every other block then has maximum degree at most five, and $J$ has minimum degree at least five. Thus every cross-edge has a ready endpoint of weakly smaller original degree.

## Combining the blocks

Take as many blocks of order $B$ as possible while leaving at least $15(q-1)$ vertices, then as many blocks of order $41u$ as possible with the same restriction. The remaining $r$ satisfies $15(q-1)\le r<15(q-1)+41(q-4)<56q$. Relative to $60/41$ per vertex, the padding costs an excess of at most
\[
                (8/5-60/41)r+30q<38q .
\]
At most $B+15(q-1)$ vertices lie outside the first kind of block. Since $B\ge316$ and $q\ge8$,
\[
 (60/41-\rho)(B+15(q-1))
     =\frac{305}{41}\left(1+\frac{15(q-1)}B\right)\le2q .
\]
This proves the claimed bound.
