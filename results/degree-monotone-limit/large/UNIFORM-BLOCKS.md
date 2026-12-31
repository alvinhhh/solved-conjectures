# Blocks with arbitrary lower neighbors

Use the prices and structural inputs of [the uniform accounts](UNIFORM.md). Consider a connected component \(F_4\) of the fours containing a cycle. Its blocks here mean maximal 2-connected subgraphs with at least three vertices. We will settle these components with strict slack, with just one reduction to the tree argument.

A peak has no exterior edges at its block, by non-cutness. A nonpeak has at most three neighbors among the fours. Consequently two blocks cannot share a vertex. A simple path cannot leave a block and reenter it, since an external path between distinct block vertices would enlarge the block. A peak internal to a block must therefore have all its block neighbors on the final block segment of each witness.

## Exterior trees

Call the weight after all lower bills, including receipts from higher neighbors, the balance. The components outside all blocks are trees. Each has some number \(f\ge1\) of edges to blocks. No two go to the same block, since that would create another path between block vertices or a cycle touching the block. At each exterior tree count the \(f\) edges in the degrees. A peak there can only be a leaf. Write \(p,r\) for the numbers of peak and nonpeak leaves, and \(b\) for the number of degree-two vertices. The number of degree-three vertices is \(p+r+f-2\). Using \(F=W-61z\) for a peak leaf and bounding every lower cost by \(U\) at a nonpeak gives the following lower bound on the total balance:
\[
             (f-2)W+61zp+(W-U)(2r+b).                       \tag{1}
\]
Here and below internal vertices have degree two or three among the fours. Each nonpeak has one or more strictly higher neighbors. Since \(W-U\ge7.6\), a tree meeting at least two blocks has positive balance. For \(f=1\) the tree needs strictly less than \(W\). Place this expense at the adjoining block vertex. It must be a nonpeak of block degree two with no lower slot. A bridge directly joining two blocks needs no payment.

Hereafter take degrees **in a block** unless stated otherwise. At a degree-two nonpeak \(w\), there is thus a strictly positive available balance. Write \(l(w)\) for the greatest number of vertices preceding \(w\) on a path that enters this block at \(w\), allowing zero predecessors. We need two refinements:

* If \(l(w)\le2\), at least \(W-U\) is available. This holds for a lower slot or two higher neighbors or a bridge not requiring payment. In the case of an exterior tree with \(f=1\), every vertex in that tree has distance at most two to \(w\), and any at distance two has no lower input. Such vertices are nonpeaks with no costs. The first vertex after \(w\) has only lower inputs of prefix order one, each costing at most 12.2. Its deficit is at most \(\max(3(12.2)-A,2(12.2)-W,0)<U\).
* If \(l(w)\le1\), more than \(13\) is available. An input of order one costs at most 12.2. A payable exterior tree can only consist of a single nonpeak with no lower input.

## Degrees two and three

We adapt the [block argument with fixed inputs](CYCLES.md) to the case in which a path can enter through a lower neighbor of arbitrary prefix order. Call a degree-two peak **charged** if its balance is negative. It needs at most \(S=13-41z\). At a charged peak \(x\) each lower input has prefix order at most three. Indeed one of order at least four costs at most 7.9 and forces \(s(x)\le q-4\), making the other cost at most \(B\), with \(7.9+B<A\).

Two peaks with a common degree-two neighbor must be adjacent. Otherwise a witness ending at one and avoiding the other must enter the block at that common neighbor and go directly to the endpoint, missing another required neighbor. Thus if a degree-two neighbor of a peak is not penultimate on a witness, its other neighbor is a peak by rotation and is adjacent to the endpoint.

First suppose that the block is a cycle. If it contains a peak, its witness uses the full cycle, since both neighbors are needed. Rotation at the first cycle vertex makes both neighbors of that vertex peaks, hence adjacent. This forces a triangle with at least two peaks. If all three are peaks the block is the whole component. Each witness must start its four segment at a different vertex from its endpoint, via an input of prefix order \(q-3\). Thus there are at least two such inputs, and every bill is at most \(B\) since \(s=3\). The total is at most \(4B+2(7.9)<3A\). With just two peaks we set aside the triangle for the final reduction.

Assume now that the block is not a cycle. Each vertex has degree two, three or four. Call the latter two types branch vertices. A triangle cannot have two degree-two vertices, since its remaining vertex would separate them from the rest of the block. Consequently each degree-two peak has at least one branch neighbor, by considering the nonpenultimate neighbor in a witness to the peak.

A degree-three peak touches at most one charged peak. Here are details, since the bound on the lower inputs matters. In a witness to a branch peak \(v\), any neighboring degree-two peak \(x\) not penultimate must start the block segment, thus start the fours, and its other neighbor \(u\) must be a peak adjacent to \(v\). So a branch peak has at most two degree-two peak neighbors, at most one of them without a peak on its other side.
If \(v\) has degree three with a second charged neighbor \(y\), take a witness starting its fours at the charged \(x\), passing next through \(u\), and ending via \(y\). Here \(u\) is a branch vertex by the triangle restriction. A path can start \(v,x,u\) and continue to a third neighbor of \(u\), so every lower input at \(v\) has order at most \(q-4\). Suppose \(u,y\) are nonadjacent. A witness to \(y\) avoiding \(u\) requires \(v\) penultimately, with only \(x\) possible before it in the fours. A witness to \(u\) avoiding \(y\) requires both \(x,v\), connected to the rest only via \(u\), as its last two vertices in either order before \(u\). Both paths are too short by the lower bounds on required length and the input caps just proved. If \(u,y\) are adjacent instead, the original four segment is just \(x,u,y,v\), again too short.

## A charge with only one branch neighbor

Let \(x\) be charged, with just one branch neighbor \(v\), the other neighbor \(w\) of degree two. On every witness to \(x\), it is \(w\) that is penultimate, since rotation at \(w\) would force a triangle with two vertices of degree two. A degree-three nonpeak \(v\) can see at most one such \(x\). In fact two would be nonadjacent by the triangle restriction. A witness to one avoiding the other must use \(v\) nonpenultimately. The only way to do so would be to start the fours at \(v\) since it has just one available exit apart from the endpoint. But \(v\) has three neighbors in this block and one higher neighbor, with no lower or exterior entrance. Starting there would allow prepending the avoided peak.

If \(v\) is a nonpeak or has degree four, let it pay the full charge. We check the combined costs below. In the remaining case \(v\) is a peak of degree three. Then \(w\) is a nonpeak, since otherwise \(v,w\) would be adjacent. Let \(t\) be the prefix order at the single lower input to \(v\). If \(t\ge4\), its available balance \(A-7.9>S\) suffices.
For \(t\le3\) we claim \(l(w)<t\). Suppose \(l(w)\ge t\). On a witness to \(x\), if the first four is \(v\), replace the path by the external entrance to \(w\) with \(l(w)\) predecessors, reverse the four segment from \(w\) back to \(v\), and append \(x\). The new order is at least \(q\). Equality already contradicts the **forced penultimate** \(w\), and a larger order is forbidden. This strengthens [the path replacement at order eleven](ELEVEN.md). In particular an exterior entrance of exactly \(t\) predecessors suffices.

It follows that both other neighbors of \(v\) in the block flank \(v\) on every witness to \(x\). Let \(b\) be the successor of \(v\) on one such witness, a peak by rotation. Since \(x,b\) are nonadjacent, there must be a witness to \(b\) avoiding \(x\). It contains \(v\). If \(v\) is penultimate, replace \(b\) at the end by \(x\), contradicting the forced penultimate. Otherwise \(v\) must start the fours since only one edge is available besides those to \(x,b\). The remaining segment cannot use \(w\), which has just one available edge in the block. Prefix this four segment by the external entrance to \(w\), then \(w,x\), giving more than \(q\) vertices. This proves the claim.

For \(t\le2\) the balance at \(w\) is therefore greater than 13. For \(t=3\) the combined available balances are at least \(W-U+A-E>13\). Use these to pay the charge, taking at most the available amount from \(v\) and then any remainder from \(w\). There is no double demand because \(v\) has at most one charged neighbor, and two peaks touching \(w\) would have to be adjacent, forming the forbidden triangle.

## A charge between two branch vertices

Use halves if both sides are nonpeaks or have degree four. With just one side a degree-three peak, charge that side up to \(A-C\), and the other at most \(S-(A-C)<8.5\) (or zero if the former suffices).

If both sides \(v,u\) are degree-three peaks they are adjacent. Pool all three peaks \(v,x,u\). A shortfall is at most
\[
                    4C-3A=4-83z.
\]
If positive, **all four lower inputs are \(Z\)'s**. Otherwise the total is at most \(3C+12.2<3A\). Let \(b,c\) be the other neighbors of \(v,u\), respectively, in the block. If \(b=c\), these four vertices form a diamond, the whole block by 2-connectivity. The common neighbor must be a nonpeak, since with four peaks the whole component has four fours and \(b\) must have a witness starting at another of these fours or having only itself among the fours. The first option has at most six vertices and the second misses required neighbors. Set this diamond aside for the final reduction.

Suppose \(b\ne c\). Then \(b\) is a nonpeak. If it were a peak, it would be nonadjacent to \(u\). A witness to \(u\) avoiding \(b\) would require both \(v,x\), accessible only through \(u\) from the rest. A witness to \(b\) avoiding \(u\) would require \(v\), accessible only through \(x\) or from below before \(b\). Neither can reach order \(q\) since the lower inputs at \(v,x\) all have order two.

In fact \(b\) has degree three. If it had degree two, consider a witness to \(v\). If \(b\) is not penultimate, its other neighbor must be a peak adjacent to \(v\), necessarily \(u\) since \(x\) is already full. That would give \(b=c\). If \(b\) is penultimate, the four segment must start at \(x\), continuing to \(u\). It has \(q-2\) vertices since it has at most two predecessors and we can start this segment with two. Close the segment by the edge \(v,x\). Start at \(v\) after a low and its support \(Z\), go to \(x\) and follow the segment through \(b\), ending there. This has order \(q\) at a nonpeak, impossible. By symmetry \(c\) too is a degree-three nonpeak. Pay the shortfall from \(b\). All these triangles are disjoint on their peaks by the one-charge property.
### Combined payments

A degree-three nonpeak can make at most one payment up to \(S<13\). Every other edge costs at most 8.5, including possible triangle payments on their own distinct incidences. Thus \(13+2(8.5)<W\) gives strict slack. A degree-four peak pays for at most two charged neighbors and, if two, at least one has two branch neighbors. Indeed, in a witness to this payer only one neighbor can be penultimate. Each other degree-two peak neighbor must start the block segment and have a peak on its other side adjacent to the payer. That other peak is a branch vertex by the triangle restriction. Thus \(13+8.5<A\) suffices. These vertices receive no exterior tree costs. The degree-three peaks used individually have at most one charge each. A degree-two nonpeak used with such a peak has strict slack jointly with it. Every other degree-two nonpeak retains strictly positive balance after its exterior tree cost.

There is strict slack in each block treated so far. Indeed if it contains no nonpeak or degree-four peak, it must be the whole component. In a noncycle block of that form, every charged peak lies in a pooled triangle, with every such triangle having strictly positive balance. For even zero balance would force four \(Z\)'s by the strict inequality above, and the same argument would force a nonpeak. All remaining branch peaks have strict slack.

## Terminal triangles and diamonds

The only deferred blocks are a triangle with two peaks and one nonpeak, and a diamond with three peaks and a degree-two nonpeak that could have a shortfall. Write \(w\) for the nonpeak. If there is an exterior edge at \(w\), the entire block, before paying for any exterior tree, has balance at least
\[
                          W-2S>4.5.
\]
This follows from the two degree-two peaks in a triangle, and \(4C-3A<2S\) in a diamond.
Without an exterior edge the component has at most four fours. A peak witness starts its fours after at least \(q-4\) lower vertices. Follow that lower prefix instead to the same first four and on by a simple path in the block to \(w\). This leaves at most three vertices strictly above four on any continuation there. Every vertex in the block therefore has \(s\le7\le q-4\), so all lower bills are at most \(B\). The nonpeak retains at least \(W-B>2(2B-A)\), settling even the triangle with strict slack.

With an exterior edge at \(w\) and another block in the component there is no exterior tree expense here. The edge must lead to the rest of the blocks, directly or through a tree with \(f\ge2\). Thus the displayed positive balance suffices.

Finally suppose one such terminal block is the only block, with an exterior edge at \(w\). Delete the vertices of that block other than \(w\). In the resulting tree regard \(w\) as a special leaf of balance greater than 4.5. Its entrance order is the maximum number of vertices preceding \(w\) along a path entering from its block, including any lower prefix. Every path from that side to any other tree vertex crosses \(w\). All other leaves and vertices retain their original balances and path constraints. This is the sole special leaf allowed in [the tree estimate](UNIFORM-TREES.md).
