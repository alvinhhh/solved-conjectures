# A single triangle among the degree-four vertices

Let a finite simple graph contain no simple path of eight vertices with nondecreasing degrees, but acquire one after inserting any missing edge and recomputing both endpoint degrees. Assume its maximum degree is four and its degree-four vertices induce one triangle and any number of isolated vertices.

**Claim.** At every order \(n\), its size \(e\) satisfies
\[
                         7e-10n\ge7.
\]
In particular neither \((n,e)=(40,58)\) nor \((47,68)\) is possible. Both have \(7e-10n=6\). This is a lower bound only for the stated high subgraph.

The problem is [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). We use the low-degree reductions, insertion tests and weights of [the degree-four gap argument](../FOUR.md) and [the finite argument](../PROOF.md), which credit [Akbar Davoodi, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3) for the low-degree facts. We include the reductions below. The extra restrictions here come from applying avoidance at all three triangle vertices and counting the distinct cubic components supplying their paths.

## Insertions and rows

Write \(g(v)\) for the maximum order of a nondecreasing path ending at \(v\). A peak has no higher neighbor. Raising its degree by one enables no new direction on an old edge. Inserting an edge between nonadjacent equal-degree peaks therefore forces an original seven-vertex path ending at one and avoiding the other. Indeed the new edge must be last. Also, every seven-vertex path ending at a peak contains all its equal neighbors by extension.

A vertex missing a strictly higher peak is **ready**. Raising its label alone by one, keeping the old edges, gives a seven-vertex path ending there or an eight-vertex path somewhere. To see this, insert its edge to that peak. If used, the edge is last and deleting the peak suffices. Otherwise the peak's raise can be undone.

Call degree-four vertices highs and degree-two vertices lows. As proved in the appendix, all degrees are at least two, the lows induce pairs and singletons, and every cubic has a high neighbor. Hence cubics induce paths, singletons and cycles. All lows are ready since there are at least three highs.

A paired low must have a cubic neighbor. A high as its other neighbor would enable no incoming step on raising it except from its mate, which can supply just one vertex. With a cubic neighbor the only new step is from that cubic and stops at the raised low. Thus six vertices must end at the cubic avoiding this low. Its cubic path has at least four vertices, as at most two lows can precede them. Starting with the mate and low, traversing the path and appending a high gives at most seven vertices. Consequently the path has order four, and the six vertices require a paired low of a different pair at the opposite end.

Call such paths **rows**. Their ends have \(g=6\), their interiors \(g=5\), and each cubic has a unique high neighbor. None can meet the high triangle, since at any triangle vertex a lower neighbor must have \(g\le4\) by appending all three highs. Call a lower neighbor \(v\) of a high a **four-input** if \(g(v)=4\).

We need two avoidance tests.

1. Let \(u,b,w\) be the three triangle vertices in any order. If a cubic \(v\) has \(u\) as its unique high neighbor, then **\(w\) has a four-input with a witnessing path avoiding \(v\)**. Insert \(vb\). Now \(b\) is terminal. Without entering \(v\) from \(u\), we have at most the original \(g(v)\le4\) vertices through \(v\), then \(b\) alone or at most three highs via \(u\). Thus at least six vertices end at \(u\) avoiding \(v,b\). Only \(w,u\) can be the high part and at most four lower vertices can precede it. Equality forces the claimed input.
2. A high \(u\) touching a row end \(d\) has a seven-vertex path ending there avoiding \(d\). Write the row with its low ends as \(x,a,b,c,d,y\) and insert \(xd\). The new labels of \(x,d\) are three and four. Before \(x\) one can use at most its mate or three cubics \(c,b,a\), and after \(x,d\) at most \(u\). The new step \(a,x\) without the new edge stops at \(x\). The remaining new step is \(u,d\), which stops at \(d\). Its seven-vertex prefix works with the original degrees, since using \(a,x\) could not lead to \(u\).

## The triangle costs at least nine

Give each vertex weight \(7d-20\), totaling \(2L=2(7e-10n)\). Each high sends two to each lower neighbor, leaving twelve in total on the triangle and zero elsewhere among highs. Each paired low takes six from its cubic. For each isolated low (isolated among lows), take three from each neighbor, recording a debt of one for each direct high incidence which has supplied only two. A cubic with \(h,i,p\) high, isolated low and paired low neighbors has balance
\[
                        1+2h-3i-6p.
\]
Rows balance in total. A singleton with two lows, called \(Z\), needs \(3/2\) per low. A cubic pair with one low per end, called \(Y\), balances. Call all other nonrow cubic components ordinary. An ordinary singleton with one or zero lows has two or seven units, respectively. A path of order \(m\ge2\) has \(3(m-2)\) plus five per end without a low. A cycle has \(3m\). At each low incidence an ordinary component pays any debt on the opposite side, at most \(3/2\) per incidence. All ordinary remainders are nonnegative.

A low between two highs cannot be ready. Nor can one between a direct high and \(Z\) or \(Y\), or between two \(Z\)'s. After raising the low, a new path must enter it from a cubic. A \(Z\) gives at most two predecessors, a \(Y\) at most three, and there are at most three highs at the end. Thus these cases give at most seven vertices overall and at most four ending at the low.

The only debts left are \(3/2\) for each low \(x\) between \(z\in Z\) and \(y\) in a pair \(yy'\) of type \(Y\). Both the high of \(z\) and the high of \(y'\) must lie on the triangle, and they are distinct. Indeed after raising \(x\), either direction needs five vertices before the first high, followed by all three triangle vertices. The only possible first highs are those of \(z\) and \(y'\), since leaving the pair immediately at \(y\) gives at most four vertices before the highs. If just one distinct first high is available, insert its edge to \(x\). The new edge is too short since at most four vertices end at \(x\), and entering that high first now ends the path. Any other successful first high would also have worked before raising the high. This contradicts saturation.

Let \(c\) count these lows. When \(c>0\), test 1 at the two distinct triangle vertices just identified forces a four-input at **each** triangle vertex. Of the six lower positions on the triangle, at least three are therefore unavailable for \(Z,Y\). The \(c\) lows need \(c\) distinct partner positions \(y'\) and at least \(\lceil c/2\rceil\) distinct positions \(z\). Thus \(c\le2\). Paying these debts from the triangle leaves at least nine there. With \(B\) the total ordinary remainder,
\[
                        2L=12-\tfrac32c+B,\qquad B\ge0.
\]

## Counting positions outside rows

Suppose \(2L\le12\), so \(B\le3\). This excludes cycles, singletons without lows, paths with a free end (at least \(5-3/2\) left), and nonrow paths of order at least five (at least \(9-3\) left). Here a free end means an end without a low. The remaining ordinary components are singletons with one low and paths \(P_3,P_4\) of three or four cubics with a low at each end. Let their respective counts be \(a,t,p\). Write \(z\) for the number of \(Z\) vertices, \(y\) for the number of \(Y\) pairs, and \(E\) for the number of direct high-low edges.

Even when \(c=0\), all three triangle vertices have four-inputs. Indeed then \(B=0\). Each ordinary singleton retains at least \(1/2\), and any direct high incidence must be opposite an ordinary component, saving at least \(1/2\) from the allowance of \(3/2\). Hence \(a=E=0\). All six triangle positions now meet cubics with a unique high neighbor, and test 1 applies.

Only \(P_3\) ends and \(P_4\) interiors can supply four-inputs on the triangle. In particular \(P_4\) ends have \(g=5\) by entering at the opposite low. Each supplying component offers at most two positions, and **every** four-vertex prefix to either position includes both possible suppliers in that component. For \(P_3\) it traverses the whole path. For \(P_4\) it must reach the interior from the farther end with a preceding low.

At least three supplying components are necessary. Otherwise at most four positions supply the three triangle vertices, so one triangle vertex has a single four-input. Its component cannot supply either other vertex, since test 1 at that other supplier would require the single input to avoid it. Thus both other vertices rely solely on the second component, which fails the same test. We obtain
\[
                                  t+p\ge3.
\]

Let \(A\) count highs isolated among highs and \(R\) count rows. Only row ends supply six lower vertices, so at most one of these \(A\) highs can lack a row end by the equal-peak insertion test. By test 2 each high with a row end needs at least two. Hence \(2R\ge2(A-1)\), also valid for \(A=0\). The number \(M\) of high-to-lower edges outside rows satisfies
\[
           M=4A+6-4R\le10,\qquad M=3t+4p+2a+z+2y+E .
\]
On the other hand, before paying any ordinary-component debts,
\[
           2L=12+3t+6p+2a-3z-E\le12.
\]
Eliminating \(z\) gives
\[
             M\ge4t+6p+\tfrac83a+2y+\tfrac23E\ge12,
\]
a contradiction. Since \(L\) is integral this proves the claim.

The optional command `python3 -IBO one_triangle.py` checks the two input sizes, the short path prefixes with shared or distinct low ends, the cross-payment bound, supplier assignments for up to three components and the final minimum of twelve. The structural arguments above do not depend on enumeration.

## Appendix. Low degrees and cubic peaks

We give the low-degree reduction from [the degree-four argument](../FOUR.md), “Details of the low-degree reduction”, and [the finite argument](../PROOF.md), “Removing the readiness assumption”, in this setting. Every vertex of degree below three misses a high, so it is ready. This excludes isolated vertices. A cycle of lows is a whole component of order at most seven. An internal missing edge cannot create eight there, and a triangle is too short for readiness. An interior vertex of a path of lows is a peak, so readiness requires an original seven-vertex path ending there. It must contain both low neighbors, impossible on this path since no vertex of higher degree can intervene. A leaf can gain a new incoming step only from a low, after which the path stops, with at most two lows and one leaf preceding it. Hence there are no leaves.

Any cubic peak \(v\) misses every high and must have \(g(v)=7\). A cubic neighbor of \(v\) cannot have just one cubic neighbor, since it would have to be penultimate on the path to \(v\), with at most two lows before it. Suppose a cubic nonpeak neighbors \(v\). Follow it through cubic nonpeaks having two cubic neighbors. Each has a high neighbor and no low neighbor. Reading a seven-vertex path to \(v\) backwards, that first neighbor is forced, then the rest of this chain. The path cannot start in forward order at such a nonpeak, since reversing the resulting all-cubic seven-vertex path and appending a high gives eight. In particular the chain cannot return to \(v\). If it reaches another peak \(w\), paths of order seven ending at either peak must contain the other by the same argument. The equal-peak avoidance test forces adjacency. Replace the portion from \(w\) to \(v\) by \(w,v\), then the internal chain from \(v\) back towards \(w\), then a high at its last internal vertex. This gives eight.

The chain must therefore reach a cubic nonpeak \(z\) with just one cubic neighbor, preceded in forward order only by lows. All cubic neighbors of \(v\) must occur on this path, so the cubic component is the path from \(v\) to \(z\). Starting at a low of \(v\), traversing this path and adding a high at \(z\) bounds its cubic order by five. To reach seven at \(v\) requires five cubics and a paired low \(x\) at \(z\). Insert \(xv\). Now \(v\) is terminal. The only new step besides the new edge is \(z,x\), after which only \(v\) can follow. Reaching \(x\) from its mate is too short. Thus six vertices must end at \(z\) avoiding \(x,v\), impossible with just four cubics and no low entrance.

A component consisting of cubic peaks has minimum internal degree two, by the penultimate observation and the impossibility of seven at a singleton. If \(v\) has two cubic neighbors \(a,b\), they must be adjacent. Otherwise a seven-vertex path to one avoiding the other would have to use \(v\) penultimately with only lows before it. Both \(a,b\) have third cubic neighbors, since if one had only the two triangle neighbors, a seven-vertex path to the other would be trapped at the cubic level in the triangle by having to include both.

Denote those third neighbors by \(a',b'\). If they coincide, test the missing edge \(va'\). Avoiding \(a'\) confines a path to \(v\) to the triangle at the cubic level. Avoiding \(v\) forces a path to \(a'\) to include \(a,b\), which then attach outside their pair at the cubic level only to \(a'\). If distinct, test \(ab'\). Reaching \(a\) while avoiding \(b'\) requires \(v,b\), attached outside their pair only to \(a\) among the available cubics. Reaching \(b'\) while avoiding \(a\) requires \(b\), approachable among cubics only via \(v\), which has no further available cubic neighbor. In every case there are at most three cubics and two lows.

Finally a component of cubic peaks all of internal degree three is a whole cubic component. Its longest path has order seven by readiness. It has more vertices by saturation at an internal missing edge, since a complete cubic component has order four. The ends of the path have no outside neighbors and are nonadjacent, since otherwise the cycle could be extended into a longer path by connectivity. Their four additional edges use four distinct internal free incidences. The last free incidence must lead outside and gives the only crossing edge. Take four vertices along the path from its internal attachment in a longer direction. Starting at its outside attachment, take four distinct outside vertices greedily, possible since the first has two outside neighbors and each subsequent vertex has three with at most two previously visited when another is needed. Joining gives eight. This excludes all cubic peaks.
