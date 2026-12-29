# Small orders with three or more high peaks

Consider the order-eight case of [Žarko Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). A graph is finite and simple. An increasing path has distinct vertices and nondecreasing ambient degrees. Its order counts vertices. Saturation means there is no increasing path of order eight, but adding any missing edge creates one, with both endpoint degrees recomputed. A high vertex has degree at least four and a peak has no strictly higher neighbor. A four or five is a vertex of the indicated degree.

**Proposition.** If a saturated graph has order \(8\le n\le33\), size \(e\), maximum degree at least five and at least three high peaks, then
\[
                    3e-4n\ge11,\qquad 5e-7n\ge10 .
\]
In particular \(L=7e-10n\ge7\). Indeed \(L\le6\) would give \(7(5e-7n)=n+5L\le63\). Thus all twelve proposed cases with \(L=4,5,6\) are excluded, as are all smaller values. Throughout this range the bound implies at least one edge above \(\lceil1025n/718\rceil\). This is conditional on the stated maximum degree and peak count. It does not determine the unrestricted minimum or claim attainability.

The proof counts component orders and incidences. The finite part uses [many.py](many.py), with five numerical cases left to dispose of by hand. No graph isomorphism or saturation search is needed.

## Structural inputs

Write O for the [order-eight proof](../../PROOF.md) and F for its [finite extension](../PROOF.md). We use the following results of F, “Removing the readiness assumption” and “At least three high peaks”, including the low-degree results attributed there to [Akbar Davoodi, Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3). They apply without an order threshold in this case. The minimum degree is at least two, the lows (vertices of degree two) induce singletons and pairs, and each cubic has at least one high neighbor. Thus the cubics induce paths and cycles, including singletons. Below we give the local tests used in the count. The incidence method is related to [CUTOFF](../CUTOFF.md). The new step here is to bound and combine the two component lists at small orders.

Let \(g,s\) be maximum increasing orders ending and starting at a vertex respectively. An input of order \(i\) at a high vertex is an increasing path ending at a neighbor below degree four, before entering the vertex. Necessarily \(i+s\le7\) by concatenation.

A vertex missing a strictly higher peak is ready, meaning its label raise by one alone gives seven vertices ending there or eight somewhere. Indeed, insert its edge to that peak. The new edge could only come last, and otherwise the peak's raise can be undone since it enables no old step. Thus all lows and all cubics with at most two high neighbors are ready. Every four-peak is ready since it misses a maximum. Raising it enables no new step, so it ends a seven-path. Every such path contains all its four-neighbors by extension. For nonadjacent four-peaks one ends a seven-path avoiding the other, by inserting their edge, which must come last.

A ready cubic with a unique high neighbor needs that neighbor to be a four with \(g\ge6\). Its own original ending order is at most six by appending the neighbor. Its raise must enable entry from the high neighbor, after which it stops. A cubic with two high neighbors also needs at least one four, since otherwise its raise enables no step. These are the prefix tests of O (1).

A paired low similarly needs a cubic neighbor with six vertices ending there avoiding the low. The cubic path there must have at least four vertices since at most two lows can come first. Starting with the mate and this low, traversing the path and appending a high gives at most seven. Thus there are precisely four cubics, with another paired low at the opposite end, from a different pair to allow avoidance. These are the rows of O. Their cubic inputs in order are \(6,5,5,6\). Each row has two paired lows, and a single row is impossible since their mates belong to other rows. Every other low is isolated among lows and needs a cubic neighbor by readiness. Off rows a cubic path or cycle has at most six vertices by appending a high, and a six-path has no low entrance.

## Two counts

Let \(H,N,n_2\) count highs, cubics and lows. Put \(A=\sum_{d\ge4}(d-4)\) over high vertices, \(B,T\) the numbers of high and cubic induced edges, \(R\) the row count and \(J=\sum(h-1)\) over cubics with \(h\) high neighbors. Let \(E\) count high-low edges. Write \(K=3n-2e\) and \(m=3e-4n\). Then
\[
 n_2=H+A+K,\quad N=n-K-A-2H,\quad E=4H+A-2B-N-J.
\]
These follow by summing degrees minus three and then high degrees. Counting low incidences gives \(2n_2=2N-2T-J+E+2R\), hence
\[
                  m=(n-3K)/2=A+B+Q,\qquad Q=T-R+J .
\]
Each cubic component contributes a nonnegative amount to \(Q\), so \(m\ge1\). To violate either claimed inequality requires \(m\le10\) or \(5m-n=3(5e-7n)\le27\). In particular \(m\le12\).

Here is the cubic list. The last column lists weights for incidences of isolated lows. Each weight is one plus the order of its cubic component. A free end has no low.

| Component | Cost in \(Q\) | Cubics by high degree \(h=1,2,3\) | Weights |
|---|---:|---|---|
| singleton \(Z\) with two lows | 0 | 1,0,0 | 2,2 |
| singleton \(X\) with one low | 1 | 0,1,0 | 2 |
| singleton \(O\) without lows | 2 | 0,0,1 | none |
| row | 2 | 4,0,0 | none |
| cycle of order \(r=3,\dots,6\) | \(r\) | \(r,0,0\) | none |
| nonrow path \(P_r\) of order \(2\le r\le6\), \(j\) free ends | \(r-1+j\) | \(r-j,j,0\) | \(2-j\) copies of \(r+1\) |

Use \(j=0,1,2\), only 2 for \(r=6\), and print one star per free end. For singleton cubics the input orders are respectively 2, 2 and 1. On a cycle they are \(r\). With left and right low indicators \(l,d\) on a path, position \(i=0,\ldots,r-1\) gives \(\max(i+1+l,r-i+d)\), also if both ends touch the same low. Put \(G\) equal to the maximum of 1 and all cubic input orders. Write \(W\) for the multiset of weights and \(D_j\) for the number of cubics with \(h=j\).

### Pairing and top degrees

Suppose all high suffixes have order at most \(M\). Include weight 1 for each of the \(E\) direct high incidences in addition to \(W\). At each isolated low the two weights satisfy
\[
                            i+j+M\ge8 .
\]
Indeed on raising it, entry from a cubic side of weight \(i\) allows at most \(i\) predecessors, and continuation on the other side at most \(j-1\) cubics and \(M\) highs. An ending seven-path also suffices for the inequality. Hence pairing sorted extremes must meet the bound, since the smallest may always exchange partners to take the largest without spoiling a feasible pairing. Also at least \(E\) weights in \(W\) satisfy \(i+M\ge7\). The latter bound applies with a smaller suffix estimate for any subset of direct positions.

Let \(a\ge1\) vertices be above four (the tops), \(v=H-a\) be fours and \(c,b,f\) count top-top, top-four and four-four edges. Then \(c+b+f=B\) and \(b\le a(H-3)\) since every four incident with a top is a nonpeak. Put \(t=\min(a,c+1)\). By the cubic prefix tests and the direct bound,
\[
 0\le 4a+A-2c-b\le D_2+\min(a,3)D_3+
             \min(E,\#\{i\in W:i+t\ge7\}) .
\]
A high suffix has order at most \(M=\max(t,\min(v,f+1)+t\mathbf1_{b>0})\). If \(D_1>0\) we need \(G+\min(v,f+1)\ge6\) for its required four. These tests alone suffice for multiple tops in the finite check.

## One top

Assume \(a=1\). A **six-input** is counted per high incidence from a cubic with ending order six. Each four isolated among highs needs a six-input. Conversely every six-input from a cubic with \(h=1\) goes to such a four by the suffix bound. These give lower and upper capacity tests with four slots per such vertex.

If \(4+A-b>D_2+D_3\), the top touches a low \(x\). As in the direct-low insertion of [THREE_TOP](../THREE_TOP.md), readiness needs six predecessors through its cubic, so the path has the form \(x,c_1,\ldots,c_5,y\) with a low at both ends. The high \(U\) at \(c_5\) is an isolated four among highs. Insert \(xc_5\). Through \(x\) one can use at most four preceding cubics and then at most \(c_5,U\) or the top, too short. The only other new step is \(U,c_5\), ending the path. Thus \(U\) requires an original seven-path avoiding \(c_5\). Both six-inputs of this five-path use \(c_5\), so two six-inputs in the graph cannot suffice.

List the connected components induced by fours as triples \((q,u,z)\) of order, number of nonpeaks and number of edges. They sum to \((v,b,f)\). Write \(p=q-u\), \(w=4q-u-2z\) for the peak and lower-position counts. We require \(G+q\ge7\) if \(p>0\). A suffix from the component has length at most \(s_*=q+\mathbf1_{u>0}\).

* In a tree of order at least three every peak is a leaf. Its seven-path must include all its four-neighbors, impossible across distinct branches at its deletion. Thus \(u>0\), and when \(p>0\) we need \(G+u+\min(2,p)\ge7\). For \(p\ge2\), two nonadjacent peak leaves require \(G+q\ge8\) by avoidance. A high suffix starting at a nonpeak uses at most \(u+1\) vertices, since it may finish at a leaf peak or at the top. From a peak it uses at most \(u+2\). Use \(s_*=u+1+\mathbf1_{p>0}\).
* If \(z=q\), the unique cycle has pairwise adjacent peaks. Indeed a seven-path to a cycle peak must visit its two cycle neighbors before it and hence the whole cycle, so nonadjacent cycle peaks violate avoidance. Every peak off the cycle is a leaf and a cycle peak has no branch, again by deletion. If \(u\le1\) the cycle must therefore be a triangle. Only a cycle nonpeak could have a branch, at most one leaf since it already meets the top. Thus \(q\le4\) in this case.

Reapply the pairing tests with \(M=\max(1,\max s_*)\). Any component with \(G+q<6\) cannot receive a cubic with \(h=1\). For each \(i=1,\ldots,7\) sum \(w\) for such components with \(s_*\le i\) and add \(4+A-b\) for the top. This sum is at most
\[
              2D_2+3D_3+\min(E,\#\{j\in W:j+i\ge7\}).
\]

Finally, writing \(Z\) also for its multiplicity, at least \(4Z-|W|-E\) incidences are at lows between two \(Z\)'s. As in O's low charges, each such low needs a high at one of its two cubics with suffix order at least four, by raising the low. A unique qualifying high cannot be a peak. Inserting its edge to the low would make it terminal, and the new edge used last is too short. Any other first high in a continuation would already qualify before insertion, since raising a peak enables no old step.

Count two units per such low. Assign both to a qualifying nonpeak if available, otherwise one each to two qualifying peaks. A lower position thus receives at most four units at a nonpeak or two at a peak. In a tree of order at least three allow \(6p\) if \(u\ge2\) for the leaf peaks, and \(4(w-3p)\) if \(u\ge3\) for the nonpeaks, zero for each unmet threshold. Elsewhere allow \(4w\) if \(s_*\ge4\), zero otherwise. The sum must cover \(4Z-|W|-E\).

## Finite check and last five profiles

Run `python3 -IBO many.py`. The script takes all \(8\le n\le33,1\le m\le12\) with \(3\mid n+m\) violating a proposed bound, 90 pairs. For each \(0\le Q<m\) take every multiset of positive-cost cubic components totaling \(Q\), skipping lists with exactly one row. Take \(1\le A\le m-Q\), set \(B=m-Q-A\), and take all \(H\ge3\) for which \(N\) accommodates this list. Fill the remaining cubics by \(Z\). Loop over \(1\le a\le\min(A,H)\) and all feasible edge counts \(c,b,f\) using simplicity and the displayed bounds. For one top, list component triples in lexicographic order with \(q-1\le z\le\min(\binom q2,\lfloor(4q-u)/2\rfloor)\). Both multiset recursions permit repetitions. The script checks the entire output against the following five rows, all with a unique five and no other tops.

| \(n\) | \(Z\) | Other cubics | \(E\) | Components on fours |
|---:|---:|---|---:|---|
| 28 | 9 | two X | 0 | (6,3,5) |
| 33 | 11 | two X | 0 | (7,3,6) |
| 33 | 11 | two X | 0 | (1,1,0), (6,3,5) |
| 33 | 9 | P5, X | 1 | two (1,0,0), (1,1,0), (3,3,2) |
| 33 | 10 | P5* | 1 | two (1,0,0), (1,1,0), (3,3,2) |

In the first two rows both \(X\)'s must touch the five since it has only three four-neighbors. Each then needs \(g\ge6\) at its other high neighbor, a four. Indeed after raising the cubic, it needs entry from that four and can append at most the five. Thus every lower contact at a four requires \(g\ge6\). The three nonpeaks form a path since all peaks are leaves. A peak leaf attached at the center would have at most four fours on a path ending there, too few since \(G=2\). Thus the center meets only the five and the two other nonpeaks among highs, so it has a lower contact. But at most three fours can occur on a path ending at the center, giving \(g\le2+3=5\), a contradiction. In the third row the isolated nonpeak four has \(g\le3\), so its three lower positions must all be filled by the two \(X\)'s, impossible.

In each remaining row the tree on three nonpeaks is a path \(a,d,b\). Only \(a,b\) can start four-vertex high suffixes. The required count of incidences at lows between two \(Z\)'s is at least 14 in the fourth row and 18 in the fifth. Each endpoint has only two lower positions, covering at most eight units. This excludes the fifth row and forces both endpoints in the fourth to touch \(Z\), hence have \(g\ge6\). Yet the only inputs of order at least three are from the five-path, with orders \(6,5,4,5,6\). At \(a,b\) the suffix bound allows at most three, so all inputs there have order at most two. At \(d\) it allows at most four, giving \(g(d)\le5\) also accounting for paths from either endpoint. Thus \(d\) cannot receive even the four-input, which comes from a cubic with a unique high neighbor. All inputs throughout the tree now have order at most two, making \(g(a),g(b)\le5\). This finishes the proof.
