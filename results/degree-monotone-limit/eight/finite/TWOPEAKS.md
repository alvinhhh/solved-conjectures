# A bound for one or two high peaks

**Theorem.** Let a finite simple graph on \(n\) vertices with \(e\) edges have no simple path of order eight with nondecreasing degrees, and acquire one on adding any missing edge, recomputing the two degrees. If the maximum degree is at least four and at most two vertices of degree at least four have no strictly higher neighbor, then
\[
                              2e\ge 3n-3.
\]
In particular this excludes 49 edges at order 34 and 58 edges at order 40 within the stated class. The [ten-cycle construction](TEN.md) with more than two high peaks does attain 58 at order 40.

For [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12) we adapt the [cutoff count](CUTOFF.md). We use all cubic vertices with one high neighbor to locate the high vertices that require six-vertex prefixes. This reserves low incidences and limits paths in the high subgraph.

## Local reductions

Paths below are simple, nondecreasing, and measured in vertices. A low has degree two, a cubic degree three, and a high vertex degree at least four. A peak has no strictly higher neighbor. A terminal vertex has no equal or higher neighbor. A vertex is ready if raising only its label by one gives a path of order seven ending there or a path of order eight anywhere on the old graph.

A vertex missing a strictly higher peak is ready. Insert that edge. The raised peak can appear only last. If the edge is used, delete the peak, and otherwise undo its raise. In the latter case its predecessor, if any, is an old neighbor of unchanged degree. In particular every peak below the maximum ends an original seven-path, since raising a peak enables no new directed step. Such a path must include every equal neighbor of the endpoint by extension. Also, for nonadjacent peaks of equal degree, one ends an original seven-path avoiding the other. Inserting their edge enables no old step, and the edge must occur last.

We recall the low-degree facts credited in the [finite argument](PROOF.md) to Akbar Davoodi, *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1–2.2. Here they follow directly. An isolated vertex would have to be ready. A low with two low neighbors needs a seven-path ending there containing both neighbors. In the graph induced by degrees at most two this requires a cycle, a whole component of order seven since eight is forbidden. Adding a chord cannot work. Thus lows induce isolated vertices and pairs. A leaf with neighbor of degree at most two misses a maximum and cannot be ready, since after its raise a path ending there could use at most two other lows and an initial leaf, and a new step into it stops there. With a higher neighbor its raise adds no step. Hence a leaf must touch every high peak and in particular a maximum. Two leaves would share that unique maximum, which is terminal, and insertion between them would fail.

For completeness we give the cubic reduction from [Structure below degree four](../PROOF.md) with the readiness hypotheses above. Discard any whole cubic components of the graph. This preserves saturation on the remaining vertices, the high vertices and \(2e-3n\). Use \(n,e\) for the remaining counts. In the induced cubic graph \(C\), a cubic peak must have a seven-path ending there. It cannot have a neighbor of degree one in \(C\), since that neighbor must then be penultimate with at most two lower predecessors.

Suppose a cubic peak \(v\) touches a cubic nonpeak. This neighbor has two cubic neighbors and one high neighbor. A seven-path to \(v\) must contain it, cannot start there (reverse the all-cubic path and append the high neighbor), and hence uses it penultimately. Tracing backwards forces a chain through all successive cubic nonpeaks with two cubic neighbors, until a different type occurs. A return to \(v\) is impossible by simplicity. If the other end is a peak \(u\), the same reasoning applies from that end, so each peak requires the other on every seven-path to it. They must be adjacent by the equal-peak test. Replace the final segment \(u,f_1,\ldots,f_j,v\) by \(u,v,f_j,\ldots,f_1\) and append the high neighbor of \(f_1\), a contradiction.

Otherwise the chain ends at a nonpeak \(y\) with one cubic neighbor. Only lows can precede it, so the requirement to include all cubic neighbors of \(v\) makes the component a path from \(v\) to \(y\). Starting at a low of \(v\) and appending a high neighbor of \(y\) bounds its order by five. The seven-path to \(v\) forces exactly five and a paired low \(x\) at \(y\). Insert \(xv\). A new step on an old edge can only be \(y,x\), after which only \(v\) can follow. Using the new edge also requires this step to have enough predecessors at \(x\). Thus a prefix of at least six through \(y\) must avoid \(x,v\), impossible with at most four cubics and no low entry at the other remaining end.

Consequently a component containing a cubic peak consists of peaks. Each has at least two cubic neighbors by the degree-one exclusion and the seven-path requirement. If \(v\) has just two, \(a,b\), they are adjacent, since otherwise a seven-path to one avoiding the other needs \(v\) penultimate with at most two lower predecessors. Both have third cubic neighbors \(a',b'\). Indeed if \(a\) lacked one, a seven-path to \(b\) must include \(v,a\), which attach to the rest at the cubic level only through \(b\), giving order at most five. Similarly for \(b\). When \(a'=b'\), apply the equal-peak test to \(v,a'\). Avoiding \(a'\) traps a path to \(v\) in the triangle at the cubic level, and avoiding \(v\) forces both \(a,b\) immediately before \(a'\) in some order. When \(a'\ne b'\), apply the test to \(a,b'\). Avoiding \(b'\) forces \(v,b\) just before \(a\), while avoiding \(a\) forces \(b\) before \(b'\) with only \(v\) available earlier at the cubic level. All give order at most five. Thus such a component would be whole cubic, already discarded.

Every cubic therefore has a high neighbor. A paired low touching a cubic misses a maximum. On its raise the only new step comes from that cubic and stops. Its old ending paths use at most its mate before it, so six vertices must be supplied through the cubic avoiding that low. This forces a cubic path of at least four vertices with that cubic at an end, as at most two lows can precede them. Starting with the pair and appending a high vertex gives at most four cubics. Thus there are exactly four, with a paired input also at the other end. Call this a row. Each end supplies six vertices and has only terminal high neighbors by extension.

## Counts

Let \(P,H,N,\ell\) count high peaks, highs, cubics and leaves. Let \(I,p\) count isolated and paired lows, and \(b\) paired lows with a high neighbor. There are \(r=(p-b)/2\) rows. Each low counted by \(b\) is unready, since its raise adds no step and its mate supplies at most one predecessor. Hence if any such low exists it touches every high peak, so there is just one high peak. Two nonadjacent such lows fail insertion, since only a mate can precede the raised pair and only the terminal peak can follow them. Thus \(b\le2\). Insertion between a leaf and such a low also fails, since the only new step gives at most the former leaf, the raised low and the common terminal peak. Therefore \(3\ell+b\le3\), and \(\ell=b=0\) for \(P=2\).

Suppose \(2e-3n\le-4\). Write \(B,T,D,E\) for high-high, cubic-cubic, cubic-high and high-low edge counts. At each high nonpeak choose one edge going strictly up. Put
\[
 R=B-H+P,\qquad J=D-N,\qquad A=\sum_{v\text{ high}}(d(v)-4).
\]
Here \(R\) counts unchosen high edges. Eliminating \(I\) between \(2I+p=3N-2T-D+E\) and \(2e-3n=2B+D+E-3H-I-p-\ell\) gives
\[
 X:=2(2e-3n)+6P+3\ell+b
 =4R+2T+3J-2r+E+\ell-2(H-P).
 \tag{1}
\]
Thus \(X\le1\) for \(P=1\), and \(X\le4\) for \(P=2\).

Write \(Z\) for singleton cubic components with just one high neighbor and \(z=|Z|\). Each has two isolated low neighbors. Other singletons consume at least one unit of \(J\) each. Every nonsingleton component has at most twice as many vertices as edges, saving two per row. Hence \(N\le z+J+2T-2r\). Counting high degrees and using (1) gives
\[
 4P+2(H-P)+A-2R=D+E+\ell=N+J+E+\ell
 \le z+X+2(H-P)-4R-J,
\]
so
\[
                     z\ge4P-X+A+2R+J\ge3.                 \tag{2}
\]

## Reserving incidences

Let \(W\) consist of high nonpeaks touching **any** cubic with exactly one high neighbor. Let \(U\) be the other high nonpeaks. For \(v\in W\), the witnessing cubic misses a maximum, so is ready. It has no original seven-path ending there, since \(v\) could be appended. Its raise enables only a step from \(v\), after which it stops. Hence \(d(v)=4\) and a six-path ends at \(v\). Every strictly higher neighbor of \(v\) is terminal, since otherwise two steps could be appended with labels above the prefix.

At each member of \(W\) mark the final incidence of one such six-path at cost two. It comes from an equal high neighbor or a cubic supplying at least five vertices. At \(U\) mark every incidence outside the chosen edges at cost one. Let \(k\) count choices from \(U\) to peaks and put
\[
               s=k+\sum_{v\in U}(d(v)-4).
\]
No chosen edge enters \(W\), and all choices from \(W\) lead to peaks. Thus \(|U|-k\) choices enter \(U\), and its marks cost \(2|U|+s\). In particular \(s\ge1\) if \(U\) is nonempty, by following choices.

Each unchosen high edge has allowance two at each end. A high-low edge or leaf edge has one unit. A cubic component has allowance \(c\) equal to its share of \(2T+3J-2r\). Let \(M\) denote the charge from both sets at this component and \(L\) the number of its incidences with isolated lows, except that \(L=0\) at \(Z\). We claim
\[
 c-M\ge L,\qquad c-M\ge2\quad\text{on every nonrow cubic path of order at least two}. \tag{3}
\]
No cubic supplies more than six vertices by extension to a high neighbor. One supplying six has only terminal high neighbors and pays nothing. Crucially, a cubic with just one high neighbor never pays a unit mark from \(U\).

* At \(Z\) both allowance and cost vanish. Another singleton with \(h=2,3\) high neighbors pays at most \(h\) out of \(3(h-1)\), leaving at least \(3-h=L\).
* A cycle of order \(m\) has \(2m\) units, two per vertex. A row has four units, two per interior vertex. Both have \(L=0\). In either case each of these two-unit positions has a unique high neighbor and pays either zero or two.
* On a nonrow path of order \(2\le m\le6\), let \(j\) count ends with two high neighbors. Then \(c=2m-2+3j\) and \(L=2-j\). At position \(i\) a prefix has order at most \(1+\max(i,m+1-i)\) since at most one low can enter. For \(m=2,3\) only unit marks at double ends are possible, giving \(M\le2j\). For \(m=4\) both interiors pay zero, so \(M\le4+2j\). For \(m=5\) the middle pays zero. If \(j<2\) a low at an end makes the opposite end supply six, so \(M\le6+2j\). If \(j=2\) then \(M\le12\) against \(c=14\). For \(m=6\) both ends supply six and \(M\le8\). These bounds give (3).

All allowances cover their marks. By (1), **the sum of \(s\) and all unused units is \(X\le4\)**. In particular \(\sum L\le X\).

## Equal edges at degree four

Consider a connected component \(K\) of the graph induced by degree-four vertices, with \(m\ge2\) vertices and \(f\) edges. For each vertex let \(d_K\) be its degree there. The unused units on these edges are at least
\[
 C_K=\sum_{W\cap K}2(d_K-1)+\sum_{U\cap K}d_K+
                          \sum_{\text{peaks in }K}2d_K .
\]
Indeed each member of \(W\) marks just once. In particular
\[
 C_K\ge 2f-m+|U\cap K|+2\#\{\text{peaks in }K\}
      \ge m-2+|U\cap K|+2\#\{\text{peaks in }K\}.          \tag{4}
\]
With no \(U\) in \(K\) the stronger bound is \(4f-2m+2\#\{\text{peaks in }K\}\).

**Entry observation.** If \(s+C_K\ge3\), a path ending in \(K\) has at most two vertices before entering it. Indeed the entire degree-four segment lies in \(K\). A longer lower prefix would have to come from a nonsingleton cubic component. A nonrow path would leave two units unused by (3). A row end requires a terminal neighbor, impossible in \(K\). At a cycle vertex or row interior, either two units remain unused there, or a member of \(W\cap K\) marks that cubic incidence, leaving two additional units above \(C_K\) on the equal edges. Each possibility exceeds four in total.

We show \(m\le2\).

* For \(m\ge4\) with a member of \(U\), (4) and \(s\ge1\) give \(s+C_K\ge m\). Without one we have \(C_K\ge2m-4\). Hence only \(m=4\) is possible, with equality, and \(K\) is a tree. With no \(U\) all four belong to \(W\). An internal vertex cannot end a spanning path of a tree, so by the entry observation it cannot end a six-path. With \(U\) there is just one such vertex and no peak. Equality in (4) forces all three members of \(W\) to be leaves. This star has no four-vertex path, again impossible.
* For \(m=3\) with a member of \(U\) or a peak, \(s+C_K\ge3\) by (4). There must be a member of \(W\), since otherwise the three vertices leave at least \(2f\ge4\) units unused and either \(s\ge1\) or all three are peaks. The entry observation bounds its prefix by five. Finally, if all three belong to \(W\), a triangle costs at least six unused units. On a three-vertex path a six-path to the middle cannot enter directly there, since it extends via an end and its strictly higher neighbor to eight. If it enters through an end, replace the last step to the middle by the two steps through the middle to the opposite end, then append that end's strictly higher neighbor. This again gives eight.

## Lengths of high paths

A path starting at a member of \(W\) or at a high peak has order at most three. For \(W\), a strictly upward step ends at a terminal vertex. After one equal step to another member of \(W\) the same holds, and after an equal step to a peak the path stops. For an equal edge from \(W\) to \(U\), we have \(C_K=1\). If \(s\ge2\) the entry observation forbids the required six-path. Thus \(s=1\), so all of \(U\) have degree four. Every higher neighbor of that \(U\)-endpoint is a peak. If such a peak were nonterminal it would have an equal edge to another peak, leaving four unused units besides \(s\), impossible.

A peak can only step to an equal neighbor. At degree four a step to \(W\) permits at most one more step, and a step to another peak ends the path. A step to \(U\) leaves three units unused on that edge, so again \(s=1\) and higher neighbors are terminal as above. At degree above four an equal neighbor in \(U\) would require three unused units and \(s\ge2\). Thus only another peak can follow, where the path stops since there are at most two peaks.

Every all-high path has order at most four. If it contains a member of \(W\), at most one degree-four vertex can precede the first such member, which suffices by the preceding bound. Otherwise take five consecutive vertices if possible, with \(q\) equal steps and \(h=4-q\) strict steps. Equal edges leave at least two unused units each. The \(h\) sources of strict steps are in \(U\), with distinct increasing degrees at least four. Thus
\[
 X\ge 2q+s\ge 2q+\binom h2+\mathbf{1}_{h>0}\ge6,
\]
a contradiction.

## Finishing the count

Consider an isolated low incident with \(Z\). If its other neighbor also belongs to \(Z\), it misses a maximum and must be ready. On raising it to three, a path through it uses at most two predecessors through the first singleton, the raised low, the other singleton and at most three high vertices, since the high neighbor belongs to \(W\) or is a peak. This gives at most seven, and at most three ending at the low. If instead the other neighbor is high, a path through the raised low can have at most two predecessors through the singleton and at most four successors through the high neighbor. Starting at the raised low in the other direction gives at most the singleton and three high vertices after it. Again it is unready. Thus any such high neighbor must be the unique high peak, and its high-low edge leaves one unused unit.

Every one of the \(2z\) isolated-low incidences at \(Z\) therefore has a distinct opposite incidence counted in \(\sum L\) or on an unused high-low edge. These resources are disjoint. Consequently \(2z\le X\le4\), contrary to (2). This proves the theorem.

## Checks and scope

The proof is structural. As a separate check, run `python3 -IBO two_peaks.py` here. The [script](two_peaks.py) checks the two linear identities on a basis, all 20 end patterns of nonrow cubic paths of orders two through six, and the five possible strict-step counts on a five-vertex high path avoiding \(W\). For the small equal-edge cases it checks all 2,840 connected labelled graphs of order three or four with vertices classified as \(W,U\) or peak and at most two peaks. After the cost and entry bounds, only the three-vertex path entirely in \(W\) needs the direct extension argument above. This check tests the local estimates, without testing whole graphs for saturation.
