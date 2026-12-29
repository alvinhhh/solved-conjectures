# Excluding the deficit two with at most two high peaks

**Claim.** Let \(8\le n\le33\). No finite simple graph with \(2e=3n-2\), maximum degree at least four and at most two high peaks is saturated for a degree-monotone path of order eight. Here saturation means that there is no simple path of eight vertices with nondecreasing degrees, but one exists after adding any missing edge and recomputing degrees. Only even \(n\le32\) need consideration. This is one case of Žarko Ranđelović's Problem 15. No other edge count, larger order or unrestricted minimum is claimed.

We use the local reductions and, for one peak, the small-budget estimates in [A bound for one or two high peaks](../TWOPEAKS.md), abbreviated F. The low-degree reductions there credit Akbar Davoodi, *Degree-monotone path saturation with bounded average degree*, Lemmas 2.1–2.2. We also use [No subcubic example at order eight](SUBCUBIC.md). The additional count below tracks how many cubics must use a degree-four neighbor and what prefixes those neighbors require. An optional finite check verifies the two-row argument at order 14.

## Reductions and count

All paths are simple and nondecreasing. A peak has no strictly higher neighbor, and a terminal has no equal or higher neighbor. Degrees two, three and at least four are called low, cubic and high. Use \(P,H,N,\ell\) for the numbers of high peaks, highs, cubics and leaves. No whole cubic component occurs. Such a component is itself saturated by internal insertion, hence complete by the subcubic result. A vertex there would have to end a seven-path by insertion to a high peak, impossible.

Here are the precise reductions used from F. A vertex missing a strictly higher peak is ready, meaning that raising just its label by one on the old edges gives a seven-path ending there or an eight-path anywhere. Indeed the raised peak can occur only last, so delete it if the new edge is used and undo its raise otherwise. Thus a peak below the maximum ends an original seven-path, and of two nonadjacent equal peaks one ends an original seven-path avoiding the other. A seven-path to a peak includes all its equal neighbors by extension.

There are no isolated vertices. Lows induce singletons and pairs. Every cubic has a high neighbor, so the cubic components are paths or cycles. A paired low touching a cubic occurs at an end of a four-vertex cubic path with a paired low at each end, called a row. Each end of a row supplies six vertices and requires a terminal high neighbor. Let \(b\) count paired lows with a high neighbor. Any leaf or such low touches every high peak. There is at most one leaf, \(3\ell+b\le3\), and \(\ell=b=0\) for two peaks. Also \(b\) is even since the other paired lows number twice the number of rows. If \(b=2\) the two are mates by F.

For each high nonpeak choose one strictly upward edge. Write \(R\) for the number of unchosen high-high edges, \(A=\sum_{\rm high}(d-4)\), and \(J=\sum_{\rm cubic}(h-1)\), where \(h\) counts high neighbors. Call a cubic with \(h=1\) single and let \(D_1\) count these. Let \(Z\) be the single cubics isolated in the cubic graph and \(z=|Z|\). Define
\[
 c_0=4P-X,\qquad X=6P-4+3\ell+b .
\]
The exact form of F's count (1)–(2) is
\[
 z=c_0+A+2R+J+S,\qquad D_1=c_0+A+2R+V.                 \tag{1}
\]
Here \(S\) sums \(m-2+j\) for nonrow paths of order \(m\ge2\), \(m\) for cycles, and one for each singleton with three high neighbors. Indeed \(S=z+J+2T-2r-N\) by components, where \(T\) counts cubic edges and \(r\) rows. Substituting this identity in F's count gives the first equality. Adding the singles outside \(Z\) gives the second. The following table also records \(F_0=(J+S+N-z)/2\) by component. Here \(j\) is the number of ends with two high neighbors, each contributing once to \(J\) and hence once to \(S\) in addition to \(m-2\). We have \(V=J+S+D_1-z\), since \(D_1-z\) counts singles outside \(Z\).

| Component | \(V\) | \(F_0\) |
|---|---:|---:|
| \(Z\) | 0 | 0 |
| singleton with two or three high neighbors | 1 or 3 | 1 or 2 |
| row | 4 | 2 |
| nonrow path \(m\ge2\) | \(2m-2+j\) | \(m-1+j\) |
| cycle of order \(m\) | \(2m\) | \(m\) |

The degree sum gives \(n=2H+A+N+2-\ell\). For two peaks \(c_0=0\), hence
\[
                        H+A+R+F_0\le15.                  \tag{2}
\]

## One peak

F's estimates from “Reserving incidences” through “Finishing the count” apply whenever \(X\le4\). They apply here with \(X'=X-\ell\le4\) in place of the budget. Indeed the leaf edge goes to the unique peak and its allowance is always unused, so remove it before those estimates. The conclusions needed are \(2z\le X'\), that a high path from a peak or a high nonpeak touching a single cubic has order at most three, and that all high paths have order at most four. If \(\ell=b=0\), (1) gives \(z\ge2\) against \(X'=2\).

Thus either there is a leaf or \(b=2\). If the maximum is four then \(H=1\), \(N\le4-\ell-b\) and \(n=4+N-\ell<8\). Suppose the maximum exceeds four. Every single cubic must have a degree-four neighbor supporting a six-path avoiding that cubic. For a nonpeak neighbor this follows by readiness as in F. For a peak neighbor insert from the leaf or one of the two paired lows counted by \(b\) to the cubic. The raised leaf or low enables no new old step and supplies at most two vertices. Using the new edge then yields at most two vertices, the raised cubic and the terminal peak. Raising the cubic enables no old step from a peak of degree above four, a contradiction.

Now \(z\le2\) and \(c_0\) equals 0 or \(-1\). Hence \(A+2R+J+S\le3\). A row is impossible since its ends require a terminal of degree four. If \(R=1\) then \(A=1,\ J=S=0\), so all cubic prefixes have order at most three. At most two degree-four vertices can occur consecutively, ruling out the required six-path to any neighbor of a single cubic, yet \(z\ge2\).

For \(R=0\), \(J+S\le2\). The only possible cubic source of a five-vertex prefix is an end of a four-vertex path with \(j=0\), and there can be at most one such path. Indeed a cycle has order at most \(S\), and all shorter paths supply at most four. A degree-four neighbor of any single cubic needs two distinct sources of five vertices, since a six-path must remain available avoiding each incident single cubic. Thus at most one such high vertex exists, with at most three available slots after its upward edge. A four-vertex path already needs four. This leaves no single cubics. Equation (1) forces \(c_0=-1,\ A=1,\ V=0\), so there is a leaf and no cubic. There is a low by the degree sum, and it has two high neighbors. Inserting from the leaf to this low enables no old step and gives at most the leaf, low and four highs, impossible.

## Two peaks of maximum degree four

For the rest of the proof \(P=2\). **Every single cubic has a degree-four neighbor admitting a six-path avoiding that cubic.** Indeed it misses a high peak, and cannot end an original seven-path since its high neighbor could follow. Raising it permits only a new step from that neighbor, possible just at degree four, after which the path stops. Taking the last six vertices before the cubic gives the assertion.

First suppose the maximum is four, so \(H=2\). Each of the two lows at a member of \(Z\) must have its opposite incidence at a cubic outside \(Z\). Otherwise raising the low allows at most two predecessors via a singleton, the low, another singleton and two highs, or fewer with a direct high neighbor. It misses a peak and cannot be ready. Thus \(2z\le L\), where \(L\) counts isolated-low incidences at cubics outside \(Z\). The table gives \(L\le V\), with equality possible only on two-vertex paths with \(j=0\) and singletons with two high neighbors, apart from \(Z\).

If the peaks are adjacent, \(R=1,\ z\ge2,\ D_1\le6\), whence \(4\le L\le V\le4\). All cubic prefixes then have order at most three, precluding a six-path to either peak. If nonadjacent, one peak needs an original seven-path, hence a cubic prefix of six. Since \(V\le8\), only a row or a five-vertex path can supply this. The latter consumes all eight units and gives \(z\ge3,\ L\le2\), impossible. With just one row, the remaining four units cannot supply any other cubic prefix of five. Each prefix of five or more in the row uses both interior cubics, contradicting the avoidance requirement at either interior.

There must therefore be two rows, using all eight single slots. There are no other cubics and all lows are the four paired inputs. The mates must be in different rows. Indeed if a low \(x\) at one end \(a\) has its mate at the opposite end, insert from \(x\) to a peak. The raised peak is last if used. The only new step on old edges is \(a,x\), after which only the new edge can follow. The required six vertices through \(a\) avoiding \(x\) would need both paired lows at the opposite end, including \(x\) itself.

Now take a low \(x\) at end \(a\), its mate \(y\) at end \(b\) of the other row, and **any** cubic \(c\ne a\) of the first row. Insert \(xc\). Write \(q\) for the peak at \(c\). The only new steps are \(a,x\), \(x,c\) and \(q,c\). A path using \(a,x\) can continue only through \(c,q\), and a path arriving at \(x\) from \(y\) and using \(x,c\) is also too short. Indeed through \(a\) avoiding \(x,c\) there are at most three cubics and no low entry, since deleting \(c\) disconnects or removes the opposite end. If \(a,x\) is used without \(x,c\), the path stops at \(x\) and still cannot use \(c\) earlier, as it has risen to four.

Thus the new path must end with \(q,c\). Its six preceding vertices cannot come from the first row, where at most three consecutive old cubics remain and the input \(y,x\) adds at most two. They must traverse the other row from its intact paired input to \(b\), since \(x\) can no longer precede \(y\). Hence \(b\) touches \(q\). This forces all three choices of \(c\) to have the same peak. Repeating from the other end gives overlapping triples, so the whole first row and at least one cubic of the other row touch that peak, exceeding degree four.

The optional [finite check](deficit_two.py) takes the peaks as 0 and 1, the rows as \(2,3,4,5\) and \(6,7,8,9\), with lows \(10,11,12,13\) attached to the four ends in order. Choose any four cubics for peak 0 and any mate of 10. This covers all \(\binom84\cdot3=210\) assignments. Each has a failed insertion. The check recomputes degrees and recursively extends every simple nondecreasing path from every start, stopping at eight. Run `python3 -IBO deficit_two.py` for the result.

## Degree-four components when the maximum exceeds four

Let \(t\) count degree-four peaks, so \(t\le1\). Let \(W\) consist of degree-four nonpeaks touching single cubics, and \(U\) of the other degree-four nonpeaks. Consider the induced graph of degree-four vertices. A six-path ending at \(w\in W\) contains all its equal nonpeak neighbors, or it extends via such a neighbor and a higher vertex. If present, the degree-four peak must end a seven-path containing all its equal neighbors.

We count the available slots for \(D_1=A+2R+V\) singles. At \(w\in W\) reserve one upward edge, leaving at most \(3-d_K(w)\) slots, where \(d_K\) counts neighbors in its degree-four component \(K\). At a degree-four peak there are \(4-d_K\) slots. Let \(B\) count all these slots not occupied by singles. No other vertex can take a single. Put \(R_*=R-\sum_K f_K\), where \(f_K\) counts edges of \(K\). We obtain exactly
\[
 4t=A+2R_*+B+V+\sum_K C_K,\qquad
 C_K=2f_K+\sum_{\text{peaks in }K} d_K-\sum_{w\in W\cap K}(3-d_K(w)).       \tag{3}
\]
A component without a peak and with at least two vertices has \(C_K\ge0\) except for a single edge joining two members of \(W\). Indeed with \(w,u\) vertices of the two types the bound is
\[
 C_K\ge 2u-2+\sum_{W\cap K}(d_K-1).
\]
If all vertices belong to \(W\), use \(C_K=4f_K-3w\). An all-\(W\) tree of order at least three is impossible, since a six-path to an internal vertex cannot contain all its neighbors. A component containing the peak has \(C_K\ge0\), directly by (3) and connectivity.

We cancel the two negative cases with the following charges from \(B,V\). A cubic's prefix length means the maximum order ending there. In the counts below a single or double four or five denotes a cubic of that prefix length with one or two high neighbors, respectively. It is at most six by extension to a high vertex.

* An isolated \(W\) vertex contributes \(-3\). It needs a cubic prefix of exactly five, since it has a higher neighbor. If a double cubic (two high neighbors) supplies this, charge one from its unused single slot in \(B\) and two from \(V\) at this incidence. Otherwise charge \(3/2\) from \(V\) at each of two distinct single cubics supplying five. Two are needed by avoidance.
* An isolated edge between two members of \(W\) contributes \(-2\). A six-path to either must use the other just before it. Thus each needs an incoming cubic prefix of four, and a longer one extends through both and an upward step to eight. At each end charge one from \(B\) if a double cubic supplies four, otherwise one from \(V\) at a single supplying four.

All charges from \(B\) are distinct. The following table bounds the uncharged \(V\) from below simply by counting every possible charge. Entries on a path list prefix lengths in order, with a double end on the right when \(j=1\). For \(m\ge2\) a nonrow prefix at position \(i\) is the larger of \(i\) plus one if the left end has a low, and \(m+1-i\) plus one if the right end has a low. This counts either direction along the path. In particular \(m\le6\), with \(j=2\) for \(m=6\).

| Type | Prefix lengths | Remaining \(V\) at least |
|---|---|---:|
| singleton outside \(Z\) | at most 2 | 1 or 3 |
| row | 6,5,5,6 | 1 |
| \(m=2\) | at most 3 | 2 |
| \(m=3,\ j=0,1,2\) | 434, 334, 323 | 2, 5, 6 |
| \(m=4,\ j=0,1,2\) | 5445, 4345, 4334 | 1, 1, 8 |
| \(m=5,\ j=0,1,2\) | 65456, 54456, 54345 | 4, 4, 2 |
| \(m=6\) | 654456 | 7 |
| cycle \(m=3,4,5,6\) | all \(m\) | 6, 4, \(5/2\), 12 |

For \(m=5,j=2\) write \(a\le4\) for the number of charged double incidences and \(d\le2\) for the charged single fours. The remainder is \(10-2a-d\). A remainder below two requires \(a=4\) and \(d\ge1\). This needs four distinct isolated \(W\) vertices and a separate \(W,W\) edge, besides the two peaks. Then \(H\ge8,\ A\ge1,\ R\ge1,\ F_0\ge6\), violating (2). Independently of that order bound, each missing double charge leaves at least two units.

After cancellation every term on the right of (3) is nonnegative. In particular \(4t\ge A\ge1\), so there is exactly one degree-four peak, denoted by \(p\). At most \(4-A\le3\) units remain for all uncancelled terms.

## The smaller peak is terminal

Suppose \(p\) has an equal neighbor. For its component \(K\),
\[
 C_K=2u+d_K(p)+\sum_{W\cap K}(d_K-1)+2(f_K-w-u).
\]
The last parenthesis is nonnegative. A cycle would force \(C_K\ge4\), since even with \(u=0\) some vertex on the cycle contributes an extra unit. Thus \(K\) is a tree. The seven-path to \(p\) makes it a leaf. A member of \(W\) can have at most one nonpeak neighbor in this tree, by the six-path condition.

If \(u=1\), the cost is at least three, so all members of \(W\) are leaves and \(K\) is a star with center in \(U\). If \(u=0\), we have only \(p-W\) or \(p-W-W\), of costs one and two respectively. Larger \(u\) is impossible.

* On \(p-W\) the seven-path needs a cubic five at \(W\). A single five forfeits its \(3/2\) charge in addition to a baseline remainder of at least one. A double five costs one slot in \(B\) and leaves at least two units in \(V\) from the missing double charge, including on the five-vertex path with double ends. Either cost exceeds the two units available.
* On \(p-W-W\), the seven-path to \(p\) must enter through the far vertex from a cubic four. Indeed an input of five at the middle would extend via the far vertex and a higher neighbor to eight, and the middle must occur on the seven-path. A single four at the far end cannot pay the unit charge for an isolated \(W,W\) edge. This leaves at least two units including the baseline, with the five-vertex path with double ends already leaving at least two by (2). A double four costs one slot in \(B\) and its component leaves at least one in \(V\). Only one unit is available.
* For the star with center in \(U\), \(C_K=3\) leaves zero. Every cubic component outside \(Z\) would leave at least one unit. So there are at most two lower vertices before at most three fours, too few for the seven-path to \(p\).

Thus the smaller peak is terminal.

## Rows at the terminal peak

The seven-path to \(p\) needs a cubic prefix of six. All sources of six apart from a row leave at least four units. Hence there is a row, and both its ends touch \(p\), the only terminal of degree four.

One row alone is insufficient. Indeed each end needs a six-path to \(p\) avoiding itself. From the same row only the interior next to the avoided end can supply the necessary five without that end, and this would require both interiors to touch \(p\). This costs \(1+2(3/2)=4\) in the row alone. Otherwise a different component must supply at least five at \(p\), with at most two units left. A single five there would leave at least \(1+3/2\), and a double five would cost at least three including the slot in \(B\), for the same reasons as on \(p-W\).

There are exactly two rows since their ends fill \(p\). They leave at least two units, so \(A\le2\), and at most one unit remains beyond these two. All four row interiors must be charged, requiring at least two isolated \(W\)'s. At most one further component outside \(Z\) is possible.

* A four-vertex path with \(j=0\) must charge both fives and both fours. With the row interiors this needs three isolated \(W\)'s and a \(W,W\) edge. Thus \(H\ge7,\ R\ge1,\ A\ge1,\ F_0\ge7\), violating (2).
* A four-vertex path with \(j=1\) must charge both incidences at its double end and both single fours. The two isolated \(W\)'s for the doubles cannot also pay for row interiors, and there is a separate \(W,W\) edge. Thus \(H+A+R+F_0\ge8+1+1+8\), violating (2).

* The table leaves only a possible singleton with two high neighbors. It costs one unit and supplies one low incidence.

We have \(R_*=0\) since each extra edge costs two. There is no \(W,W\) edge component, since no cubic supplies four. Any nontrivial degree-four component must have cost at most one. With no \(U\), a tree was excluded and a cycle costs at least its order. With \(u\ge1\), the bound for \(C_K\) forces \(u=1\) and a tree, and the six-path condition forces every \(W\) to be a leaf. Such a star cannot supply a six-path to a leaf, since its degree-four segment has order at most three and any available lower prefix has order at most two. Indeed the row ends touch \(p\) and the interiors are already charged at isolated \(W\)'s.

Hence \(R=0\). The only high vertex of degree above four is the larger peak, since \(A\le2\) and a nonpeak above four would require a still larger neighbor. Every high path has order at most two. Now \(z\ge A\ge1\), and as in the case of maximum degree four each of the \(2z\) isolated-low incidences at \(Z\) needs a distinct opposite cubic incidence outside \(Z\). The rows have none available and the possible singleton has only one. This final contradiction proves the claim.
