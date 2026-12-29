# Finite bounds for degree-monotone paths of order eight

For [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12) at order eight, take the low-degree facts, cubic structure and the case of three or more high peaks from the [finite argument](PROOF.md). Write \(h(n,8)\) for the minimum number of edges of a simple graph on \(n\) vertices that has no nondecreasing path of order eight but gains one on insertion of any missing edge, recomputing the two degrees. Paths are simple and their order counts vertices. A vertex is low at degree two, cubic at degree three and high at degree at least four. A peak has no strictly higher neighbor. A terminal vertex has no neighbor of equal or greater degree. A vertex is ready if raising its label alone by one gives a seven-vertex path ending there or an eight-vertex path anywhere.

**Theorem.** For every \(n\ge34\),
\[
 \left\lceil\frac{1025n}{718}\right\rceil
 \ \le\ h(n,8)\ \le\
 \left\lceil\frac{1025n}{718}\right\rceil+1.
\]

**Proposition.** If \(\Delta\ge4\) and there are at most two high peaks, then
\[
                       2e\ge3n-5 .
\]

## Counting incidences

Use \(P,H,N,\ell\) for the numbers of high peaks, high vertices, cubic vertices and leaves. Let \(I,p\) count isolated and paired vertices of degree two respectively, and let \(b\) count paired ones with a high neighbor. Let \(B,T,D,E\) count high-high, cubic-cubic, cubic-high and high-to-degree-two edges. Every cubic vertex has at least one high neighbor. Choose an edge to a strictly higher neighbor at each high nonpeak, and put
\[
                R=B-H+P,\qquad J=D-N.
\]
These count unchosen high edges and extra high incidences at cubic vertices. The row lemma gives exactly two paired cubic inputs per row and none elsewhere. In particular \(p-b\) is twice the number of rows. Also \(b\le2\), \(\ell\le1\), and \(b=\ell=0\) if \(P=2\).

Counting edges at the degree-two vertices gives \(2I+p=3N-2T-D+E\). Summing degree minus three gives
\[
 2e-3n=2B+D+E+\ell-3H-I-p-2\ell.
\]
Consequently
\[
 2(2e-3n)+6P+3\ell+b =
 4R+2T+3J+E+\ell-(p-b)-2(H-P).                    \tag{1}
\]
We show the right side is nonnegative.

Partition the high nonpeaks into \(W\), those with a neighbor in \(Z\), and \(U\), the rest. A member of \(Z\) is a singleton cubic component with two degree-two neighbors and one high neighbor. When the latter is a nonpeak, the cubic vertex misses every high peak and is ready. To see what this forces, let \(z\in Z\) have high neighbor \(w\). A path ending at \(z\) originally has order at most two. The only possible new step after its raise is \(w,z\), after which the path stops. Thus \(w\) has degree four and a six-vertex ending path. In particular every strictly higher neighbor of a member of \(W\) is terminal by extension, hence is a peak.

* Mark the final incidence on one such six-vertex path at each member of \(W\) with cost two. The preceding vertex cannot have degree at most two, since no leaf touches a low vertex and the lows induce only singletons and pairs. This uses an unchosen equal edge or a cubic vertex supplying at least five vertices.
* At \(U\), mark with cost one every incidence left after removing both incoming and outgoing chosen edges. Each member has at least three incidences besides its own chosen edge. At most \(|U|\) incoming chosen edges meet this set, since none comes from \(W\). Thus these marks cost at least \(2|U|\) in total.

Every unchosen high edge pays at most four, every edge to a degree-two vertex or leaf at most one. It remains to cover marks at cubic vertices using \(2T+3J-(p-b)\).

A cubic vertex with \(h\) high neighbors has at most \(2h\) in marks. Use up to \(3(h-1)\) from \(3J\) there. The remaining cost is at most two, at most one if \(h\ge2\) or if no five-vertex path ends there. A vertex with a six-vertex ending path costs zero, since all its high neighbors are terminal and only nonpeaks mark incidences.

* A singleton with \(h=1\) belongs to \(Z\). It cannot supply five vertices and its high neighbor cannot belong to \(U\), so it has no marks. Other singletons cannot supply five vertices and have at most \(h\le3(h-1)\) in marks. A cycle pays for all its vertices at two per edge.
* A row has three cubic edges and two paired inputs. Its two ends have six-vertex ending paths, so only the two interiors can cost anything. The available \(2\cdot3-2=4\) suffices.
* In any other cubic path of order \(m\ge2\), at most one degree-two vertex can precede the cubic segment. For \(m=2,3\) each remaining cost is at most one. For \(m=4\) the two internal vertices cannot supply five vertices, saving at least two units altogether. For \(m\ge5\), if both ends have at least two high neighbors they likewise save two units. Otherwise an end has a low neighbor. Starting there and traversing the cubic path provides at least six vertices through the opposite end, saving two units there. In all cases the cost is at most \(2(m-1)\).

This proves (1) has nonnegative right side. At \(P=1\) the correction \(6P+3\ell+b\) is at most eleven, giving the proposition by integrality. At \(P=2\) it is twelve. It suffices to exclude equality in the mark count in this last case.

### Strictness for two high peaks

Suppose \(P=2\) and \(2e=3n-6\). Every available unit in (1) must then be marked and the mark cost must be exactly \(2(H-P)\). If \(U\) is nonempty, a member of largest degree there chooses an edge to a peak, since every member of \(W\) has degree four. Thus at most \(|U|-1\) chosen edges enter \(U\), giving at least \(2|U|+1\) marks there. Hence \(U\) is empty. There are no cost-one marks, so \(E=0\). Every unchosen high edge must be marked at both ends, so these edges form a matching within \(W\).

Only the following cubic components can spend their entire allowance.

* Singletons must belong to \(Z\), since otherwise their extra high incidences give unused units.
* A cycle needs a cost-two mark at each vertex. Its length must be five, since shorter cycles cannot supply five vertices and longer ones force terminal high neighbors.
* A row needs a cost-two mark at each interior vertex. Its ends have terminal high neighbors.

Indeed, on other cubic paths of orders two and three no cost-two mark is possible. At order four neither internal vertex can be marked, saving four units instead of just two. At order five the middle vertex cannot be marked, in addition to the two units saved at the ends in the preceding argument. At order six both ends have six-vertex paths, also saving four units. Greater orders are impossible by appending a high neighbor.

If there is a matched pair in \(W\), each member has already used its sole mark on that edge. Its cubic neighbors must therefore be in \(Z\), since each cycle vertex and each row interior must be marked at its unique high neighbor, and a row end has a peak as its high neighbor. The only equal edge at either member is the matching edge. Thus a path ending at either has at most two vertices through a member of \(Z\) and at most the two matched vertices. This contradicts its six-vertex prefix. Consequently \(R=0\).

Now every high edge goes from a member of \(W\) to a terminal peak, so a nondecreasing path starting at a high vertex has at most two vertices. If there is any member of \(Z\), either of its low neighbors lies between two members of \(Z\), by the component list and \(E=0\). This low misses both peaks, hence is ready. Yet after its label rises to three, a path entering it has at most two preceding vertices, and can continue only through the other cubic neighbor and at most two high vertices. This cannot certify readiness. It follows that \(Z\), hence \(W\), is empty. No marked cycle or row is then possible. The two peaks have no remaining incidences, a contradiction. This proves strictness, and integrality gives \(2e\ge3n-5\).

## Lower cutoff

For \(n\ge35\), the proposition gives \(718e-1025n\ge52n-1795>0\). At \(n=34\) integrality gives \(e\ge49\), sufficient as well. With at least three high peaks use the other case of the finite argument.

For completeness the maximum-degree-three case has \(n\le30\). As in the finite argument there is just one cubic component, every vertex of degree two uses at least one incidence there, and there are no leaves. Take a spanning tree on its \(m\) cubic vertices. Its diameter in edges is at most six. For diameter at most five, centering at a middle edge or vertex gives \(m\le2(1+2+4)=14\), hence \(n\le m+(m+2)\le30\). For diameter six, root at the center. There are at most ten vertices through depth two. Every one of the \(q\) vertices of depth three lies at the end of a seven-vertex tree path, since another first branch also reaches depth three. It cannot have a low neighbor by extension, so its two incidences outside the tree cannot serve low vertices. Hence \(n\le2m+2-2q\le22\). For \(n>7\) smaller maximum degrees are excluded by the low-degree facts of [Akbar Davoodi, Lemmas 2.1 and 2.2](https://arxiv.org/pdf/2612.23384#page=3).

## Constructions for the smaller orders

Use the [eleven ready blocks](PROOF.md) for the interval beginning at 70, and the following additional blocks. A letter denotes a hub, distinct for each letter and case. Add the hub edges `AB`, `CD`, `EF` whenever the corresponding letters occur. Each four-letter word gives a path on six new vertices, positions 0 through 5, with the consecutive four inner vertices joined to the four indicated hubs. Join position 0 of each path to position 5 of the next path cyclically.

The final column normally specifies a cycle of new vertices in printed order. A letter joins the corresponding vertex to that hub, while a dash gives no hub edge. The empty entry gives no cycle. The three entries with a space instead specify **two** new vertices joined to the hubs in their respective words. Join the two vertices to each other at orders 39 and 46 only. These are all edges.

| Order | Size | Rows | Additional vertices |
|---:|---:|---|---|
| 34 | 50 | `aACb bBDa aCAb bDBa` | `ABCD` |
| 37 | 54 | `aABd bAba cBab` | `-cAaBd-bcc-dd` |
| 39 | 57 | `cACb cBDa aCAb bDBa accb` | `AC BD` |
| 40 | 59 | `aACc bBDa cCAb` | `-AaaC-BbbD-DccB` |
| 41 | 60 | `cACb cBDa aCAb bDBa accb` | `ABCD` |
| 44 | 64 | `aAAe bBBa cAab dBbc` | `-dabce-cdd-ee` |
| 46 | 67 | `cACb cBDa dCAb dDBa accb addb` | `AC BD` |
| 47 | 69 | `aADc bBEa cCFb aDAc bEBa cFCb` | `ACE BDF` |
| 48 | 70 | `cACb cBDa dCAb dDBa accb addb` | `ABCD` |
| 50 | 72 | `dACb dBDa aCAb bDBa aACb cBDd dccc` |  |
| 51 | 74 | `aAAf bBBa cAab dBbc eecd` | `-eabcf-dde-ff` |
| 52 | 75 | `aAbf bBca cAdb dBec eefd ffae` | `-Aab-Bcd` |
| 53 | 77 | `aADc bBEa cCFb aDAc bEBa cFCb` | `-ABC-DEF` |
| 61 | 88 | `dADc dBEa cCFb aDAc bEBa cFCb addb` | `-AB-CD-EF` |
| 68 | 98 | `dADc dBEa eCFb eDAc bEBa cFCb addb ceea` | `-AB-CD-EF` |

The [finite verifier](cutoff.py) uses the [table](supplements.py) to enumerate the original simple nondecreasing paths up to order eight. Each block has maximum order seven. For a single label rise it enumerates paths backwards to the raised vertex and then forwards from it, allowing no repeated vertex. It verifies an ending path of order seven or a path of order eight. For each nonedge it inserts both incidences, sets both degrees from adjacency sizes and validates an eight-vertex witness. When the smaller endpoint's certificate meets the other endpoint it instead tries both raised vertices as anchors for a fresh search. Every new path meets at least one of them. All 711 readiness tests and 16,036 insertions in the table pass. A [second check](crosscheck.py) reads the printed table directly and uses the forward search of the [eleven-block verifier](blocks.py).

Unions of ready saturated blocks are saturated. For a new cross-edge the endpoint of smaller original degree, either one in a tie, retains its single-raise certificate in its own block. A seven-vertex ending path extends by the edge. For orders 34 through 69 use the blocks directly, or take the following sums of orders.
\[
\begin{array}{rcl@{\qquad}rcl@{\qquad}rcl}
42&=&21+21 &49&=&21+28 &55&=&21+34\\
56&=&21+35 &57&=&21+36 &58&=&21+37\\
59&=&21+38 &60&=&21+39 &62&=&21+41\\
63&=&21+21+21 &64&=&21+43 &65&=&21+44\\
66&=&21+45 &67&=&21+46 &69&=&21+48 .
\end{array}
\]
The resulting sizes in order are
\[
\begin{array}{rrrrrrrrrrrr}
50&50&52&54&55&57&59&60&60&62&64&65\\
67&69&70&70&72&74&75&77&78&80&80&82\\
84&85&87&88&90&90&92&94&95&97&98&100.
\end{array}
\]
Each is within one edge of the lower bound. Independently, minimizing the sum of block sizes at each order 34 through 751 gives 393 orders at the lower bound and 325 one edge above it. Every larger order follows by adjoining copies of the [ready block of order 718 and size 1025](../PROOF.md). Neither cutoff optimality nor strictness of the upper alternative is asserted.
