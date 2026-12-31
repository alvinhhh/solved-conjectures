# Finite lower bounds for orders nine and ten

Let \(h(n,k)\) have the meaning of [Ranđelović, Problem 15](https://arxiv.org/pdf/2612.26514#page=12). Then
\[
\begin{array}{ll}
 h(n,9)\ge \lceil455n/316\rceil & (n\ge42),\\
 h(n,10)\ge\lceil9710n/6707\rceil &(n\ge48).
\end{array}
\]
In particular \(h(316m,9)=455m\) and \(h(26828m,10)=38840m\) for every positive integer \(m\). The cutoffs are sufficient and are not claimed optimal.

We adapt the [finite argument at order eight](../eight/finite/PROOF.md) and [its incidence count](../eight/finite/CUTOFF.md), with a separate allocation for maximum degree four.

## Readiness without the global assumption

Use \(q=k-1\in\{8,9\}\). Increasing paths are simple with nondecreasing degrees. Saturation means that the graph has no increasing path on \(q+1\) vertices, but gains one upon adding any missing edge, increasing both endpoint degrees. A vertex is ready when raising only its own label gives a path on \(q\) vertices ending there or a path on \(q+1\) anywhere. A peak has no neighbor of strictly greater degree. The notation \(g,s\) gives the original greatest orders of paths ending and starting at a vertex.

By [Davoodi, Lemmas 2.1 and 2.2](https://arxiv.org/pdf/2612.23384#page=3), each component meets a vertex of degree at least three. At most one leaf exists, and its neighbor if present is the unique maximum, of degree at least four. The degree-two vertices (lows) induce singletons and pairs. A high vertex has degree at least four. Write \(P\) for the number of high peaks.

A vertex missing a strictly higher peak is ready: insert their edge. The raised peak can only be last. If the new edge is used, erase its last vertex; otherwise undo the raise of the peak. In particular every peak strictly below maximum degree is ready. Peaks are ready precisely when \(g=q\) since raising a peak enables no new step. Nonadjacent peaks of the same degree still have the avoidance property: an order-\(q\) path to one avoids the other, by inserting their edge. Thus unready peaks of equal degree form a clique.

For a vertex \(x\) with a unique higher neighbor \(u\), if \(x\) is ready then \(d(u)=d(x)+1\) and \(u\) has a prefix of order \(q-1\) avoiding \(x\). Even without readiness, if \(b\ne u\) is a peak with \(d(b)=d(x)+1\), insertion of \(xb\) forces the same conclusion with that prefix also avoiding \(b\). Indeed the new step \(u,x\) is necessary: an old-label prefix of order \(q\) to \(x\) would extend to \(u\). As in [(1) of the structural argument](LOWER.md), this new step is last except for a possible use of the inserted edge.

## Maximum degree three

Here all cubics are peaks. Let \(b\) count the unready cubics, so \(b\le4\). There are at least two cubics, since with only one cubic at most three lows touch it and at most three further lows can be their mates, giving \(n\le7\). Write \(C\) for the induced cubic graph.

A cubic of degree one in \(C\) has an unready neighbor in \(C\): otherwise a \(q\)-path to that neighbor must use the given vertex penultimately, with at most two lower predecessors. For a vertex \(v\) of degree two in \(C\) its cubic neighbors \(a,c\) must be adjacent by avoidance. At least one of \(a,c\) also has degree two in \(C\). Indeed if both have a third neighbor and these coincide at \(z\), avoidance for \(v,z\) fails. A path ending at \(v\) without \(z\) is trapped in the triangle at cubic level. A path ending at \(z\) without \(v\) must include \(a,c\), accessible only through one another before \(z\). If their third neighbors \(u,w\) differ, test \(a,w\). Avoiding \(w\) traps the required \(v,c\) before \(a\), and avoiding \(a\) forces the approach to \(w\) through \(c\) with at most \(v\) at cubic level before it. In both cases there are at most two still earlier low vertices. Say \(a\) has degree two in \(C\). Then \(c\) is unready since its required \(v,a\) would be trapped before it. Isolated cubics are themselves unready.

No paired low can occur. For one touching a cubic \(v\), use the preceding unique-higher-neighbor test avoiding another cubic. If \(v\) has at most one cubic neighbor, avoid that neighbor when present. If \(v\) has two cubic neighbors, avoid \(c\) in the preceding notation, leaving only the approach through \(a\). No prefix this way reaches order \(q-1\).

Every low is therefore isolated, using two cubic incidences. Charge low incidences at unready cubics to themselves and those at ready cubics to the edge to one unready neighbor, which exists as just proved. Each unready vertex has only \(4-b\) available slots outside the clique. Each such slot pays at most two incidences. There are at most \(b(4-b)\le4\) lows, so \(2e\ge3n-4\).

## At most two high peaks

Now \(\Delta\ge4\). All cubic peaks are ready. A paired low touching a cubic is ready since it misses a maximum. Thus [the cubic structure and row argument](LOWER.md) applies. A whole cubic component has density \(3/2\) and may be omitted from the following counts. Every remaining cubic vertex has at least one high neighbor, and each remaining cubic component is a path or cycle on at most \(q-1\) vertices. A row has \(q-3\) cubic vertices with a paired low at either end. Other paths have at most one isolated low at either end, two for a singleton, and none at order \(q-1\).

Suppose \(P\le2\). We prove \(2e\ge3n-5\). Use \(H,N,I,p,\ell\) for the counts of high vertices, cubics, isolated lows, paired lows and leaves. Let \(b\) here count paired lows touching a high vertex. Such a low is unready, forcing its high neighbor to be the only high peak. This peak is the unique maximum, since all maxima are peaks. It has no equal or higher neighbor. Two such lows cannot be nonadjacent, since joining them would allow at most a mate, the two lows and the common peak. Hence \(b\le2\), and \(b=\ell=0\) for \(P=2\). Write \(B,T,D,E\) for the counts of high-high, cubic-cubic, cubic-high and high-low edges, respectively. Choose a strictly upward edge at every high nonpeak. Then \(R=B-H+P\) counts unchosen high edges and \(J=D-N\) extra high incidences at cubics. By counting incidences as in [the order-eight count](../eight/finite/CUTOFF.md),
\[
 2(2e-3n)+6P+3\ell+b =
 4R+2T+3J+E+\ell-(p-b)-2(H-P).
\]

Let \(Z\) denote a singleton cubic component with two low neighbors. Partition high nonpeaks into \(W\), those adjacent to a \(Z\), and \(U\), the others. Each such \(Z\) misses all high peaks and is ready. Each \(w\in W\) therefore has degree four with \(g=q-1\), and every higher successor is terminal (has no equal or higher neighbor). Mark the final incidence at \(w\) of such a prefix at cost two. It is an unchosen equal edge or a cubic input with \(g\ge q-2\). Mark at each vertex of \(U\), at cost one, all incidences other than incoming or outgoing chosen edges. At least \(2|U|\) such marks occur, since at most \(|U|\) chosen edges enter \(U\), none from \(W\).

The marks cost at least \(2(H-P)\). High edges, high-low edges and leaf edges use at most \(4R+E+\ell\). A cubic with \(t\) high neighbors pays at most two per incidence. After using \(3(t-1)\) from \(3J\), its remaining cost is at most two, at most one if \(t\ge2\) or \(g<q-2\), and zero if \(g=q-1\) since high neighbors are then terminal. Singletons in \(Z\) cannot be marked and others have at most \(t\) marks of cost one. Cycles pay two per edge. Rows pay from \(2(q-4)-2\), since their ends cannot be marked and each row accounts for two units of \(p-b\). At least one interior, a middle vertex, has \(g<q-2\), so rows have strict slack.

Other paths of order \(m\ge2\) cost at most \(2(m-1)\). At \(m\le q-3\) every internal vertex has \(g\le m<q-2\). For \(m\le3\) even the ends have \(g<q-2\). At \(m=q-2\) two ends with at least two high neighbors save one each, or a low entrance forces the opposite end to save two. At \(m=q-1\) both ends save two. Thus the displayed right hand side is nonnegative.

For \(P=1\), integrality gives the required bound. For \(P=2\), suppose equality \(2e=3n-6\) holds. Then \(U\) is empty since otherwise a vertex of maximum degree in \(U\) chooses an edge to a peak, giving at least one extra mark there. Every unchosen high edge is marked at both ends and these edges form a matching in \(W\). No cost-one mark is left, hence \(E=0\).

Only \(Z\)'s and cycles of order \(q-2\) can now spend their entire cubic allowance. In fact a non-\(Z\) singleton leaves unused extra incidences, rows have strict slack and shorter or longer cycles cannot mark every vertex. In an ordinary path through order \(q-3\) the internal vertices cannot be marked, nor the ends if \(m\le3\), giving strict slack. At \(m=q-2\) there is also an unmarkable middle vertex in addition to the savings at the ends. At \(m=q-1\) the two ends already save four.

A matched \(w\) has spent its only mark on the matching and can thus have no cycle input, since each cycle vertex needs its unique high edge marked. Its only possible lower entrances, also at its matched partner, are \(Z\)'s. A prefix then has at most four vertices, impossible. Thus there is no matching, and every path starting at a high vertex has order at most two. A low touching a \(Z\) now meets two \(Z\)'s and is ready since it misses both peaks. But its raise gives at most two predecessors and at most three successors, impossible. Hence \(Z\) and \(W\) are empty. There can be no marked cycle and the two peaks have no incidences. This contradiction proves strictness.

## At least three high peaks and maximum degree at least five

There is no leaf. It would miss a higher peak and so be ready, although a sole neighbor of degree at least four makes this impossible. Every low and every cubic with only one high neighbor misses a higher peak and is ready. Thus all the low, cubic and row arguments for ready graphs apply, including the degree-four conclusion at unique high neighbors of cubics. Degree-four peaks too are ready.

We can therefore use [the order-nine lower bound](NINE.md) or [the order-ten lower bound](TEN.md), with two justifications for their transfers from degrees five and higher. We specify these to avoid assuming readiness there.

* A special four has just one high neighbor, strictly higher, and needs a direct payment at a low \(x\) with other neighbor in a singleton \(Z\) or a two-vertex cubic component with two low entrances. This implication uses only the lower charges and the fact \(g\le q-1\) at a four with a strictly higher neighbor. Its unique high neighbor \(b\) cannot be a peak. Insert \(xb\). A raised peak can only occur last, the new edge would give order at most five, and otherwise a new increasing step must enter \(x\). At most four vertices are possible through \(x\), then at most the special four and \(b\). Thus \(b\) is not a peak, the special four misses a higher peak and is ready, and (1) of [the structural argument](LOWER.md) applies. In particular \(b\) has degree five with \(g\ge q-1\).
* A vertex of degree five or six transferring a shortfall to its **only** neighbor of at least its own degree needs such a direct payment as well. When that neighbor has equal degree, it cannot be a peak by exactly the same insertion from the directly charged low. Thus it has a strictly higher neighbor, as required in [the transfers](DEPTH.md).

These are the only other readiness requirements. The funding counts at degrees at least five need no long path to an arbitrary peak there. The peak, bridge, rotation and branch arguments below those degrees involve peaks of degree four only. They use the low and cubic facts, the named avoidance tests, and the upper bound \(q\) on old paths. This proves the claimed densities in this case.

## At least three high peaks and maximum degree four

Here every high vertex is a peak. Every low is ready, leaves are impossible, and the preceding cubic structure holds. We show the stronger inequality \(20e\ge29n\) even though some fours may be unready.

Assign each vertex \(80d-232\). The weights at degrees two through four are \(-72,8,88\). Each four pays 22 at each lower neighbor. Its remaining budget is \(22r\), with \(r\) its degree in the graph of fours.

Each row has at least \(30\cdot5\) and pays 72 for each paired low at its ends. For isolated lows, a direct edge to a four contributes 22. At each cubic component pool its weight including the incoming payments. Here are its contributions to each incident low, counted with multiplicity.

| Cubic component | Low incidences | Contribution each |
|---|---:|---:|
| \(Z\), singleton | 2 | 15 |
| \(Y\), path of order two | 2 | 30 |
| \(M\), path of order three | 2 | 45 |
| path of order four | 2 | 60 |
| \(T\), singleton | 1 | 52 |
| other path | 1 or 2 | 72 |

Indeed a path of order \(m\) with two incidences has \(30m\) and one with a single incidence has \(30m+22\). A low cannot meet two fours by readiness. Thus the only positive remainders are as follows. The last column bounds the required order \(s\) from below at a four used for an extra payment.

\[
\begin{array}{c|rr}
 \text{inputs} & \text{remainder} & s\\\hline
 4,Z &35&6\\
 4,Y &20&5\\
 4,M &5&4\\
 Z,Z &42&5\\
 Z,Y &27&4\\
 Z,T &5&5\\
 Z,M &12&3\\
 Y,Y &12&3
\end{array}
\]

To see these thresholds raise the low \(x\). A new path must enter through one of the indicated cubic components, with at most \(2,3,4,2\) predecessors respectively via \(Z,Y,M,T\). Hence it cannot stop at \(x\), and it needs order at least \(q+1\ge9\). In the first three lines it continues directly to the four, to which we charge the entire remainder. In the last five lines it continues through at most the order of the second cubic component before reaching a four, giving the indicated thresholds in either direction.

In the last five lines consider all distinct fours adjacent to either cubic component satisfying the threshold. There are at least two. If there were just one, insert the edge from \(x\) to this four. The new edge could occur only last, giving at most six vertices. Otherwise a path must still enter the raised \(x\) from a cubic, since raising the four enables no step. The raised four could not begin the required segment of at least three fours, and undoing its raise preserves a segment beginning at another four. This contradicts uniqueness. Divide the extra bill in halves, using one incidence at each of two distinct qualifying fours.

At every four the extra cost per lower incidence is at most 42, since a cubic component has at most two low incidences. It is at most 12 for \(s\le3\) and 27 for \(s=4\). A \(T\) costs at most \(5/2\). Each lower neighbor carrying any positive extra cost has \(g\le4\).

**Effect of an unready neighbor.** If a four \(v\) has an unready equal neighbor \(b\), it cannot touch a cubic with only one higher neighbor. Indeed apply the unique-neighbor test at the cubic avoiding \(b\), then append \(b\) to the resulting prefix of order \(q-1\) at \(v\). Thus only \(T\)'s and direct low bills can cost extra at \(v\). Moreover, if every path of fours starting at \(v\) and stopping on first reaching \(b\) or avoiding \(b\) has order at most three, a direct extra bill is impossible. Insert the edge from the charged low to \(b\). The new edge gives order at most six. Otherwise, entering the raised low gives at most five vertices through it, then at most three via \(v\), including any terminal visit to \(b\). This is too few.

**Paying the extras.** At \(r=0\) no threshold can hold. At \(r=1\) with neighbor \(b\), if \(b\) is ready its order-\(q\) path needs \(v\) penultimately, so \(b\) has no other equal neighbor and \(s(v)=2\). If \(b\) is unready the preceding observation leaves at most \(3(5/2)\) to pay.

At \(r=2\) a deficit requires both lower slots positive, and \(s\ge4\). The two equal neighbors \(a,b\) of a deficient \(v\) must be adjacent. Otherwise a path of order \(q\) to one avoiding the other must use \(v\) penultimately, with at most four earlier vertices. Both \(a,b\) have internal degree at least three. For if \(a\) has only \(v,b\), a ready \(b\) needs \(v,a\) in its ending path. They attach at this level only via \(b\), so \(b\) can have no further equal neighbors and \(s(v)\le3\). An unready \(b\) leaves only \(T\) costs at \(v\) by the preceding observation, also impossible. Send half the deficit to each neighbor, at most \((2\cdot42-44)/2=20\) per share.

At \(r=4\) four shares fit within 88. At \(r=3\) one share fits since \(42+20\le66\). Suppose two deficient neighbors \(v,w\) occur at \(a\). Their other neighbors must have internal degree at least three and be adjacent to \(a\), so they are the same third neighbor \(b\) of \(a\). There cannot be a third deficient neighbor. If \(b\) is ready its path must contain \(a,v,w\), attached to the remaining fours only via \(b\). Then \(b\) has no other neighbors at this level, and the component has order four. Each share is now at most \((2\cdot27-44)/2=5\). If \(b\) is unready, the preceding observation at \(a\) applies since the only intermediate vertex before \(b\) can be \(v\) or \(w\). Its lower cost is at most \(5/2\), so both shares fit. The totals are at most \(42+2(5)=52\) and \(5/2+2(20)=85/2\) respectively, both below 66. This completes the allocation.

## Conclusion

The small-peak cases give \(2e\ge3n-5\), enough at \(n\ge42\) and \(n\ge48\), respectively, by direct comparison. The other cases have the required bounds without cutoffs. For equality take disjoint copies of [the order-nine tree block](PROOF.md) or [the explicit order-ten block](TEN-WITNESS.md). A new edge between copies works by readiness. Raise the endpoint of lower original degree in its own copy. Either it gives the target order already, or its ending path can be extended across the new edge, including in a tie.
