# The line 7e − 10n = 2 with at least three high peaks

Consider [Žarko Ranđelović’s Problem 15](https://arxiv.org/pdf/2612.26514#page=12), order eight. Graphs are finite and simple. An increasing path is simple with weakly increasing degrees, and its order counts vertices. A saturated graph has no increasing eight-path and has one after every missing edge insertion with degrees recomputed. We study
\[
 n=39,46,\ldots,151,\qquad 7e-10n=2,\qquad \Delta\ge5,
\]
assuming at least three peaks of degree at least four. Here a peak has no higher neighbor. Put \(D=718e-1025n=(5n+1436)/7\), so \(12D\le3756\).

**Conclusion.** Such graphs exist exactly at 137, 144 and 151 among these orders. This is a classification for the stated maximum-degree and peak assumptions only.

## Attainment

Use the construction and checker in [SHARP](SHARP.md) with parameters
\((M,S,P,J,v,b,F)=(1,2,2,2,v,0,1)\) in the **script** order, for \(v=1,2,3\). Thus there is one ordinary pair, two stars, two extra star tips, two matched hubs, \(2+v\) rows and the same number of terminal four-hubs. All four pair tips receive one paired cubic each. There are two terminal fives and more than three high peaks. This uses shorter row lists than the order-158 instance in SHARP.

Run `python3 -IBO line_two_blocks.py`. It invokes the [builder](small_witnesses.py) and verifier, checks the simple graph, connectedness and degrees, exhausts increasing paths up to order eight in the original graph, then validates an explicit simple increasing eight-path after each individual insertion with recomputed degrees. It reuses single-raise paths when the second endpoint does not interfere and searches for a new path otherwise. The counts are

| order | edges | degree counts 2,3,4,5 | insertions |
|---:|---:|---|---:|
|137|196|50,58,27,2|9120|
|144|206|52,62,28,2|10090|
|151|216|54,66,29,2|11109|

For the converse we now have \(n\le130\), hence **\(12D\le3576\)**. All inequalities below use this smaller budget.

## Inputs

O denotes the [order-eight proof](../PROOF.md), F the [finite reduction](PROOF.md). Other capitalized names denote the corresponding finite notes. We use F's section on at least three high peaks, which invokes [Akbar Davoodi’s Lemmas 2.1 and 2.2](https://arxiv.org/pdf/2612.23384#page=3), and O's structural arguments and accounting (1)–(9). We use the row insertion in NEAR, the local arguments of APEX, CUBIC and CLUSTERS, and the counting method of ALL. The extensions below do not assume their conclusions outside their stated ranges.

High means degree at least four. Write \(g,s\) for maximum increasing path orders ending and starting at a vertex. A lower input of order \(i\) is a path ending at a strictly lower neighbor, so \(i+s\le7\). A vertex is ready if raising just its label by one permits a seven-path ending there or an eight-path. Every vertex missing a strictly higher peak is ready. A ready vertex with just one higher neighbor forces a degree jump of one and \(g\ge6\) there. If the first vertex has \(g\le5\), a six-path to the higher neighbor can avoid both this vertex and any prescribed other peak of the higher degree, by O (1). Every four-peak has \(g=7\), with every equal neighbor in every such seven-path by extension. Of two nonadjacent four-peaks one has a seven-path avoiding the other.

By F the minimum degree is two, all lows (degree two) are ready, each cubic has a high neighbor, and each cubic with a unique high neighbor is ready. The latter neighbor is necessarily a four. Paired lows occur at the ends of rows of four cubics, with the row ends supplying six and the interiors five, all to four-peaks by NEAR. Other lows are isolated in the low subgraph. Other cubic components are paths or cycles of order at most six. Write \(Z\) for singleton cubics with two lows, \(Y\) for vertices of cubic pairs with a low at each end.

All costs below are in units of \(12D\). O and F give nonnegative grouped residuals within this budget. After paying 1233 per lower position a high vertex of degree \(k\) has \(3075(k-4)+1233r\) for \(r\) high neighbors. We use the further transfers and position caps of O, including its rule that a direct charge needs suffix order at least four. A direct charge is the cost remaining after any reserve on the opposite side. At degree four, write \(b,\ell,t\) for the counts of strictly higher neighbors, end peaks (four-peaks with this vertex as only high neighbor), and remaining fours.

## Highest degrees

The APEX estimates for a vertex of degree \(k\ge6\) give at least \(3075(k-4)-615k\) without direct charges, or \(1768k-10452+692r\) with one. A degree at least seven would need a direct charge and a successor also of degree at least seven, costing at least twice 2616. A directly charged six would require a suffix of four sixes. Each costs at least 848 and the two internal ones at least 1540 each, too much. Thus there is at most one six, terminal, costing at least 2460. It cannot touch a five. Indeed a five can request at most 920, and only if the six is its sole neighbor of degree at least five and its suffix has order at least five, impossible. Saving 1848 at the six already exceeds the budget.

Every five is now a peak. A five with one equal neighbor retains at least 1848 by the low insertion in LOWER, and one with at least two retains at least 1620 by O (4). An equal edge would thus have to form an isolated pair among the fives, costing at least 3696, since three times 1620 is already too much. Thus all fives are terminal too. Each unused position at a five or six (a neighbor below degree four) costs 615 before any exceptional allowances. Every higher neighbor of a four transfers 1848.

## Four-peaks of high degree

As in APEX a peak with \(r=1\) adjacent to a peak forms a matched pair. For \(r\ge3\), the residual before paying for short peaks is at least \(1233r-1827(4-r)\). A payment of 594 requires a shared neighbor of high degree two and a second adjacent payer. At most \(r-1\) payments are possible. Thus an \(r=4\) peak costs at least 3150 with a second payer costing at least 684, or 4932 without one. An \(r=3\) double payer forces a diamond with its sole remaining neighbor sharing both tips. This violates avoidance between the tips since each lower input has order at most three and only three high vertices would remain. Thus each such peak costs at least 1872 without a payment or at least 1278 with one. There are at most two.

A nonpeak four touching such a peak has \(s\ge3\). At \(g\le5\) it retains at least 1700 by O (9), since this neighbor makes no request and is not deficient. At \(g=6\), \(b=t=1\) is impossible by O (7). For \(b\ge2\) or \(t\ge3\) the bound is at least \(2984-572\) by O (6)–(8). At \(b=1,t=2\) it is at least \(-52+1188=1136\), or 2324 if neither neighbor requests payment. These bounds apply to disjoint groups since no four touching such a peak can itself be deficient.

If there is just one such peak, it has at most one nonpeak neighbor. In a seven-path ending at the peak delete the peak and look at the segment of fours. All three neighbors must occur. A neighbor with \(r=2\) must be an endpoint of the segment. Hence two are endpoints and the nonpeak is internal. It needs two further equal neighbors other than end peaks, so \(t\ge3\). At \(g\le5\) O (9) with one payment removed gives \(-840+408t+944+1188>1704\), and the other bounds suffice at \(g=6\).

With two such peaks they must both pay since \(2\cdot1872>3576\). Neither can touch a nonpeak since \(2\cdot1278+1136>3576\). They are adjacent, say \(a,b\), with common tip \(u\) and remaining peak neighbors \(v,w\) respectively. A common remaining neighbor gives the diamond. Otherwise the segment before \(a\) includes \(u,b,v\), with \(u,v\) its endpoints, so \(b\) is internal and uses \(u,w\). Thus every seven-path to \(a\) contains \(w\). Conversely a seven-path to \(w\) avoiding \(a\) would need both \(b\) and the second high neighbor of \(w\). With \(a,w\) removed the high component at \(b\) consists just of \(b,u\), impossible. This violates avoidance. Hence all four-peaks have \(r\le2\).

## Cubic allowances

Apply CUBIC through the simultaneous allowance proof only. We recall the parts needed to check its scope. An exceptional cubic component is one outside rows, \(Z,Y\). In addition to its balance after O (3), reserves of 913.5 per low incidence and refunds of 1293 per six-input, set aside 431 for each of its high incidences except six-inputs, reduced to 401 for five-inputs. Set aside another 215.5 per low incidence, either from the unused reserve or charged at the opposite covered \(Z\). These are the adjusted costs below. A terminal six works just like a terminal five at each incidence, with 2460 extra residual. The allowance proof needs no cutoff for nonnegativity. Its matched-hub argument needs five-inputs with a unique high neighbor, true after the free-end exclusions below. The estimates for excluding long free-end paths use O alone.

In detail, the raw exclusions in CUBIC cover singletons without lows, cycles shorter than six, paths of six, paths of orders three to five with a free end, and a pair with two free ends. The smallest lower bound among these is 3883.5 for order five with one free end. With the allowances, a pair with one free end costs \(2191.5+3\cdot431+215.5=3700\) and a four-cubic path with two isolated lows costs \(1917+2\cdot401+3\cdot431=4012\). This gives the following full list of possible exceptional components. Counts \(N,H,I,c_6,c_5\) are cubic vertices, high incidences, low incidences, six-inputs and five-inputs. Add rows of the table with multiplicities, allowing the empty list. Costs \(E\) are lower bounds.

| type | description | \(E\) | \(N,H,I,c_6,c_5\) |
|---|---|---:|---|
| I | singleton with one low |1412|1,2,1,0,0|
| T | path of three with two low incidences |1784|3,3,2,0,0|
| P5 | path of five with two low incidences |2852|5,5,2,2,2|
| C6 | six-cycle |3384|6,6,0,6,0|

The five-path gives input orders \(6,5,4,5,6\), the triple \(4,3,4\), including if the end lows coincide. Only types I and T can coexist with another exception, with total multiplicity at most two. All exceptional high incidences except those of I force a four with \(g\ge6\).

We use the adjusted caps of CUBIC. For \(s\le2, s=3, s\ge4\) the respective lower position caps are \(431,1129,1827\) at peaks and \(431,1827,3223\) at nonpeaks. At \(s\ge3\) an input of order three costs at most 683 at a peak and 1381 otherwise, and one of order four at most 431. A direct low costs at most 1307, at most 609 for \(s=4\) and zero for \(s\le3\). The charge via a cubic in \(Y\) vanishes at \(s\le2\). Each unused position at a five or six now leaves at least \(615-431=184\), and a direct low there leaves 615. We sum each nonpeak with its end peaks, retaining even negative net costs at the end peaks. Thus unused allowances are additive.

## Components on fours

Here are the details extending CLUSTERS. We keep its notation for groups, allowing more lower-position types and two-arm stars. Four-peaks with two high neighbors both peaks lie in isolated triangles of fours by the avoidance argument in CUBIC. Such a triangle needs four-inputs at two different vertices for seven-paths to all three. Its cost including the necessary exception is at least \(3\cdot208+2(1129-431)+1784=3804\). Thus each remaining two-neighbor peak touches a nonpeak, to which its possible deficit of 1188 can be assigned.

**Short suffixes.** At a nonpeak four \(w\) with \(s\le2\), necessarily \(t=0\). The residual bound from CUBIC is
\[
 3512b-490\ell-1724 .
\]
For \(\ell=0\) this leaves at least 1788 and forces \(b=1\). At most one type I is affordable, insufficient for the three lower positions. Indeed no cubic with a unique high neighbor can occur since there is no five-input available to give \(g(w)=6\), and a direct low would require at least five predecessors on raising it, also unavailable. For \(\ell>0\) a direct five-input would require P5 and \(\ell\le2\), costing at least \(2852+808\). Otherwise each seven-path to an end peak needs a four-input at another end peak. This forces two such positions and costs at least
\[
 318+2(1129-431)+1784=3498.
\]
Thus \(\ell=3\), and the two inputs come from T. Apply O (1) to a cubic giving one input, its peak and the other supplying peak. The six-path to the first peak avoiding both the cubic and the other peak must come via \(w\) and the third end peak. A three-input or longer there saves at least \(1129-683\), too much.

**Longer suffixes.** Now \(s\ge3\), \(t\ge1\). Use the CUBIC arm argument. At \(g=6\) the bound before refinements is
\[
 6304b+208\ell+3268t-12892. \tag{1}
\]
An arm has \(g=6,b=t=1\). Its sole other four \(p\) besides end peaks is a nonpeak with \(g(p)\ge5\), necessarily penultimate on every six-path to the arm. If \(g(p)=6\) this is a disjoint pair with \(t(p)=1\) and both suffix orders three. Each side needs a five-path avoiding its mate. If \(b(p)\ge2\) the CLUSTERS bound \(4380-572=3808\) excludes it. The same forced prefix argument for \(g=6,b\ge2,t=1\) forces a nonpeak neighbor, saving 1188 in (1) on top of at least 2984, even allowing 572 for an arm. For \(b,t\ge2\) (1) suffices directly. A vertex with \(g=6,t\ge2\) never has an arm neighbor by the pair argument.

At \(g\le5\) there is no end peak. Group the \(m\) adjacent arms here. Write \(k=t-m\), let \(a'\) count nonpeaks among those \(k\), and let \(L'\) count end peaks on the arms. The bound from CLUSTERS is
\[
 4388b+1352t-944m-5228+1188a'+208L'.
\]
For \(b\ge2\) this is at least 3956. Thus every nonpeak has just one higher neighbor. If a six exists, even one neighbor below degree four there would require type I or P5 (the latter for a direct low), too expensive with 2460. Thus it has six four-neighbors. Each misses every five, but cannot be ready by O (1) because of the jump to six. Hence there are no fives in this case.

With \(b=1\) the last bound is
\[
 -840+408t+944k+1188a'+208L'. \tag{2}
\]
If \(k=1,a'=0\), the sole other peak needs this nonpeak penultimately on its seven-path, impossible since the arms have no route onward to that peak. If \(k=2,a'=0\), the two peaks must be adjacent by avoidance, since the nonpeak cannot be penultimate and its arms cannot lead on. A seven-path to one peak ends in the nonpeak and the two peaks. Without an arm this requires a direct four-input at the nonpeak, impossible by O (1). With one arm the cost is at least \(2272+208L'\), excluding exceptions. The arm has suffix order four, and every six-path to it uses both triangle peaks since both have suffix order five and the center has no lower position. A cubic at the arm contradicts the O (1) avoidance of one triangle peak. A direct low would lose at least \(3223-609\). Hence there are two end peaks on the arm. This **triangle group** has ten lower positions, all at peaks with suffix five. Its cost is at least 2688.

At \(g=6,t=2\) both neighbors counted by \(t\) cannot be peaks. If nonadjacent, a seven-path to one avoiding the other would use the nonpeak penultimately and could not contain the target's second high neighbor. If adjacent, they form a triangle with the nonpeak. For \(\ell=0\) the seven-path needs a four-input at the nonpeak, costing at least \(-52+(3223-431)+1784\) with the exception. For \(\ell=1\) avoidance between an end peak and a triangle peak fails, since at most three high and three lower vertices are available, the nonpeak having no lower position.

At \(g=6,t=3\), (1) already gives 3216, so even one nonpeak among the three saves another 1188 and is impossible. The cases with three remaining peak neighbors, namely \(g=6,t=3\) or \(g\le5,k=3,a'=0\), cost at least 3216 by (1) or (2). No further nonpeak touching one of these peaks can fit in 360. Indeed the cases just discussed give at least 1136 for \(g=6\) with such a neighbor (one nonpeak among two saves 1188), and at least 512 from (2) for \(k\ge1\). So the three peaks must pair up among themselves since each needs another high neighbor and none can have two peak neighbors. This is impossible.

**Remaining nonpeak edges.** Outside the pair and arm cases, each endpoint of an edge between nonpeaks is in one of the following rows, by (1),(2).

| case | lower bound |
|---|---:|
| \(g\le5,k=a'=1\) | \(1700+408(t-1)+208L'\) |
| \(g\le5,k\ge2,a'\ge1\) | 3052 |
| \(g=6,t=2\), one nonpeak among those two | \(1136+208\ell\) |
| \(g=6,t=2\), two nonpeaks | \(2324+208\ell\) |

The second row is impossible with even one neighbor and the fourth with its two distinct neighbors. Two first-row endpoints require \(t=1\) at both, excluding exceptions. Their lower positions cannot be \(Y,Z\) since \(g\le5\), nor direct lows since \(s=3\) and O requires at least four with \(Y,Z\) opposite. For the first and third rows together, a seven-path to the third row's peak neighbor would need both its high neighbors. The third-row vertex has to be penultimate because the first-row vertex and its arms can only lead to end peaks or terminal higher vertices. No other possible high predecessor there can be the second neighbor of the target.

Suppose both are in the third row, say \(w,p\) with peak neighbors \(u,v\) respectively. If \(u=v\), a seven-path to it must use both \(w,p\), in succession. Each starts a suffix of order at least four through the triangle and a terminal higher vertex, so it can receive at most three earlier vertices, even via an end peak. This is too short. If distinct, \(u,v\) must be adjacent. Otherwise a seven-path to one avoiding the other has to use the incident nonpeak penultimately, and its possible high predecessors are only the other nonpeak and end peaks. None can be the target's other high neighbor. In the cycle \(u,w,p,v,u\), each starts a suffix of order at least five. Traverse all four vertices in the direction that ends at a nonpeak and append its higher neighbor. An attached end peak has suffix at least six. At most two lower vertices can enter the cycle directly, or one via an end peak, giving at most six vertices to a cycle peak. This also contradicts saturation.

Thus besides the triangle group and pairs, only stars remain, with center \(g=5,k=0\) and arms as above. A single arm requires a four-input at the center, impossible. Two or three arms give center suffix three, arm suffix four and end-peak suffix five. All other four-peaks are terminal hubs \(A\) or matched hubs \(J\).

## Lower positions and costs

We give the counts needed for an integer relaxation. Use the same letters for vertex types and counts where unambiguous. Each cost is a lower bound after the simultaneous allowances. At a lower position use the greatest input order.

**Pairs.** For \(M\) pairs put \(h\) equal to the total number of lower positions directly on the nonpeaks. There are \(4M-h\) attached end peaks with suffix four. Write \(f\) for the direct four-inputs, \(j\) for the three-input positions at end peaks, \(q\) for those among the latter from a triple T, and \(d_p\) for direct low positions at the end peaks. All other three-inputs at end peaks are \(Y\). CLUSTERS (3) gives the combined lower bound
\[
 1188h+1144(j-3M)+1396f+252q+1218d_p. \tag{3}
\]
Indeed charge 1827 at each position, reducing to 431 for a four-input or an exceptional three-input, 683 for a three-input from \(Y\) at an end peak, and at most 609 for a low at suffix four. A pair needs at least three supplying peaks if there is no four-input. Each side needs a source for its five-path avoiding the other side. Unique supplying peaks on both sides would violate mutual avoidance. With one four-input the other side needs two supplying peaks by O (1) applied to the four-input cubic, avoiding any sole supplier on the other side. With two or more four-inputs allow zero suppliers. Therefore every pair has nonnegative cost. A pair with one four-input costs at least \(1188h_{\rm pair}+252\), one with two or more at least \(1188h_{\rm pair}-640\). Each four-input needs an exception costing at least 1784, counted just once. Thus \(h\le3\), including the boundary cost 3564 for three missing peaks with no four-input. Indeed, with any four-input the exception budget leaves at most 1792, so at most one pair can have four-inputs and \(1188h-640\le1792\).

For \(f=0,1,2\) the lower bounds on \(j\) are \(3M,3M-1,3M-3\), respectively. We have \(f\le2\) since two triples would already cost 3568 and even one pair with a four-input exceeds the remaining eight. Also \(j\le3M+3\) by (3).

**Stars.** Let \(S,U\) be the numbers of three-arm and two-arm stars and \(L\) the total number of attached end peaks. Let \(y_s\) count direct \(Y\) positions on arms. The CLUSTERS star calculation gives
\[
 384S+(1283-431)U+208L+1842y_s. \tag{4}
\]
Here 3223 is allowed per direct arm position, 1827 per position on an end peak. The group's initial bound for \(t\) arms is \(3081-899t\) before allowing a possible center position, plus 208 per end peak. A center position costs at most 431 since it cannot be a cubic with a unique higher neighbor and its suffix order is three. A direct three-input on an arm costs at most 1381, and an exceptional there would save 2792 on top of its own exception cost, impossible. Thus all direct three-inputs are \(Y\) and at most one occurs.

As in CLUSTERS each arm needs a different arm supplying four vertices through itself, via a direct three-input or a peak with a two-input. Without direct three-inputs, at least three distinct supplying peaks are necessary, since two on different arms would violate avoidance for that pair. With one direct three-input the other arms need at least two supplying peaks by O (1) at the cubic giving it, avoiding any sole supplier. Therefore
\[
 3(S+U)-y_s\le L\le6S+4U.
\]
No direct low on an arm is possible since it saves at least \(3223-609=2614\) beyond the minimum 1008 for a three-arm star, and still more in total on a two-arm star. A direct low at a two-arm center would need T or P5 opposite, since at least four vertices must precede it when raised. This would cost at least \(1283+624+1784>3576\), using zero charge there. Thus a two-arm center requires type I. There can be at most one such star, since two would cost at least \(2(1283-431+624)+1412\). We have \(S\le3\).

Write \(K\le1\) for the triangle groups and \(d_s\) for direct lows at the peaks of triangle groups and stars together. Add \(2688K+520d_s\) to (4), since the peak positions have cap 1827 and a direct low costs at most 1307.

**Terminals and hubs.** Write \(W\) for the total number of positions below degree four at the fives and six. There are at most two per singleton I, plus at most one in case P5. Indeed a direct low here requires P5, and each such incidence costs 615, while an exceptional cubic costs at least 184. All cubics except I have a unique higher neighbor. Consequently the terminal contribution is at least \(2460n_6+184W\). In case P5 all \(W\) positions must be direct lows. Two such positions would cost \(2852+2\cdot615=4082\) including P5.

Let \(R\) count rows, \(A,J\) the terminal and matched four-hubs, and put \(B=R+c_6-A\). Each terminal hub needs an exceptional six-input or at least two row ends by O's row insertion. All six-inputs go to these hubs. Thus \(B\ge0\). The total residual at these hubs is at least \(1724B\), by allowing 431 per position and replacing that charge by a refund of 431 at each row end and 1293 at each exceptional six-input. Each matched hub needs two five-inputs, by O (1) applied to the first and its mate as in CUBIC. These cost at most 401 each, so its budget 1233 leaves 431 for the remaining position and \(2J\le2R+c_5\). Let \(y_a\) count \(Y\) at either kind of hub. These cost zero, adding \(431y_a\) to the hub residual.

## The integer count

Let \(X\) count all lows with a high neighbor. Each such low has just one high neighbor since raising it needs an incoming step from a cubic. Let \(y_p\le h-f\) count \(Y\) directly on the nonpeaks of pairs. Write \(p_5\) for the indicator of P5 and \(a,t\) now for the numbers of I and T. Necessarily
\[
 \begin{aligned}
 5n_5+6n_6&=2M+2K+4S+3U+W,\\
 d_p+d_s+p_5W&\le X\le d_p+d_s+h+2p_5,\\
 Y&=j-q+y_a+y_p+y_s,\qquad 2\mid Y,\qquad 2\mid I+X.
 \end{aligned}
\]
Indeed direct lows outside the counted peaks and pair positions can occur only at hubs or terminals, requiring a five-path exception by the suffix bound. The parity conditions count cubic pairs and isolated low incidences. Terminal counts are either \(n_6=1,n_5=0\) or \(n_6=0,n_5\ge1\).

The budget test is
\[
\begin{split}
 E+2460n_6+184W+2688K+520d_s+384S+852U+208L+1842y_s\\
 {}+1188h+1144(j-3M)+1396f+252q+1218d_p+431y_a+1724B\le3576.
\end{split}
\]
Use the ranges above with all counts nonnegative, \(M\le25\) since \(6M-h\le130\), \(W\le2a+p_5\), \(h\le4M\), \(f\le\min(h,2,2t+p_5)\), \(q\le\min(t,j)\), \(j+d_p\le12M-3h\), \(d_s\le3L+10K\), and \(y_s+L\le6S+4U\).

Put \(\delta=c_6-B=A-R\). Count the four-vertices outside the hubs and the lower positions outside the hubs, respectively, by
\[
 G=6M-h+6K+4S+3U+L,\qquad
 P=12M-2h+10K+6S+5U+2L+W.
\]
For example replacing a direct arm position with an end peak adds two lower positions. Subtracting the \(4R\) row inputs from all positions gives
\[
 \begin{aligned}
 Z&=Z_0+3J,\qquad Z_0=4\delta+P-H-X-Y,\\
 n_2&=2R+Z+(Y+I+X)/2,\qquad n_3=4R+Z+Y+N,\\
 n_4&=R+\delta+J+G.
 \end{aligned}
\]
In particular \(-6n_2+n_3+8n_4+15n_5+22n_6=4\) eliminates \(R\) and gives
\[
 7J=-5Z_0-2Y+N-3(I+X)+8(\delta+G)+15n_5+22n_6-4.
\]
Require even integral \(J\ge0\), \(Z\ge0\). The smallest possible row count in this relaxation is \(R_0=\max(0,J-c_5/2,-\delta)\), with each additional row increasing the order by seven.

Run `python3 -IBO line_two.py` to check the small arithmetic table. It loops over the exceptions and group counts, then over \(y_a,X,B\), computes \(J\) by the displayed equation, and keeps orders at \(R_0\) of at most 130. There are 1111 partial tuples before these last three loops and exactly the following survivors. In all three, \(n_5=2,J=R_0=2,B=0\), and \(n_6,K,U,h,f,q,y_s,y_p,d_p\) vanish.

| minimum order | exception | \(M,S,L\) | \(j,y_a\) | \(d_s,X,W\) | \(Y,Z\) | budget used |
|---:|---|---|---|---|---|---:|
|123|I|2,1,4|6,0|1,1,2|6,37|3516|
|130|none|1,2,8|3,1|0,0,0|4,42|2863|
|130|none|1,2,8|4,0|0,0,0|4,42|3576|

### The singleton

In the first row, both high neighbors of the singleton cubic \(c\) are terminal fives since \(W=2\). Let \(x\) be its low. On raising \(x\) it can have at most three predecessors via the opposite side, or only \(c\) via this singleton. Thus it needs an eight-path using a newly enabled cubic step into \(x\). Continuing through \(c\) has suffix at most two including \(c\), too short. A direct high on the other side would require suffix at least six, unavailable. If the other side is \(Z\) it requires suffix five at its high neighbor, which can only be a star end peak. If the other side is \(Y\), it cannot reach a high suffix of five immediately, since here every \(Y\) is at a pair end peak. It must use its partner then the partner's pair end peak. Thus in either case there is at most one possible first high vertex, a peak. Insert the edge from \(x\) to that peak. The peak's raise enables no other old step, makes it last if used, and the new edge used last has too short a prefix. No eight-path is possible. This excludes the entire first row for any row count.

### Two rows

In the last two cases \(R=2\) is forced by the order bound, and \(A=J=2\). The four row ends split two apiece at the two terminal four-hubs and the four interiors two apiece at the matched hubs. All four row lows are paired. Every external input at a hub has order at most three, coming from \(Z,Y\). Thus the two-row test from SHARP applies verbatim. For clarity, number the two six-vertex row paths 0–5 and 6–11, the terminal hubs 12,13 and the matched pair 14,15. Each of the three partitions into pairs (lows, ends, interiors) has three possibilities up to names, giving 27 candidate assignments, allowing even the forbidden pairing of the two lows of one row. An eight-path after an insertion within these vertices must meet them. It cannot leave via a hub because all external neighbors are cubic. Its entry via a hub can be overestimated by allowing three fictitious predecessors. Test all simple increasing extensions from each row vertex or from such a hub prefix with full raised degrees. Run `python3 -IBO two.py` from this directory. The [test](two.py) checks all 27 assignments and reports the first failed insertion with multiplicities
\[
 (0,2):6,\quad(0,3):6,\quad(0,4):7,\quad(0,12):6,\quad(2,15):2.
\]
Every assignment fails, finishing the exclusion through order 130. No conclusion on the other maximum-degree or peak regimes is needed here.
