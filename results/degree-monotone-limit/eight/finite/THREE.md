# Integer exclusion on the line 7e − 10n = 3

Consider the case of order eight of [Žarko Ranđelović's Problem 15](https://arxiv.org/pdf/2612.26514#page=12). A path is simple and its order counts vertices. A finite simple graph is saturated if it has no path of order eight with weakly increasing degrees but has one after any missing edge is inserted and both degrees recomputed. A peak has no neighbor of strictly higher degree. A vertex is high at degree at least four.

**Claim under the structural inputs below.** With at least three high peaks and maximum degree at least five, no such graph on the line exists for
\[
 n=34,41,\ldots,118,\qquad 12D=12(718e-1025n)=12(5n+2154)/7\le4704.
\]
The [top-degree argument](THREE_TOP.md) and the [four-component argument](THREE_GROUPS.md) prove the structural hypotheses used below. The sieve permits the additional possibility of a single terminal six in place of all fives. The [triangle construction](TRIANGLE.md) realizes the next order, 125.

The method extends [the line-two proof](TWO.md), from “Lower positions and costs” onward, and its [sieve](line_two.py). O denotes the [order-eight proof](../PROOF.md). In its [finite directory](PROOF.md) we use the qualifications for at least three high peaks (including [Davoodi's Lemmas 2.1–2.2](https://arxiv.org/pdf/2612.23384#page=3)), the row insertion in NEAR, the allowances in CUBIC and the counting arguments in CLUSTERS and ALL. Their smaller cutoffs are not assumed to extend.

## Structural inputs

Write \(g,s\) for maximum increasing path orders ending and starting at a vertex. A lower position at a high vertex is a neighbor of degree below four. Its input is the maximum order ending at that neighbor and is at most \(7-s\) by concatenation. A low is a vertex of degree two. Use the following hypotheses.

* Minimum degree is two. Every low and every cubic with just one high neighbor is ready, meaning that raising just its label by one gives either a seven-path ending there or an eight-path. A cubic with one high neighbor requires that neighbor to be a four with \(g\ge6\). At input at most five, a six-path to this four can avoid the cubic and any prescribed other four-peak, by O (1). A four-peak ends a seven-path, which must include all its equal neighbors. Of two nonadjacent four-peaks one ends a seven-path avoiding the other.
* Above four are terminal fives, or just one six. Every nonpeak four has exactly one higher neighbor. The four-components are terminal peaks (\(A\)), matched pairs of peaks (\(J\) counts vertices), ordinary pairs (\(M\)), stars with three or two arms (\(S,U\)) and triangle groups (\(K\)). An end peak has just one high neighbor, a nonpeak. A pair consists of two adjacent nonpeaks of suffix three with up to two end peaks each of suffix four. Each six-path to a side uses the other side penultimately. A star has a center with \(g=5,s=3\), arms with \(g=6,s=4\) and up to two end peaks per arm of suffix five. Each six-path to an arm uses the center penultimately. A triangle group has a nonpeak joined to two mutually adjacent peaks and a nonpeak arm with two end peaks. Its ten lower positions are at peaks of suffix five.
* The paired lows occur at the ends of rows of four cubics (\(R\) rows), with inputs \(6,5,5,6\) at four-peaks. Other lows are isolated among lows. Other cubic components are paths or cycles of order at most six, each cubic having at least one high neighbor. Use \(Z\) for singleton cubics with two lows and \(Y\) for **vertices** of pairs of cubics with one low per end. Other components off rows are exceptional.
* Use O's simultaneous accounting as in CUBIC. After transfers the four budgets are \(1233r\) for a peak with \(r\) high neighbors and \(3081+1233(r-1)\) for a nonpeak. Each vertex above four retains 615 per lower position plus 2460 at a six. A row end refunds 431, an interior costs 401. The adjusted lower position caps for suffixes at most two, three and at least four are respectively \(431,1129,1827\) at peaks and \(431,1827,3223\) at nonpeaks. A direct low costs zero at suffix at most three, at most 609 at four and 1307 at five. A \(Y\) costs zero at suffix at most two, at most 683 at a peak or at a nonpeak of suffix three, and 1381 on an arm. At suffix three it can receive only the charge via its partner's low, at most \(698-15\) by O. Sum full balances of each group with its peaks. All the residuals used below add within \(12D\).

## Exceptional components

Let \(N,H,I\) count exceptional cubics and their high and low incidences. Write \(c_i\) for their number of inputs of order \(i\). The letter I in upright type denotes a component. The cost \(E\) adds across components. The table records orders **by incidence**.

| type | description | \(N,H,I\) | orders | \(E\) |
|---|---|---|---|---:|
| I | singleton with one low |1,2,1|2,2|1412|
| T | three-path with lows at both ends |3,3,2|4,3,4|1784|
| P | five-path with lows at both ends |5,5,2|6,5,4,5,6|2852|
| C | six-cycle |6,6,0|six 6's|3384|
| F | two-path with just one low |2,3,1|2,3,3|3700|
| V | four-path with lows at both ends |4,4,2|5,4,4,5|4012|

Indeed O (3) gives \(624N+1233H-1842I\). Reserve 913.5 per low incidence and refund 1293 per six-input. Add CUBIC's allowances of 215.5 per low incidence and 431 per non-six input, reduced to 401 at order five. Thus
\[
 E=624N+1233H-2540I-1293c_6+431(H-c_6)-30c_5 .
\]
The corresponding high charges are already allowed in the caps. The low allowance uses unused reserve or is charged at the high position of a covered opposite \(Z\). These calculations allow the same low at both ends. A singleton without lows costs 5616, shorter cycles at least 5571, a six-path at least 8436, a pair without lows at least 6180. Paths of orders three through five with a free end cost at least 4048.5, 5905.5, 5176.5 before the allowances, and have at least three non-six positions worth at least 401 each. Thus the complete multiset list through 4704 is
\[
 \varnothing,\ \mathrm I,\ \mathrm{II},\ \mathrm{III},\ \mathrm T,\ \mathrm{IT},\ \mathrm{IIT},\ \mathrm{TT},\ \mathrm P,\ \mathrm{IP},\ \mathrm{TP},\ \mathrm C,\ \mathrm F,\ \mathrm V.
\]
In particular the two new path types F and V and the mixed cases IP and TP cannot simply be omitted.

## Position costs and ranges

All variables are nonnegative integers. Let \(e_p\) count exceptional **two**-inputs at the peaks of pairs, stars and triangle groups together. Add \(1396e_p\) once to the following bounds, since 431 replaces 1827. Here and below the group peaks exclude hubs.

**Pairs.** Let \(h\) be the missing end peaks, hence also the number of direct lower positions on the paired nonpeaks. Among the latter let \(f,y_p,d_3,i_p\) count four-inputs, \(Y\), lows and exceptional inputs of order below four, respectively. At the \(4M-h\) end peaks let \(j\) count three-inputs, \(q\) exceptional among them, and \(d_p\) direct lows. The cost is at least
\[
 1188h+1144(j-3M)+1396f+252q+1218d_p+1144y_p+1827d_3+1396i_p .
\]
Start with \(2(4314)M+(1233-4248)(4M-h)-1827h\) using net end-peak cap \(3(1827)-1233\), then replace caps by those above.

Each side needs a direct four-input or a supplying end peak with a three-input for its five-path avoiding the other side. With no four-input, unique supplying peaks on both sides contradict avoidance between those peaks. With one, O (1) at that cubic needs two supplying peaks opposite, since the forced six-path can avoid any one peak. The costs for one and at least two four-inputs in a pair are therefore at least 1440 and 1736. Three four-inputs total require two exceptions costing at least 3568 besides these costs, impossible. For \(f=0,1,2\) require \(j\ge3M,3M-1,3M-3\), respectively. Thus the pair cost is nonnegative and at least \(1188h-640\), with the subtraction needed only with a four-input, which also requires \(E\ge1784\). Hence \(h\le3,\ j\le3M+4,\ M\le20\) by \(6M-h\le118\). Also
\[
 f+y_p+d_3+i_p\le h\le4M,\quad f\le c_4,\quad q\le\min(j,c_3),\quad j+d_p\le12M-3h .
\]

**Stars and triangles.** For stars let \(L\) count attached peaks, \(y_s,d_a\) direct \(Y\) and lows on arms, \(d_c\) direct lows on centers. Let \(d_s\) count direct lows at star and triangle-group peaks together. The bound is
\[
 384S+852U+208L+1842y_s+2614d_a+431d_c+2688K+520d_s .
\]
For \(t\) arms the center starts at \(3081+1233t\). Each arm has budget 4314 less \(2(3223)\), and each attached peak adds \(1233+3223-4248=208\). Subtract up to 431 for a two-arm center position since \(g=5\) forbids any cubic with a unique high neighbor. A triangle group gives \(2(6780)+2(2466)+2(1233)-10(1827)=2688\).

Each arm needs a different arm supplying four vertices through itself, via a direct three-input or a peak with a two-input. Without direct three-inputs, at least three distinct peaks must supply, since just two on different arms violate mutual avoidance. With a single direct \(Y\), at least two peaks on other arms are needed by O (1) at that cubic avoiding any sole such peak. No exceptional input directly on an arm fits. It costs at least \(384+2792+1412=4588\), leaving no peak or other direct three-input. Thus \(y_s\le2,d_a\le1\), and
\[
 3(S+U)-(0,1,3)_{y_s}\le L\le6S+4U-y_s-d_a,\qquad
 d_c\le U,\qquad d_s\le3L+10K .
\]
This gives at least \(1008S+1476U+2688K\), so \(S\le4,U\le3,K\le1\) suffice. The extra exceptional requirement at a two-arm center will further restrict \(U\).

**Terminals and hubs.** Let \(w_c,w_l\) count cubic and low positions above four. Set \(W=w_c+w_l\), \(B=R+c_6-A\), \(\delta=c_6-B\). Let \(y_a,d_h\) count \(Y\) and direct lows at hubs. The bound is
\[
 2460n_6+184w_c+615w_l+1724B+431(y_a+d_h)+30(2R+c_5-2J).
\]
A terminal hub needs an exceptional six-input or two row ends by O's row insertion. Thus \(B\ge0\), and replacing the 431 caps by the respective refunds gives \(-1724A+1724c_6+862(2R)=1724B\). Each matched hub needs two five-inputs by its mate's seven-path and O (1) at the first input avoiding that mate. All five-inputs go to hubs by suffix order and the row insertion. Hence \(2R+c_5\ge2J\). Each additional five-input beyond the \(2J\) saves 30 in a 431 slot. At terminals above four a cubic costs at most 431 of 615 and a low costs zero.

**Shared exceptional positions.** Denote multiplicities by \(m_i\) indexed by type. The following constraints prevent reusing positions across groups.
\[
\begin{aligned}
 w_c+U-d_c &\le 2(m_{\rm I}+m_{\rm F}),\\
 w_l &\le 2m_{\rm P},\qquad w_l+d_h\le 2(m_{\rm P}+m_{\rm V}),\\
 w_l+d_h+d_3+d_c &\le 2(m_{\rm P}+m_{\rm V}+m_{\rm T}),\qquad d_p+d_a\le Y+I,\\
 e_p&\le c_2,\qquad w_c+U-d_c+q+i_p+e_p\le c_2+c_3,\\
 j+d_p+d_s+e_p &\le12M-3h+3L+10K .
\end{aligned}
\]
Only I and the free end of F have several high neighbors. A raised isolated low needs a cubic predecessor for any new step. With a high neighbor of suffix \(s\), at least \(\min(6,7-s)\) predecessors via its opposite cubic are needed. The respective thresholds are six above four, at least five at hubs, four on paired nonpeaks and centers, and three at suffix four. The last two inequalities count lower positions by input orders and by available slots. These are necessary tests only.

## Elimination and exact table

The number of fours outside hubs is \(G\), and the number of lower positions outside hubs including those above degree four is \(P_0\). Counting those vertices and positions gives
\[
\begin{aligned}
 5n_5+6n_6&=2M+4S+3U+2K+W,\\
 G&=6M-h+4S+3U+L+6K,\\
 P_0&=12M-2h+6S+5U+2L+10K+W,\\
 X&=d_p+d_s+d_3+d_a+d_c+d_h+w_l,\\
 Y&=j-q+y_p+y_s+y_a .
\end{aligned}
\]
An end peak replacing a direct position adds two lower positions. Each low counted by \(X\) has exactly one high neighbor by readiness. The other isolated low incidences are counted at cubics. Thus \(Y\) and \(I+X\) are even. Require \(n_6=0,n_5>0\) or \(n_6=1,n_5=0\).

Subtracting the \(4R\) row inputs and all remaining non-\(Z\) inputs from \(4A+3J+P_0\) and counting degrees gives
\[
\begin{aligned}
 Z&=Z_0+3J,\qquad Z_0=4\delta+P_0-H-X-Y,\\
 n_2&=2R+Z+(Y+I+X)/2,\quad n_3=4R+Z+Y+N,\quad n_4=R+\delta+J+G .
\end{aligned}
\]
The doubled excess equation is \(-6n_2+n_3+8n_4+15n_5+22n_6=6\), whence
\[
 7J=-5Z_0-2Y+N-3(I+X)+8(\delta+G)+15n_5+22n_6-6 .
\]
Require even integral \(J\ge0\), \(Z\ge0\), and \(Z_a\ge0\) for the hub count
\[
 Z_a=4\delta+3J-y_a-d_h-\big[H-w_c-(U-d_c)-f-q-i_p-e_p\big] .
\]
The bracket counts exceptional inputs at hubs. Iterate \(\max(0,J-c_5/2,-\delta)\le R\le\lfloor118/6\rfloor\), since rows have six distinct vertices each. Check the order range and the sum of all costs including \(E\) and \(1396e_p\) against \(12D\) at the actual order. Each row added increases order by seven and both budget and bound by 60.

Run `python3 -IBO line_three.py` here. The loops through the exceptional, group and pair choices give 2189 partial tuples before choosing \(e_p,d_s,y_a,d_h,B\), solving for \(J\) and varying \(R\). In the script `extra` is \(i_p\), `da,dc,d3,dh` are \(d_a,d_c,d_3,d_h\). The following table gives all 62 order-specific tuples, compressed by row count. Every line starts at \(R=2,n=n_0\) and continues through 118 in steps of seven. Always \(J=2,A=R,B=0\), and
\[
 n_6=U=y_s=d_a=d_c=w_l=f=q=y_p=d_3=i_p=d_h=0.
\]
Thus \(X=d_p+d_s\). The last column is cost at \(R=2\). The penultimate column is \(Q=Z_a+h-f-y_p-d_3-i_p\), the number of \(Z\)'s feeding hubs or paired nonpeaks.

| \(n_0\) | exceptions | \(n_5\) | \(M,S,K,L\) | \(w_c,h,j\) | \(d_p,d_s,y_a,e_p\) | \(Y,Z,Q\) | cost |
|---:|---|---:|---|---|---|---|---:|
|118|none|2|0,2,1,6|0,0,0|0,0,0,0|0,40,6|4704|
|83|I|1|2,0,0,0|1,0,6|1,0,2,0|8,20,3|3676|
|83|I|1|2,0,0,0|1,0,7|1,0,1,0|8,20,4|4389|
|55|I|1|0,1,0,3|1,0,0|0,3,0,0|0,14,5|4164|
|118|I|2|2,1,0,3|2,0,6|0,1,0,0|6,35,6|3308|
|118|I|2|2,1,0,3|2,0,6|1,0,0,0|6,35,6|4006|
|62|I|1|0,1,0,4|1,0,0|0,1,2,0|2,16,3|4194|
|118|I|2|2,1,0,4|2,1,6|0,1,0,0|6,35,7|4704|
|97|I|2|0,2,0,7|2,0,0|0,1,0,0|0,31,6|4524|
|83|II|1|2,0,0,0|1,0,6|0,0,0,0|6,21,3|3008|
|83|II|1|2,0,0,0|1,0,6|0,0,0,1|6,21,4|4404|
|118|II|2|3,0,0,0|4,0,9|0,0,1,0|10,32,5|3991|
|118|II|2|3,0,0,0|4,0,10|0,0,0,0|10,32,6|4704|
|62|II|1|0,1,0,4|1,0,0|0,0,0,0|0,17,3|4224|

For a further test from ALL, put \(Z_s=6S+4U-L-y_s-d_a\), the \(Z\)'s on arms. Necessarily
\[
 2Q\le Y+I+2Z_s+d_s .
\]
Indeed the opposite incidence at each of these lows can be at a \(Y\), an exceptional cubic, a direct high of suffix at least five, or another \(Z\). In the last case only the opposite side can have a high neighbor of suffix at least four. It cannot be a peak by O's sole-candidate insertion, so must be on an arm. All opposite incidences are distinct. The only failure is the line with \(h=1\), where \(14>12\). The next argument also excludes that line independently.

## A singleton obstruction

In every line with exceptions choose a singleton cubic \(c\) of type I with both high neighbors at hubs or terminals above four. Indeed no exceptional position occurs directly on a nonpeak and \(e_p=0\), except for one line with two I's and \(e_p=1\), where one can choose the other singleton. In that line the one exceptional two-input away from hubs and terminals is at a pair end peak of suffix four. In particular **every** type I high neighbor has suffix at most four, and both at the chosen \(c\) have suffix at most two. All \(Y\)'s are at hubs or pair end peaks.

Let \(x\) be the low at \(c\). Raising \(x\) alone requires entry from a cubic for a new step. At most three vertices can precede \(x\), since any opposite cubic is a singleton or in \(Y\). A seven-path ending there is impossible. Continuing through \(c\) gives at most \(3+1+1+2=7\) vertices. In the other direction the path begins with \(c,x\), since the only lower neighbor of \(c\) is \(x\).

* A direct high neighbor of \(x\) would require suffix six, unavailable.
* A second type I cubic would require suffix five at one of its high neighbors, also unavailable.
* Through a \(Z\), suffix five is needed at its unique high neighbor. This fixes one possible first high vertex, a peak.
* Through \(y\in Y\), the immediate high neighbor has suffix at most four, too short. Going via the partner instead requires suffix four, again fixing just one possible first high vertex, a peak.

If there is such a candidate peak \(p\), insert \(xp\), a missing edge since both old neighbors of \(x\) are cubic. Raising \(p\) enables no step on old edges, and \(p\) can only be last. The new edge used last gives at most five vertices. Off that edge a new eight-path must still enter \(x\) from a cubic. A high continuation starting elsewhere still works with the original high labels, so cannot have been missed. But the sole possible first high vertex \(p\) now stops immediately. This contradicts saturation and excludes all exceptional lines.

## Two rows and the boundary

The sole remaining tuple has \(n=118\), \(R=A=J=2\), two three-arm stars, six star end peaks and one triangle group. The four row ends split two apiece at the terminal hubs and the four interiors two apiece at the matched hubs. Every other hub input is a \(Z\). We give the two-row obstruction from [the line-two proof](TWO.md).

Number the rows 0–5 and 6–11, terminal hubs 12,13 and matched hubs 14,15. Up to renaming within each hub type there are three pairings each of the low ends, cubic ends and cubic interiors. After inserting a missing edge among these sixteen vertices, a new eight-path must meet them. It cannot leave since all exterior neighbors are cubic at a hub. An entry from outside at a hub can be overestimated by three predecessors. The [two-row check](two.py) tests every increasing simple extension from row vertices or such hub entries with recomputed labels. Run `python3 -IBO two.py`. The first failing insertions have multiplicities
\[
 (0,2):6,\quad(0,3):6,\quad(0,4):7,\quad(0,12):6,\quad(2,15):2.
\]
Thus all 27 assignments fail. This completes the conditional exclusion.

As a positive check, keeping the same group counts but using \(R=A=3\) gives \((n_2,n_3,n_4,n_5)=(46,52,25,2)\), cost \(4704+60=4764\), and \(n=125\). The script verifies admission of this specific tuple. The graph and its saturation certificate are in [the triangle construction](TRIANGLE.md). This control makes no claim of exhaustive enumeration at 125.
