# Three actions suffice in the presence of a conformist

## Questions and answers

The source is Yuki Goto and Yoshio Sano, [*The fashion game on complete multipartite graphs*, arXiv:2612.25267v1](https://arxiv.org/abs/2612.25267v1), especially [§4, printed p. 11](https://arxiv.org/pdf/2612.25267v1#page=11). Their [Proposition 3.9, pp. 6–7](https://arxiv.org/pdf/2612.25267v1#page=6) already gives an \(n^{O(k)}\) algorithm by fixing all global color totals, enumerating local color counts and then testing intervals for the conformist counts. Their [Theorem 2.6](https://arxiv.org/pdf/2612.25267v1#page=3) bounds the number of colors used **by conformists** at positive thresholds. Their [Theorem 3.10 and Proposition 3.12](https://arxiv.org/pdf/2612.25267v1#page=7) give the floor, parity refinements and a sharp example. The first question in §4 requests a criterion distinguishing the nonpositive values for at least three parts outside the cocktail party case. The last question asks about computation when \(k\) is part of the input.

* **Nonpositive utility.** Theorem 1 below bounds the total number of colors needed. Theorem 2 gives an exact interval criterion for the nonpositive trichotomy, with at most three scalar total tests per choice of local labels. It works also for variable \(k\). Three colors are necessary in general even under the nonpositive promise.
* **Beyond that promise.** Whenever a conformist is present, \(u_k=u_{\min(k,3)}\). This includes hybrid instances with rebel-only parts. The full utility on this class is polynomial-time computable for variable \(k\) in the explicit-graph input model.
* **Equal parts with all players rebels.** The whole-part lower bound in [Proposition 3.14](https://arxiv.org/pdf/2612.25267v1#page=8) can be strict, as earlier examples show. Prior work already treats three actions on equal parts and the value for the entire divisor subfamily with \(r=m\). Theorem 3 gives a general lower bound on defect, an infinite family with exact defect, and the equality structure of the unrounded bound. Section 4 of Goto–Sano discusses known cases and a related conjecture. It does not assert the universal equality.
* **Variable number of actions.** Theorem 4 gives a sharp sufficient condition under which all optimal all-rebel profiles must keep parts intact. Theorem 5 shows that the all-rebel threshold problem is NP-complete when \(k,t\) are input, even for nearly equal part sizes. The hard instances have a positive decision threshold. These results give the explicit-graph complexity split in §4. The general positive value on unequal all-rebel parts remains without a closed formula.

Use \(m\ge3\) nonempty parts, sizes \(n_a=c_a+r_a\) with conformist and rebel counts \(c_a,r_a\), total \(n\), and degrees \(d_a=n-n_a\). In a profile with at most \(k\ge2\) colors, a conformist with \(b\) same-color neighbors gets \(2b-d_a\) and a rebel gets \(d_a-2b\). A threshold \(t\) is feasible if every vertex can get at least \(t\) simultaneously. The maximum feasible integer threshold is \(u_k\).

## Theorem 1. Compression to three colors

**If there is at least one conformist, any feasible integer threshold \(t\ge-1\) can be realized with at most three colors.**

Call a color *active* if it is used by a conformist. Every such use in part \(a\) requires at least \((d_a+t)/2\) vertices of that color outside \(a\).

### A part has conformists of two different colors

Take such a part \(a\). At most \(-t\) outside vertices have neither color, so \(t\le0\). All colors confined to \(a\) contain only rebels since \(d_a\ge2\). If at most two colors appear outside \(a\), merge all confined colors into one new color, leaving all payoffs unchanged.

In the remaining case \(t=-1\) and exactly three colors occur outside \(a\), with outside counts \((d_a-1)/2,(d_a-1)/2,1\). A rebel in \(a\) can use any of these three colors. We can redistribute all confined rebels among them while keeping every outside rebel at or above the threshold.

Write \(E_i\) for the outside count of color \(i\) and \(s_{bi}\) for its count in part \(b\ne a\). Outside rebels allow up to
\[
U_i=\min_{b\ne a\ \mathrm{with\ a\ rebel\ of\ color}\ i}
\left(\left\lfloor\frac{d_b+1}{2}\right\rfloor-E_i+s_{bi}\right)
\]
vertices of color \(i\) in \(a\), with an empty minimum infinite. These caps already accommodate the present counts. If all are finite, choose a minimizing part for each. If two choose the same part \(b\), their caps sum to at least \(d_b-(d_a-n_b)=n_a\), since at most \(d_a-n_b\) vertices lie outside both parts. If the three parts are distinct, their sizes sum to at most \(d_a\), whence
\[
\sum_i U_i\ge (3n-d_a)/2-d_a=3n_a/2.
\]
There is enough integer slack for all confined rebels. Outside conformists can only gain, and the original vertices in \(a\) that keep their colors are unaffected.

### Each part uses at most one color on its conformists

Three active colors would have witnesses in three different parts. Each witnessed color has total at least \(1+(d_a+t)/2\), so their combined total would be at least \(n+3+3t/2>n\). Thus there are at most two active colors.

**Two active colors.** Let witnesses be in parts \(a,b\). Merge all inactive colors into one fresh color. For any part \(j\), it is enough that at least \((d_j+t)/2\) of its outside vertices use active colors. This follows directly from a witness for \(j=a,b\). Otherwise the combined active total is at least
\[
2+(d_a+d_b)/2+t\ \ge\ 2+(n+n_j)/2+t.
\]
Subtracting \(n_j\) proves the required bound since \(t\ge-1\).

**One active color.** Let \(x\) be its total, \(s_j\) its count in part \(j\), and \(y_j=n_j-s_j\) the remaining count. All remaining vertices are rebels. If each remaining vertex sees at least \(t\) active neighbors, two fresh colors suffice. Indeed, in a maximum cut of the graph induced by the remaining vertices, each vertex has at most half its remaining neighbors on its own side, by the single-vertex flip test. Its payoff is at least its number of active neighbors. This settles \(t\le0\).

Let \(t>0\) and take a conformist in part \(a\). A part with an active conformist contains no active rebel, because their payoffs would be opposite. First try coloring the remaining vertices of \(a\) with one fresh color and all remaining vertices outside \(a\) with a second. Put \(Y=\sum_{j\ne a} y_j\le(d_a-t)/2\), by the conformist constraint. If this fails, some part \(b\ne a\) with \(y_b>0\) has
\[
(d_b-t)/2 < Y-y_b\le(d_a-t)/2-y_b.
\]
Thus \(n_b>n_a+2y_b\), equivalently \(s_b>n_a+y_b\). Part \(b\) cannot have a conformist, since then all its nonactive neighbors together number at most \((d_b-t)/2\). Its active vertices are rebels. Comparing their constraint with that in \(a\) gives
\[
x-s_b\le(d_b-t)/2,\qquad x-s_a\ge(d_a+t)/2,
\qquad s_b\ge s_a+t+(n_b-n_a)/2>t.
\]
Every remaining vertex outside \(b\) therefore sees more than \(t\) active neighbors. If \(x-s_b\ge t\), use the maximum cut above. If all active rebels are in \(b\), change the rest of \(b\) to the active color. The active rebels there see the same outside counts, all conformists weakly gain, and the remaining vertices see at least \(s_b>t\) active neighbors. Again a maximum cut works.

Otherwise \(w=t-(x-s_b)>0\) and there is another part \(c\ne b\) with an active rebel. Comparing \(c\) with \(a\) as above gives \(n_a\ge2t+2s_a+n_c-2s_c\). Since \(n_c\ge s_c\), \(s_a\ge1\) and \(s_c\le x-s_b=t-w\), we obtain
\[
s_b-t> n_a+y_b-t\ge w+2+y_b. \tag{1}
\]
Let \(M=\sum_{j\ne b}y_j=d_b-(x-s_b)\ge w\), since feasibility implies \(d_b\ge t\). Choose \(W\) from \(w,w+1\) with \(W\equiv M\pmod 2\), so \(1\le W\le M\). Split the remaining vertices outside \(b\) between two fresh colors with total difference \(W\) and part differences \(-1\le\delta_j\le W\). To do this, if at least \(W\) of these row sizes \(y_j\) are odd, give the odd rows differences \(\pm1\) summing to \(W\), and the even rows difference zero. Otherwise start with differences zero or one by parity, and increase in steps of two up to the row sizes until reaching \(W\).

Put all \(y_b\) remaining vertices of \(b\) on the smaller side. Each gets payoff \(x-s_b+W\ge t\). For a remaining vertex of part \(j\ne b\), the absolute difference of its two fresh-color neighbor counts is
\[
|W-\delta_j-y_b|\le W+1+y_b\le w+2+y_b<s_b-t.
\]
It has at least \(s_b\) active neighbors, so its payoff is at least \(t\). This completes the proof.

Finally \(u_2\ge-2\) by [Goto–Sano, Theorem 3.10](https://arxiv.org/pdf/2612.25267v1#page=7). Split each part as evenly as possible in two colors and orient the odd parts so the global difference has magnitude at most one. The outside differences then have magnitude at most two. This handles the only smaller optimum, and proves \(u_k=u_{\min(k,3)}\) whenever there is a conformist. For all rebels a maximum cut attains at least zero. In particular, the same compression at thresholds \(0,-1\) holds without any type assumption.

## Theorem 2. A criterion using only integer intervals

Set \(q=\min(k,3)\). For \(t\in\{0,-1\}\) perform the following finite test \(F_t\). It also works at every positive \(t\) when a conformist is present or when \(k=2\). By color symmetry, try all nonincreasing nonnegative integer totals \(X_1,\ldots,X_q\) summing to \(n\).

For part \(a\) and color \(i\), form
\[
A_{ai}=X_i-\lceil(d_a+t)/2\rceil,\qquad
B_{ai}=X_i-\lfloor(d_a-t)/2\rfloor.
\]
A positive cell count \(v\) allows a conformist exactly when \(v\le A_{ai}\) and a rebel exactly when \(v\ge B_{ai}\), since the same-color outside count is \(X_i-v\).

For each row choose one of at most \(4^q\) patterns independently. A pattern gives each cell one of the following labels and intervals. Intersect all intervals with \([0,n_a]\), discarding empty choices.

| Label | Meaning | Integer interval |
|---|---|---|
| \(0\) | empty | \([0,0]\) |
| \(C\) | assigned only conformists | \([1,A_{ai}]\) |
| \(R\) | assigned only rebels | \([B_{ai},n_a]\cap[1,n_a]\) |
| \(F\) | either type allowed | \([B_{ai},A_{ai}]\cap[1,n_a]\) |

A row has sum \(n_a\). Its \(C\)-labeled cells must sum to at most \(c_a\), and its \(R\)-labeled cells to at most \(r_a\). These two conditions suffice to fill the \(F\) cells with the remaining types in any order. Each condition is a bound on a subset of at most three coordinates. A singleton gives an upper bound, and a subset missing one coordinate gives a lower bound on that coordinate by complementation. Empty and full subsets are constant checks. Thus both conditions just tighten the cell intervals.

Write the resulting endpoints as \(l_i,h_i\) within this row. Reject any \(l_i>h_i\) or \(\sum l_i>n_a\) or \(\sum h_i<n_a\). The exact individual minima and maxima under the row sum are
\[
L_{ai}=\max(l_i,n_a-\sum_{j\ne i}h_j),\qquad
H_{ai}=\min(h_i,n_a-\sum_{j\ne i}l_j).
\]
These follow since sums of integer intervals fill every intermediate integer.

**The test succeeds if and only if some totals and some choice of one surviving pattern per row satisfy the independent scalar inequalities**
\[
\boxed{\qquad\sum_a L_{ai}\le X_i\le\sum_a H_{ai}\quad(1\le i\le q).\qquad} \tag{2}
\]
For fixed totals and labels, (2) avoids a search over row count vectors. Direct enumeration of all label sequences can be exponential. The polynomial algorithm below processes the rows successively. Discrete pattern choices matter. For instance with \(q=2,t=0\), equal global totals and a part of size ten with one conformist, the local first-color counts can be \(1,5,9\) with gaps.

**Proof of sufficiency.** For fixed patterns, subtract the cell lower bounds \(l_{ai}\) from supplies and demands. Send each residual row supply to the colors with arc capacities \(h_{ai}-l_{ai}\), and require the residual color demands. The integral max-flow min-cut theorem gives an integer solution exactly when for every color subset \(I\)
\[
\sum_{i\in I} X_i\le
\sum_a \min\!\left(\sum_{i\in I}h_{ai},\ n_a-\sum_{i\notin I}l_{ai}\right).
\]
Indeed each row can contribute at most its residual supply or the summed residual arc capacities into \(I\), whichever is less. These are precisely the minimum cut bounds obtained by choosing the cheaper side for each row. Residual demands are nonnegative by (2). For singleton \(I\) this is the upper inequality of (2). For its complement it is the lower inequality. The empty and full subsets are automatic. Because \(q\le3\), there are no more cuts. After filling the cells, assign types as above. Necessity follows by labeling each occupied cell according to its actual types and using its row extrema. Theorem 1 licenses restricting the number of colors to \(q\).

Under the promise \(u_k\le0\) the answer is therefore
\[
u_k=\begin{cases}
0 & F_0,\\
-1 & \neg F_0\ \text{and}\ F_{-1},\\
-2 & \neg F_{-1}.
\end{cases}
\]
For two colors there is a shorter version. For each first-color total \(X\), put \(D=2X-n\). In part \(a\) the possible first-color counts are precisely the integers \(v\in[0,n_a]\) with
\[
|D+n_a-2v|\le -t,
\quad\text{or}\quad
v=c_a,\ D+n_a-2v\ge t,
\quad\text{or}\quad
v=r_a,\ D+n_a-2v\le -t .
\]
Indeed the two possible payoffs are \(D+n_a-2v\) and its negative. If only one is permitted it forces the corresponding type assignment. Test membership of \(X\) in the sum of these one-dimensional sets.

To remove the promise, first test \(t=1\). With a conformist or two colors, use the criterion above. If all players are rebels and \(k\ge3\), choose a dedicated color for a whole part and take a maximum cut with two other colors on the remaining vertices. No vertex there has more neighbors on its own side than across the cut, and the dedicated part adds at least one to its payoff. Players in the dedicated part earn their degrees. Thus the answer at one is positive in this last case.

### Sharpness within the nonpositive range

[Goto and Sano, Example 3.6(b)](https://arxiv.org/pdf/2612.25267v1#page=5) at \(s=3\) already use \(K_{1,3,4}\) with one conformist in the last part and rebels everywhere else. Their optima are \(1\) for two colors and \(2\) for three or more. Changing two rebels in the last part into conformists gives a strict improvement within the nonpositive range.

Take \(K_{1,3,4}\) with \((c_1,c_2,c_3)=(0,0,3)\). Use colors \(A\mid ABB\mid ABBC\), the final \(C\) denoting the lone rebel of the last part. The minimum is zero. A positive threshold would force all three conformists to use one color and at least three outside vertices to support it, including a rebel from the part of size three. This rebel would see three or more matches out of five, a contradiction. In any two-color profile attaining zero the four vertices outside the last part must split \(2+2\), since a larger side forces the same contradiction. The part of size three now uses both colors, so each of its two outside color counts is at most two, impossible since they sum to five. Conversely a balanced split of every part with global difference zero gives minimum at least \(-1\). Hence \(u_2=-1\) and \(u_k=0\) for \(k\ge3\).

### Polynomial evaluation

One may use Goto–Sano's fixed-color dynamic program after Theorem 1. More explicitly, the row intervals give an \(O(mn^4)\) arithmetic-operation threshold test using \(O(n^2)\) working words of \(O(\log n)\) bits each. Charge separately for reading the input, including the encoded lengths of \(k,t\). Outside \([-n,n]\) the threshold decision is immediate. There are \(O(n^2)\) triples of totals, requiring \(X_3=0\) when \(k=2\). For each triple store Boolean reachability of the first two partial column sums, since their sum with the third is fixed by the processed row sizes. For each surviving pattern convolve this Boolean grid with its row interval indicator. Finish the signed sum for each pattern before testing for a positive count. Take the Boolean union of the resulting grids to process the next row. The following detail gives \(O(n^2)\) work per pattern.

Subtract the three lower endpoints. The remaining row consists of nonnegative triples with fixed sum \(D\) and three upper bounds. Inclusion-exclusion on exceeding each bound gives at most eight shifted copies, with signs, of triangles \(p,q\ge0,\ p+q\le D'\). For an exceeded bound \(b_i\) subtract \(b_i+1\) from the available sum and shift coordinate \(i\) by that amount. Skip negative \(D'\). For the previous grid \(P\), extended by zero, its convolution \(Q\) with a triangle of radius \(d=D'\) satisfies
\[
Q(i,j)-Q(i-1,j)
=\sum_{v=0}^d P(i,j-v)-\sum_{v=0}^d P(i-d-1+v,j-v).
\]
Both sums use constant-time differences of vertical and antidiagonal prefix sums. Start with \(Q(-1,j)=0\). Counts have \(O(\log n)\) bits since \(P\) is Boolean and the number of patterns is bounded. Binary search on integer thresholds gives \(O(mn^4\log n)\) arithmetic operations for the full utility whenever a conformist is present. The bound is polynomial in the number of vertices. Compressed part counts can have much smaller bit length.

## Theorem 3. A defect bound and its equality cases for equal parts

For \(k<m\) and \(m\) equal parts of size \(s\), let \(D_k\) minimize the maximum same-color degree. All-rebel utility is \((m-1)s-2D_k\). For \(m/2\le k<m\) we have
\[
D_k\ge\left\lceil s(3/2-k/m)\right\rceil.
\]
The claim is immediate for \(D_k\ge s\). If \(D_k=h<s\), [Lan and Lin, Lemma 2.1](https://arxiv.org/pdf/2106.07398#page=4) bound the mass of a color supported in \(q\ge2\) parts by \(h+\lfloor h/(q-1)\rfloor\). Indeed summing the defect constraints gives mass at most \(qh/(q-1)\), and each cell has size at most \(h\). A private color, used in just one part, has mass at most \(s\). Thus \(h>s/2\), since \(k<m\). Set \(z=s-h\) and assign each cell of size \(v\) weight \(f(v)=\min(v,(v+z)/2)\). First remove the rows touched by private colors and those private colors. For every remaining row all cells are at most \(h\), so its total weight is at least \(f(h)+f(z)=s/2+z\). Indeed, if at least two cells have size at least \(z\), sum \(2f(v)=v+\min(v,z)\). Otherwise the cells apart from the largest sum to at least \(z\) and the same inequality follows, also when all are below \(z\).

Each nonprivate column has weight at most \(s\), even before discarding rows. If \(qz\ge s\), this follows from its mass bound. If \(qz\le s\), its weight is at most \((qh/(q-1)+qz)/2\le s\), since the last inequality reduces to \((q-2)(qz-s)\le0\). Removing \(p\) private colors deletes at most \(p\) rows, hence \((m-p)(s/2+z)\le(k-p)s\), giving the claimed inequality.

For every even \(m\) and divisor \(r\ge3\) of \(m\), let \(k=m/2+m/r\). Then
\[
D_k=\lceil (r-1)s/r\rceil.
\]
Pair the parts and use one distinct color per pair on \(h=\lceil(r-1)s/r\rceil\) vertices of each part. Independently group the parts into blocks of \(r\), with one fresh color per block on the remaining \(s-h\) vertices of each part. The two defects are \(h\) and \((r-1)(s-h)\le h\). This meets the bound, improving strictly on the whole-part defect \(s\) for every \(s\ge r\). The value for \(r=m\) is already covered by Hoogendijk, as detailed below.

**Equality structure.** Suppose \(m/2<k<m\) and the unrounded bound \(h=s(3/2-k/m)\) is attained. Then \(0<z<s/2\). The inequality with \(p\) above forces \(p=0\), and all \(k\) columns must have weight exactly \(s\), with every row of weight \(s/2+z\). A column of support \(q\) attains equality only if \(q=2\) or \(qz=s\), and in both cases its mass must be \(qh/(q-1)\). Therefore all its positive cells have size \(h/(q-1)\), by equality in the sum of the same-color degree constraints. The two possible sizes are \(h\) and \(z\). A row with only \(z\)'s has weight \(s>s/2+z\), and a row cannot have two copies of \(h>s/2\). Every row thus has exactly one \(h\) and one \(z\). It follows that \(m\) is even, \(r=s/z\ge3\) is an integer dividing both \(m\) and \(s\), and every optimizer has the pair and block form above, up to relabeling and choices of vertices within each part. Conversely these divisibilities and \(k=m/2+m/r\) give unrounded equality by the construction.

### Attribution and scope

* [Tomasz Hoogendijk, The all-rebel fashion game with three actions and equal parts](https://github.com/TomaszHoogendijk/lean-proofs/blob/05ac636011a59e75fdf4ffab8bad7e5014272fb1/fashion-game-palomar/README.md) covers the equal-part three-action optima. His [saving criterion](https://github.com/TomaszHoogendijk/palomar-proofs/blob/271324e2a6a9504aea31e4d2aa09df4b786041e6/fashion-game-palomar/Solution.lean#L15-L19) for \(m+2=k(R+1)\) at \(R=1\) gives the entire \(r=m\) value in Theorem 3. For saving \(\delta>0\) the rounding variable is \(\lceil\delta/R\rceil=\delta\), so divisibility is automatic and the test reduces to \((2k-2)\delta\le s\). Thus \(D_k=s-\lfloor s/m\rfloor\). This includes prior use of the two-color mass inequality for split equal parts.
* The [earlier four-part result of ElonSG](https://the-omega-institute.github.io/trureturing-mdbook/Problems/goto-sano-four-part-all-rebel.html) already gives a strict improvement over the whole-part grouping for \(m=4,k=3,s\ge4\), proving \(D_3=\lceil3s/4\rceil\). Its [proof](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.html) uses row and column supports and a paired construction. For example, \(s=4\) gives utility \(12-2\cdot3=6\), while the whole-part grouping gives \(4\). The weighted bound, equality family and rigidity statement above extend that case.
* [Goddard and Xu, *Colorings with Fractional Defect*, §3.3, Conjecture 2, printed p. 8](https://arxiv.org/pdf/1702.01442#page=8) use a fractional model. An ordinary coloring is a fractional coloring concentrated on one color at each vertex, so a strictly smaller ordinary defect also contradicts the proposed fractional value. The earlier four-part witness already gives such a contradiction, as recorded in the [Lean4Human account](https://github.com/lean4human/L4H-20261218-211219-7DD8-EqualPartMultipartiteFractionalDefect/blob/571bc66fc6ebfc40f50f1e50cee0fc607ea42422/README.md). The ordinary lower bound here does not transfer to their fractional model.
* [Lan and Lin, *On t-relaxed coloring of complete multi-partite graphs*, Theorem 2.4 and the remark on printed p. 5](https://arxiv.org/pdf/2106.07398#page=5) give the lower bound \(\chi_h\ge\lceil ms/(2h)\rceil\) in the equal-size range \(s<2h\). In the range \(s/2<h<s\) the weight proof gives \(\chi_h\ge\lceil m(3/2-h/s)\rceil\) (trivial if \(\chi_h=m\)). Before rounding this is stronger, since \(3/2-x-1/(2x)=(2x-1)(1-x)/(2x)>0\) for \(1/2<x<1\).
* The comparison was focused on the cited sources, searches by title and identifier, hybrid and nonpositive fashion utility, and relaxed or defective coloring of complete multipartite graphs. No priority claim is made. The equal-part bound does not determine all balanced optima.

## Theorem 4. Rigidity for nearly equal all-rebel parts

Let \(m=kq\), let \(S=\max_a n_a\), and let \(E=mS-n\) be the total shortfall from equal sizes. If \(E<S\), every optimal profile keeps each part monochromatic and gives exactly \(q\) parts to each color. Consequently the block lower bound of [Goto–Sano, Proposition 3.14](https://arxiv.org/pdf/2612.25267v1#page=8) is exact here. More explicitly,
\[
u_k=n-\min_{\mathcal P}\max_{B\in\mathcal P}
\left(2\sum_{a\in B}n_a-\min_{a\in B} n_a\right),
\]
where \(\mathcal P\) partitions the parts into \(k\) blocks of \(q\) parts each.

**Proof.** An arbitrary partition into blocks of \(q\) parts attains at least \(n-(2q-1)S\), by using one color per block. Indeed, for a player in a part of size \(a\) the subtracted amount is \(a\) plus twice the total size of the other parts in its block. Consider any profile attaining this threshold or better. Write \(H=(2q-1)S\). A color of total size \(X\) occurring \(v>0\) times in a part of size \(a\) meets the threshold \(n-H\) there exactly when
\[
2X\le H+2v-a. \tag{3}
\]
In particular every color has \(X\le(H+S)/2=qS\). If two colors meet a common part, summing (3) for their cells gives \(X_i+X_j\le H\), since their cell sizes sum to at most \(a\). But
\[
X_i+X_j\ge n-(k-2)qS=2qS-E>(2q-1)S.
\]
Thus each part is monochromatic. Any \(q+1\) parts have combined size at least \((q+1)S-E>qS\), so every color has exactly \(q\) parts. In a block the smallest part gives the minimum payoff, proving the formula.

**Sharpness of rigidity.** At \(E=S\) take \(k=3\) and sizes \(S,S,S,S,S/2,S/2\), with \(4\mid S\). Give the first two parts one color and split each other part evenly across the remaining two colors. The minimum payoff is \(2S\). A higher threshold has \(H=n-t<3S\), making every color smaller than \(2S\) by (3). Two colors would have combined size greater than \(3S\) since \(n=5S\), so the same argument precludes splitting. Any three parts have size at least \(2S\), forcing three pairs, one with two size-\(S\) parts. That pair has payoff \(2S\), a contradiction. Thus an optimum can split parts exactly at the boundary.

## Theorem 5. The variable-color problem for all rebels is NP-complete

Given an explicit complete multipartite graph, integers \(k,t\), and only rebels, it is NP-complete to decide \(u_k\ge t\). This holds for \(m=3k\), \(t>0\) and part sizes whose largest-to-smallest ratio is less than \(1+1/(4k)\). Thus the utility optimization problem with unrestricted types is NP-hard, while Theorem 1 puts the entire class with at least one conformist in P. The threshold varies in the reduction.

**Proof.** A coloring certifies membership in NP. Reduce from [Numerical Three-Dimensional Matching, Garey–Johnson SP16](https://perso.limos.fr/~palafour/PAPERS/PDF/Garey-Johnson79.pdf#page=118), [strong NP-completeness, Theorem 5.10](https://hardness.mit.edu/drafts/2026-02-16.pdf#page=141). We have three lists of \(p\) positive integers \(x_i,y_i,z_i\), and a positive target \(Q\). We seek a partition into triples, one item per list, each summing to \(Q\). We may take \(p\ge3\) and total sum \(pQ\), since smaller instances can be decided directly and a different total is immediately a no-instance. Replace exceptional inputs by fixed examples of the appropriate answer. For yes use three lists \((1,1,1)\) and \(Q=3\). For no use \((1,1,4),(1,1,1),(1,1,1)\) and \(Q=4\). Use the polynomially bounded hard instances.

Let \(U\) be the largest input number including the target. Put \(M=2U+1\) and \(L=16pM\). Create one part per item, in three families of sizes
\[
A_i=L+2x_i,\qquad B_i=L+M+y_i,\qquad C_i=L+3M+z_i .
\]
Let \(n\) be their sum. Take \(k=p\) and
\[
H=5L+8M+2Q,\qquad t=n-H>0.
\]
The graph has polynomial explicit size by strong NP-completeness. All part sizes lie in \([L,L+4M)\), proving the ratio bound. Also \(H<5L+9M<3pL\le n\).

Here \(q=3\). With \(S\) the largest part, \(E=3pS-n<12pM<L<S\) and \(H<5L+9M<5S\). Thus any profile meeting the requested threshold meets the baseline \(n-5S\) in the proof of Theorem 4. Its argument forces monochromatic triples of parts for every profile meeting that baseline.

For three monochromatic parts of sorted sizes \(a\le b\le c\) in one color, (3) is equivalent to
\[
a+2b+2c\le H .
\]
Two \(C\)-parts already give at least \(5L+12M>H\), so every triple has exactly one \(C\)-part. Two \(B\)-parts with that \(C\)-part give at least \(5L+9M>H\), so each triple has one part of each family. They are strictly ordered by family. The constraint now reads
\[
5L+8M+2(x_i+y_j+z_\ell)\le5L+8M+2Q .
\]
The total of the input numbers forces equality in all triples. Conversely, a matching of sum \(Q\) gives a feasible profile by coloring each corresponding triple with its own color. This proves the reduction in both directions.

**Related result.** [Belmonte, Lampis and Mitsou, *Defective Coloring on Classes of Perfect Graphs*, Theorem 6, pp. 4–6](https://dmtcs.episciences.org/articles/8918/download#page=4) prove NP-completeness for a common defect cap on complete multipartite graphs via 4-Partition. Their proof already uses ordered sizes with large common padding to force monochromatic parts and encode a numerical partition. We use the same strategy. As Goto–Sano point out in §4, a utility threshold instead gives part-dependent caps \(\lfloor(n-a-t)/2\rfloor\). The argument above uses that dependence directly, in particular the coefficient one on the smallest member of each triple. The reduction establishes hardness for nearly equal sizes at a varying positive threshold. It leaves the equal-size case and the nonpositive promise outside the hardness claim.

## Reproducible checks

Run `python3 -IB verify.py` in this directory. Add `--full` for the nine-vertex run. The full run compared unrestricted and three-color optima in 5,970 instances with a conformist for \(3\le n\le9\), using every nondecreasing part-size list with \(m\ge3\) and every vector of conformist counts. It enumerates vertex colorings up to color permutation, assigning the conformists in a part to the highest agreement scores, which is optimal by exchanging inverted pairs. It also checked 6,839 threshold decisions by (2) against direct enumeration through seven vertices, the sharp eight-vertex example separately, and 768 instances of the equal-part construction. The matching check used 2,672 instances with three items per list and entries from 1 through 4, including 1,292 yes and 1,380 no cases. It checks the numerical inequalities excluding splits and then compares matching by permutations against unrestricted groupings of the nine parts into triples, using the original payoff. The script evaluates (2) directly on small inputs. It also checks the positive-threshold split on a 43-vertex instance, the rigidity boundary example with largest part four, and the triangular convolution recurrence. It does not implement the accelerated algorithm in full. These finite tests supplement the proofs.
