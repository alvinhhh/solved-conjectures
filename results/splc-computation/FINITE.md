# From buyer schedules to finite certificates

[Question and commands](README.md) · [Complexity proof](PROOF.md) · [Directed search](LINE.md) · [Exact examples](check_grid.py)

Consider the [additive search problem](PROOF.md#1-problem-and-theorem). The input gives a separate list of segment lengths and slopes for each buyer and project. The answer quotes a single price per buyer and project. Can a test on rational numbers certify demand against **all real affordable alternatives**? And does the same test accept an answer obtained from a finite grid?

Both answers are yes. [`Schedule.Valid.search`](../../lean/SplcSegments.lean) proves existence and the equivalence between acceptance and the original equilibrium conditions together with the output limits. [`Table.Valid.certificate`](../../lean/SplcCertificate.lean) gives a finite witness and a decoder. [`Game.sparse_search` and `Game.fixed_search`](../../lean/SplcSearch.lean) go in the other direction. They turn a threshold game into valid buyer schedules and recover a solution of that game from **every** accepted report.

## 1. Fixing the common table

For one component let $0=a_0\le a_1\le\cdots\le a_s=B$ be cumulative lengths and $w_1\ge\cdots\ge w_s\ge0$ the slopes. Put $w_{s+1}=0$. For $x\ge0$ the component utility is

$$
\sum_{r=1}^s w_r\big(\min(x,a_r)-\min(x,a_{r-1})\big)
=\sum_{r=1}^s (w_r-w_{r+1})\min(x,a_r).
$$

For each project take the sorted **distinct positive** right endpoints supplied by all its buyers, including $B$. Retain a recorded endpoint even if the drop there is zero. Extend shorter project lists by repeating $B$ until each has length $k$, the maximum of the distinct counts. At a common right endpoint $b'$ use the sum of the drops at $a_r\ge b'$. For each drop the lengths filled through its cap telescope to $\min(x,a_r)$, even with repeated caps. This proves equality on both the reported bundle and every alternative. The retained rate is the original rate at the first $r$ with $a_r\ge b'$. In particular, a large rate on a leading segment of length zero need not contribute to the common maximum $W$.

The [conversion](../../lean/SplcSchedule.lean), [common subdivision](../../lean/SplcCommon.lean) and [retained-rate lemma](../../lean/SplcOriginal.lean) fix the table used for every subsequent bound. An example illustrates why this matters. Take two budgets of $1/2$, one project, identical slopes $2,1$ with a break at $1/2$, and $\varepsilon=1/4$. Offer both buyers price $1/2$ at level $6403200/6403201$. Each can afford level one and has regret $1/6403201$. The specified table has $k=2$ and denominator cap $6403200$, so this report fails only the size test. Using lengths $(1/2,0,1/2)$ instead would give cap $9057309$ and accept it.

## 2. An exact demand test

Fix a buyer with budget $b_i$. Index the segments by $t$, writing $\ell_t,w_t,p_t$ for length, slope and the price of the parent project. By the prefix argument in [§2](PROOF.md#2-a-continuous-map-with-one-price-per-project), maximizing over affordable fills gives the same optimum as maximizing over affordable bundles. For any $\mu\ge0$ an upper bound is

$$
D(\mu)=\mu b_i+\sum_t\ell_t [w_t-\mu p_t]_+.
$$

Indeed, value equals $\mu$ times cost plus the sum of the adjusted slopes times the fills. To attain the bound choose the **least** candidate in

$$
\{0\}\cup\{w_t/p_t:p_t>0\}
$$

for which filling all strictly profitable segments $w_t>\mu p_t$ costs at most $b_i$. The largest candidate works because only free segments can then be strictly profitable. At zero, take the strictly profitable segments and stop. At a positive candidate the preceding candidate cost more than the budget on its strict set. Every such segment is weakly profitable now, since no ratio lies between the two candidates. Take all strict segments and a common fraction of the ties to spend the budget exactly. This gives $D(\mu)$ in both cases, including free goods and zero slopes.

Thus testing whether **some** candidate gives $D(\mu)\le u_i(x)+\varepsilon$ is exact. Division by zero in the rational implementation duplicates the candidate zero. A free positive slope contributes its full value in every dual bound. See the [threshold](../../lean/SplcRates.lean), [attainment](../../lean/SplcDual.lean), [demand equivalence](../../lean/SplcDemand.lean) and [table verifier](../../lean/SplcInput.lean). The verifier permits price columns summing to less than one subject to the production inequality, and checks aggregate feasibility with the original additive slack.

## 3. A finite witness

Use the map $T$ and constants from [§§2–4](PROOF.md#4-binary-encoding-and-ppad-membership). For the retraction $P$ and height $H$, put $f(w)=T(P(Hw))/H$ on the unit cube of dimension $d=Nmk+N+Nm$. Use

$$
C=(1+N)\Lambda,\qquad \delta=\rho/(4NH),\qquad
g=\left\lceil (1+C)/\delta\right\rceil.
$$

Number the coordinates from $0$ to $d-1$. On the grid of step $1/g$, give $w$ the first label $i$ with $f_i(w)<w_i$ or $w_i=1$. When there is no such coordinate give it label $d$. These boundary conventions exclude label $i$ on the lower $i$-face and label $d$ on every upper face.

A certificate lists $d+1$ distinct, coordinatewise increasing vertices in a single cell, includes every label, and designates the vertex $w$ with label $d$. The chain takes a unit grid step in each coordinate exactly once. Cubical Sperner gives such a chain. At $w$ we have $f_i(w)\ge w_i$. At the vertex $v$ of label $i$ we have $f_i(v)\le v_i$, also when $v_i=1$. Consequently

$$
0\le f_i(w)-w_i\le |f_i(w)-f_i(v)|+|v_i-w_i|\le (C+1)/g\le\delta.
$$

Retraction after rescaling gives residual at most $\rho/2$. Round the projected state on the separate grid of step $1/Q$ as in §4. Use the **rounded old** prices and $\beta$ times the maximum rounded total on each project. The [rational update](../../lean/SplcEvaluate.lean), [label](../../lean/SplcLabel.lean), [chain test](../../lean/SplcCell.lean) and [readout](../../lean/SplcCompute.lean) are executable. Correctness holds for any enumeration of coordinates and any designated buyer receiving the column remainder. Independently, [`Market.exists_exact`](../../lean/SplcBrouwer.lean) obtains an exact real equilibrium by Brouwer.

For one buyer with budget four, one project with constant slope one, and $\varepsilon=1/100$, we have $g=1738880$, $Q=117040$, $\beta=7600/7609$. In fill, multiplier, price order, start at integer coordinates $(1738879,0,434720)$ and increase price, multiplier, fill by one in turn. The labels are $3,2,1,0$. The top fill has $w_0=f_0(w)=1$, so the upper-face clause matters. Decode the first vertex to get price one and funding $2340795/585893$. The [exact checker](check_grid.py) reproduces this example and the shared-cap test of §1.

The three modules [KuhnFaces](../../lean/KuhnFaces.lean), [KuhnCube](../../lean/KuhnCube.lean) and [KuhnFixedPoint](../../lean/KuhnFixedPoint.lean) adapt [harfe’s MIT-licensed proof](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c/FixedPointTheorems). Each file includes the notice and source link.

## 4. Sizes and reductions

Let $h(a/b)=\max(|a|,b)$ for reduced fractions with $b>0$. With $R\ge4$ bounding $N,m,k$ and the heights of $B,b,W,\varepsilon$, [`Table.Bounds.parameters`](../../lean/SplcParameters.lean) gives

| Quantity | Upper bound |
| --- | ---: |
| Rounding mesh denominator $Q$ | $R^{54}$ |
| Cell grid denominator $g$ | $R^{62}$ |
| Report denominator limit | $R^{82}$ |
| Report numerator limit | $R^{83}$ |

Each product or quotient adds exponents, addition costs at most one further power of $R$, and the nonnegative ceiling of a rational is bounded by its height. A report need only satisfy the two size inequalities. Its denominators need not divide the rounding mesh.

Alternatively let $R\ge4$ bound the original buyer, project and slot counts and the heights of the individual budgets, rates and precision. Sum the budgets with their possibly unrelated denominators and bound the common slot count by $Ns+1$. Each retained slope comes from the input. Thus $R^{2N+2}$ suffices as the common parameter above. [`Schedule.Valid.short_report`](../../lean/SplcSize.lean) bounds the height of **each** accepted coordinate by $R^{83(2N+2)}$. Segment lengths affect the time needed to evaluate the verifier even though their denominators do not enter this output bound.

The [neighbor-set game](../../lean/SplcNeighbors.lean) uses each incoming neighbor once. [Padding](../../lean/SplcPadding.lean) preserves every original incoming set and creates a sink-free graph, including for an empty input. The [rational construction](../../lean/SplcInstance.lean) uses two pieces of lengths $1,B-1$. The [utility identity](../../lean/SplcJoin.lean) connects these schedules to the real market for all alternatives. The sparse reduction uses one copy and error $10^{-40}/N$. The fixed-error reduction uses exactly $\lceil 10^{70}e\rceil N^3$ copies for positive rational $e$, with $N$ measured before replication. Only the former has the stated three and five support bounds. Both [robust decoders](../../lean/SplcExtract.lean) need just the vertex levels within $1/100$ of those of one qualifying real pair.

These statements operate on parsed data. The [directed search](LINE.md) extends them to binary strings and constructs local predecessor and successor functions. Its incidence proof explains why **every** End-of-Line answer supplies the required cell. Uniform circuit generation, bit costs and the external hardness theorem enter the [complexity proof](PROOF.md) separately.
