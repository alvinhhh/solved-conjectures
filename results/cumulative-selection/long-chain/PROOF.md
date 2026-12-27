# A longer chain for cumulative incremental selection

**Theorem.** For weakly decreasing nonnegative rows, there is an instance whose best deterministic permutation has competitive ratio exactly
\[
  \frac{1663991889}{1000000000}=1.663991889.
\]
This improves on $831966027/500000000$ by $59835/1000000000$. The [uniform upper test](LIMIT.md) puts the best bound obtainable by this geometric extension in $[1.663991889,1.663991890]$, allowing every extension length and arbitrary admissible cutoffs and levels. A second obstruction rules out $5/3$ for the comparison test already from the first 13 deadline-target pairs, even with arbitrary later nonnegative rewards and arbitrary decreasing initial row shapes subject to active dominance. The general $5/3$ question remains open.

Julian Born, Yann Disser, Maximilian J. Stahlberg and Linda Thelen ask to narrow the gap $(8/5,7]$ in [§1.1 of *Cumulative Incremental Maximization of Decreasing Sequences*](https://arxiv.org/pdf/2612.24552v1#page=2). The deadline blocks and sorting argument come from [§7](https://arxiv.org/pdf/2612.24552v1#page=13). The construction uses the [overlap recurrence](../overlap/PROOF.md) with a longer geometric middle and a rescaled ending. The number of overlaps increases from 18 to 54. The [fixed-deadline obstruction](../overlap/LIMIT.md) leaves this change available.

## Rows

For each triple $(w_i,q_i,c_i)$ and positive level $v_i$, $1\le i\le b$, take $w_i$ distinct items with row
\[
 S_i(t)=\mathbf1_{t\le w_i}\left(v_i+\sum_{h<i}(v_h-v_{h+1})\mathbf1_{t\le c_h}\right)
 \quad (1\le t\le n=\textstyle\sum_i w_i).
\]
The $w_i$, $q_i$ and $c_i$ are strictly increasing, $q_i-1\le c_i<w_i$ for $i<b$, and $q_b=w_b+1,c_b=w_b$ are unused. The $v_i$ strictly decrease. Put
\[
 d_i=v_i-v_{i+1},\quad a_i=(w_{i+1}-c_i)v_{i+1}-(w_i-c_i)v_i\ge0.
\]
Every row is nonnegative and weakly decreasing. Adjacent rows differ by $d_i\mathbf1_{t>c_i}$ through $w_i$, and their total sums increase by $a_i$.

Write $H(x)=x(x+1)/2$ for positive integers and zero otherwise. A permutation with type $\pi(s)$ in slot $s$ earns
\[
 F_k=\sum_{s=1}^k\sum_{t=s}^k S_{\pi(s)}(t).
\]
The benchmark at $w_j$ from taking only type $j$ is
$B_j=v_j H(w_j)+\sum_{i<j}d_i H(c_i)$.
In fact $B_j=M_{w_j}$, where $M_k$ is the largest possible $F_k$ over permutations. At $w_j$ type $j$ maximizes the reward of each slot separately. It dominates later types through this horizon. Earlier types have no larger complete row sum and, while active at selection, lose at least as much by omitting columns before their slot. An expired type contributes zero. There are enough copies of type $j$ to realize all these maxima. The competitive ratio is $\max_k M_k/F_k$.

Any selection already expired when made in the first $w_b$ slots can be replaced by a type $b$ item from outside those slots. There are enough such items. Sorting by adjacent swaps of inverted types then preserves activity at selection and can only increase rewards. Indeed only the earlier column of the swap changes, and the shorter type dominates there. Thus it suffices to exclude all sorted active words. Their cumulative counts $x_i$ of types through $i$ satisfy $x_i\le w_i$.

For $E_i(k,x)=d_i[H(k-x)-H(\min(k,c_i)-x)]$, the loss is
\[
 B_j-F_{w_j}=\sum_{i<j}[a_i x_i+d_i H(x_i-c_i-1)]+\sum_{j\le i<b}E_i(w_j,x_i).
\]
This follows by telescoping adjacent type differences slot by slot. For $i<j$ the first $x_i$ slots each lose $a_i$ and lose $d_i$ additionally for every omitted column after $c_i$ preceding that slot. For $i\ge j$ column $t>c_i$ loses $d_i$ for each of the $(t-x_i)_+$ later choices. All terms are nonnegative.

## Certificate

Call $i$ an overlap if $i+2\le b$ and $c_{i+1}<w_i$. Require at each overlap
\[
 d_i(w_i-c_i)\ge2d_{i+1}(w_i-c_{i+1}),\qquad 2a_{i+1}\ge a_i.
\]
Let $L_j$ be the minimum cost of partitioning the indices before $j$ into singles of cost $a_i q_i$ and pairs starting at overlaps of cost $a_i(q_i-1)+a_{i+1}(q_{i+1}+1)$. In particular $L_1=0$. Set $R=N/D$, and calculate
\[
 m_j=N[L_j+E_j(w_j,q_j-1)+X_j]-(N-D)B_j,
\]
where the own loss is omitted at $b$ and $X_j=E_{j+1}(w_j,q_{j+1})$ at overlaps, zero otherwise.

If every $m_j\ge0$, no word has ratio strictly below $R$. Indeed, such a word would lose strictly less than $(1-D/N)B_j$ at each deadline. Start at $j=1$ with past loss at least $L_j$. If $x_j\ge q_j$, a single pays for the next step. Otherwise let $h=q_j-x_j\ge1$. Without an overlap this already contradicts $m_j\ge0$. With an overlap the own loss exceeds its test value by $(h-1)d_j(w_j-c_j)$ since $q_j-1\le c_j$. Each successor count above target saves at most $d_{j+1}(w_j-c_{j+1})$. Strict improvement and the first overlap inequality force $x_{j+1}\ge q_{j+1}+2h-1$. The two past costs together now pay the pair cost plus at least $(h-1)(2a_{j+1}-a_j)\ge0$. Advancing by two preserves the bound by the minimum partition cost. No pair can skip $b$, where $m_b\ge0$ gives the contradiction.

## Exact data and reproduction

The [complete instance](instance.tsv) lists each deadline, target, cutoff, level and scaled margin.

Use the ordered triples in SEED in [check.py](check.py), taken from the 24-type example above. Keep the first 14 triples. For $r=281/200$, insert the 36 triples
\[
 \operatorname{round}\big(r^k(638,309,365)\big),\qquad 0\le k<36,
\]
then append triples 15 through 24 multiplied by $r^{36}$ and rounded. Rounding is componentwise to the nearest integer with ties to even. Replace the cutoffs at indices 14 through 49 inclusive by the 36 integers in CUTOFFS in [check.py](check.py). Reset the final two sentinel entries as above.

Use $N=1663991889,D=1000000000$. Form the linear map $M$ from levels to margins by **temporarily** replacing the minimum in $L_j$ by the cost of the all-single partition, using the pair $(4,5)$ whenever $j\ge6$. Solve
\[
 Mz=(0,w_2^2,\ldots,w_b^2)^\top,\qquad v_i=\operatorname{round}(10^{20}z_i/z_2).
\]
Only the final integer checks use the true minimum. No assumption that the chosen partition is minimizing is needed.

Run **python3 -B check.py**. The script forms the matrix on coordinate vectors, uses fraction-free elimination, verifies the rational equations, and checks all hypotheses and minimum-cost margins on the rounded levels by integer arithmetic. There are 60 types and 11,024,314,934 items, with last deadline 3,805,895,232. The overlaps are exactly $4,\ldots,57$. The first margin is zero and the least other margin is $9674886493521493827>0$. No enumeration of items or permutations is needed. This certifies the all-permutation lower bound.

## Exact attainment in 291 evaluations

Take the sorted word with cumulative counts $p_i=\lfloor(w_i+2)/4\rfloor$ for $i<b$ and $p_b=w_b$, then append all remaining items in any order. The first choice is type 2, so the ratio at horizon one is $v_1/v_2=N/D$.

There is a convenient upper bound that avoids enumerating the 3,805,895,232 active horizons. Put $w_0=p_0=B_0=0$. On $a=w_{j-1}\le k\le w_j$, every row has value at most $v_j$ in each column after $a$. The optimum through $a$ is $B_{j-1}$. Thus
\[
 M_k\le U_j(k):= B_{j-1}+v_j[H(k)-H(a)].
\]
For this sorted word the actual column total at $a<t\le w_j$ is
\[
 v_j(t-p_{j-1})-\sum_{h=j}^{b-1}d_h\mathbf1_{t>c_h}(t-p_h)_+.
\]
The first $p_{j-1}$ items have expired and exactly $(t-p_h)_+$ selected items are of types above $h$. It follows that $NF_k-DU_j(k)$ is quadratic in $k$ on each closed subinterval split at the internal breakpoints $\max(c_h,p_h)$ for $h\ge j$. The two formulas meeting at a breakpoint agree there.

On $[l,r]$ check the endpoints. For $r-l\ge2$, compute the first forward difference $d$ at $l$ and the constant second difference $z$. When $z>0$ also check $l+\lceil-d/z\rceil$ clamped to the interval. This is an integer minimizer since the first differences are $d+iz$ for $i=0,1,\ldots$. For $z\le0$ the endpoints suffice. After $w_b$ all column totals vanish.

The [direct score check](audit.py) evaluates scores by summing actual constant row segments. A segment of value $v$ on $(l,h]$ held in slots $(x,y]$ contributes
\[
 v[H(\min(k,h)-x)-H(l-x)-H(\min(k,h)-y)+H(l-y)]
\]
when $k>l$, and zero otherwise. The 291 candidate evaluations all give nonnegative slack, proving attainment. The same check reconstructs the lower margins directly. The only profitable pair starts are 4 and 5, with the larger saving at 4, so they cannot both be used. For each deadline use the corresponding minimizing partition, decrease its own target by one if present, and keep every later count at target. These test words realize the margins exactly because the past counts stay at most $c_i+1$ and $c_{j+2}\ge w_j$ whenever a second successor is present. Run **python3 -B audit.py**.
