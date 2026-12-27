# A uniform obstruction for arbitrary geometric extension length

Fix the **deadlines and count targets only** as follows. Take the seed from [check.py](check.py), keep its first 14 rows, insert $m$ copies of the pair $(638,309)$ scaled by $(281/200)^k$ for $0\le k<m$, then append rows 15 through 24 scaled by $(281/200)^m$. Round to the nearest integer with ties to even. The last target is unused.

**Theorem.** For every integer $m\ge0$, no admissible choice of levels and cutoffs can certify
\[
 R_+=\frac{1663991890}{1000000000}=1.663991890
\]
by the [overlap recurrence](../overlap/PROOF.md), even with its several-successor extension. In combination with [the lower bound](PROOF.md), the supremum of the bounds given by this method over this infinite family lies in an interval of width $10^{-9}$.

The proof also applies to continuations after the obstructing prefix with increasing deadlines and nondecreasing count targets under the same cutoff and level hypotheses. It bounds a proof method, without supplying an upper bound for the competitive ratio of the arrays.

## Necessary comparisons

Use the notation of [the construction](PROOF.md), take $e=1-1/R_+$, and put
\[
 G_j(c)=H(w_j-q_j+1)-H(c-q_j+1),\qquad
 J(x;q,c)=H(x-q)-H(\min(x,c)-q).
\]
Take $C_j$ to be a specific partition cost through $j-1$. If $c_5\ge13$ take all singles. If $c_5<13$, use the pair $(4,5)$ whenever $j\ge6$, and singles otherwise. Both choices are allowed since $w_4=13$. Set $S_j=eB_j-C_j$. The minimum partition cost is at most $C_j$. Including **all** later losses gives necessary conditions
\[
 S_j\le G_j(c_j)d_j+\sum_{i=j+1}^{b-1}J(w_j;q_i,c_i)d_i \quad(j<b),\qquad S_b\le0. \tag{1}
\]
Each additional interval used by the extended recurrence leaves the chosen partition available.

## A two-term update with a history of column weights

Use a nonnegative number $s_j$ and a function
\[
 L_j(q,c)=\sum_{h<j}\beta_{jh}J(w_h;q,c),\qquad \beta_{jh}\ge0.
\]
This use of $L_j$ denotes a weighted loss function, distinct from the minimum partition cost in the lower bound. Start with $s_1=e$, $L_1=0$. In the paired case only, put $\delta=430576214500/10^{12}$ and $\widetilde S_5=S_5+\delta a_4$. Elsewhere $\widetilde S_j=S_j$. Maintain
\[
 \widetilde S_j\ge s_j v_j-\sum_{i=j}^{b-1}L_j(q_i,c_i)d_i. \tag{2}
\]
Initially $w_1=1$ makes this an equality.

At step $j<b$ abbreviate $w=w_j,u=w_{j+1},q=q_j$. Take $p=q$ except in the paired case where $p=q_4-\delta$ at $j=4$ and $p=q_5+1$ at $j=5$. Choose $t\ge0$ so that for every allowed $q-1\le c<w$,
\[
 (1+t)(s_j-L_j(q,c))-e[H(w)-H(c)]+p(w-c)-tG_j(c)\ge0. \tag{3}
\]
At $j=5$ use the corresponding restriction $c<13$ or $c\ge13$. In the paired case at step 5 require also $(1+t)\delta\le1$. Allow the updates
\[
 \begin{split}
 s_{j+1}&\le(1+t)s_j+e[H(u)-H(w)]-p(u-w),\\
 L_{j+1}(q',c')&\ge(1+t)L_j(q',c')+t J(w;q',c')
 \end{split} \tag{4}
\]
for all still possible future arguments.

To prove (2), first use
\[
 B_{j+1}-B_j=v_{j+1}[H(u)-H(w)]-d_j[H(w)-H(c_j)],\qquad
 a_j=(u-w)v_{j+1}-(w-c_j)d_j.
\]
The change in $\widetilde S$ is $e(B_{j+1}-B_j)-pa_j$ except at paired step 5, where there is an extra $(1-\delta)a_4$. Write $\widetilde S_j=(1+t)\widetilde S_j-t\widetilde S_j$. Apply (2) to the positive term and (1) to the negative term. At paired step 5 the latter costs an extra $t\delta a_4$, covered by $(1-\delta)a_4$ because $a_4\ge0$. Now substitute $v_j=v_{j+1}+d_j$. The coefficient left on $d_j$ is exactly (3), and the other coefficients give (4). This proves the induction.

At $j=b$ any $s_b>0$ contradicts (1). Before that, at any unmodified index $j$ it suffices to obtain
\[
 s_j>L_j(q_j,q_j-1)+H(w_j-q_j+1). \tag{5}
\]
Indeed, $J$ is nonincreasing in $q$ and $c$ separately, and $q_i\ge q_j$, $c_i\ge q_j-1$ for every remaining index. Each coefficient of $d_i$ in (1) plus (2) is at most the right side of (5). But $\sum_{i\ge j}d_i=v_j-v_b<v_j$. This argument does not depend on any later deadlines, targets or cutoffs. The check uses (5) only after step 5.

## Exact integer verification

Run **python3 -B barrier.py**. In [the calculation](barrier.py), let $B=10^{12}$ and $N,D$ denote the unreduced numerator and denominator of $R_+$. The script stores $s$ in units $1/(BN)$, and $t$, $p$ and the history weights in units $1/B$. It rounds $s$ down and the history weights up in (4). Terms at $w_h\le q_j$ may be discarded since at every subsequent target their $J$ is zero.

For fixed $t$, split the integer interval for $c$ at the past deadlines. On a piece $[l,r]$, let $h$ be the total history weight at deadlines at least $r$. The first difference of the left side of (3), evaluated at $c$ minus its value at $c-1$ within the piece, equals
\[
 [e+t+(1+t)h]c-[p+t(q-1)+(1+t)hq].
\]
Here $c\ge q$ for the differences, so the formula includes the endpoint $q-1$. Thus the floor of the ratio of the second bracket to the first, clamped to $[l,r]$, is an integer minimizer. Shared endpoints cause no ambiguity. This verifies (3) for every cutoff without scanning the horizon. Bisection merely selects a candidate $t$ on the grid between 0 and 12. The final inequality is checked directly and no optimality of that choice is needed.

With $m=60$ the unpaired case stops at index 12, and the paired case at index 61. Both checks use (5). The first 61 deadline-target pairs agree for every $m\ge46$, since the first appended pair is the next scaled copy of $(638,309)$. The stopping test has no dependence on the next row. Thus these two finite prefixes suffice for every $m\ge46$ and the unpaired case for every $m$. For the paired case $0\le m<46$, the script checks each of these 46 short endings by the same recurrence. In each one the obstruction occurs before the last row. In particular all longer admissible continuations of the corresponding obstructing prefixes are excluded too. This proves the theorem.

## Direct weighted verification of the uniform obstruction

The [weighted check](dual.py) uses the multipliers from the update and verifies their effect directly, without depending on the induction or the rounding bounds. For a stopping index $k$ take $y_k>0$ and $y_j=t_j\sum_{h>j}y_h$ for $j<k$, scaled to integers. All sums of weights stop at $k$. Define
\[
 U_j=\sum_{h<j}p_h(w_{h+1}-w_h),\qquad Y_{i+1}=\sum_{j>i} y_j
\]
using the modified $p$ of (3). Weight each inequality (1) as right side minus left side, and replace the past cost by $\sum_{h<j}p_h a_h$. The change in the total in the paired case is $(Y_6-\delta Y_5)a_4\ge0$ by the directly checked weight inequality. Thus the resulting sum must be nonnegative.

Expand $v_h=v_b+\sum_{i\ge h}d_i$. For $i\le k$ the coefficient of $d_i$ at cutoff $c$ is
\[
 \sum_{j\le i}y_j[U_j-eH(w_j)]
 +y_iG_i(c)+\sum_{j<i}y_j J(w_j;q_i,c)
 +Y_{i+1}[U_i-(w_i-c)p_i-eH(c)].
\]
Every coefficient for $i>k$ is bounded above by the maximum for $i=k$ by monotonicity of $J$ and the bound by $G_k$ at the stopping index. The coefficient of $v_b$ is $\sum_{j\le k}y_j[U_j-eH(w_j)]$. The check maximizes each displayed expression over the allowed cutoffs by comparing adjacent values of the concave quadratic pieces between past deadlines. Every maximum is nonpositive and the coefficient of $v_b$ is strictly negative. This gives the contradiction directly. Run **python3 -B dual.py**.

## A short obstruction to $5/3$ with unrestricted row shapes

There is a separate, smaller obstruction for the particular target $5/3$. Keep **only** the first 13 deadline-target pairs
\[
\begin{split}
 w&=(1,3,6,13,20,29,41,58,82,117,165,231,325),\\
 q&=(1,2,4,7,10,14,20,28,40,56,79,111,156).
\end{split}
\]
On these rows allow arbitrary weakly decreasing nonnegative values supported through $w_i$, subject to $S_i(t)\ge S_{i+1}(t)$ for $t\le w_i$. Require a nonzero array. Use $B_j$ for the score of repeating row $j$. At each deadline $w_j$ take the separate comparison word with cumulative counts $x_i^j=q_i-\mathbf1_{i=j}$ for these 13 types. Write $F_j^0$ for its score at $w_j$ with all slots after $x_{13}^j$ contributing **zero**. Then
\[
 \min_{1\le j\le13}(3B_j-5F_j^0)<0. \tag{6}
\]
In particular, no choice of continuation rows can make all the comparisons nonnegative. Any nonnegative rewards in the omitted slots only increase the actual scores. In the overlap construction, with increasing targets continued in any manner, these are necessary comparisons for certifying $5/3$. Indeed, the singleton partition is always available. At each test deadline take all other counts at their targets and the current count one below. The past loss pays at least the singleton cost, the own loss equals the test loss, and all successor losses prescribed in the test are included in this word. Dropping contributions after the thirteenth count can only increase the loss. This also covers the several-successor test.

For (6) use weights
\[
 y=(624999,230000,105833,23925,7892,3613,1945,933,483,213,101,45,18).
\]
As in the [fixed-deadline comparison](../overlap/LIMIT.md), decompose the array into a positive combination of the zero-one indicators of its nonempty superlevel sets. In each such layer the row lengths $h_i$ satisfy $h_1=1$, $0\le h_i\le w_i$, and $h_{i-1}\ge\min(h_i,w_{i-1})$. These conditions are also sufficient. Row $i$ of length $h$ contributes to $\sum_j y_j(3B_j-5F_j^0)$ the quantity
\[
 f_i(h)=3y_i H(h)-5\sum_j y_j
 \left[H(\min(h,w_j)-x_{i-1}^j)-H(\min(h,w_j)-x_i^j)\right],
\]
where $x_0^j=0$. Start $P_1(1)=f_1(1)$, $P_1(0)=-\infty$, and set
\[
 P_i(h)=f_i(h)+\max_{\min(h,w_{i-1})\le z\le w_{i-1}} P_{i-1}(z).
\]
The maximum at row 13 is exactly $-8$. Therefore the weighted sum on a nonzero array is strictly negative, proving (6). The [integer check](prefix.py) also obtains $-8$ by counting columns directly and maximizing in reverse order. Run **python3 -B prefix.py**. The conclusion concerns the comparison test. The 13 words can differ, so (6) does not supply a single competitive permutation.
