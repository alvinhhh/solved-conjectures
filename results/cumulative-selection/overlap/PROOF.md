# Overlapping deadlines for cumulative incremental selection

**Theorem.** There is an instance of weakly decreasing nonnegative rows on which the best deterministic permutation has competitive ratio exactly
\[
 \boxed{\frac{831966027}{500000000}=1.663932054}.
\]
It uses 24 distinct rows, repeated to give 53,182 items. A smaller instance with 14 types and 1,791 items has exact ratio $133/80=1.6625$. Both values strictly exceed $10000000/6016847$.

Julian Born, Yann Disser, Maximilian J. Stahlberg and Linda Thelen ask in [§1.1 of *Cumulative Incremental Maximization of Decreasing Sequences*](https://arxiv.org/pdf/2612.24552v1#page=2) to narrow the gap for their decreasing case. Their [§7](https://arxiv.org/pdf/2612.24552v1#page=13) supplies the deadline blocks and sorting argument. We use the common initial levels and adjacent losses of the [previous construction](../lower/PROOF.md).

The key change is to use the next type's loss at **every** overlapping deadline. Under a putative better guarantee, a missed count target at a visited index forces a surplus at the next index. The proof then advances by two deadlines. When the count target is met, it advances by one. Taking the cheaper of the two ways of reaching each index allows a missed target to be only partially compensated. The stronger example uses 18 consecutive overlaps, so both the [separated cutoff restriction](../lower/DEADLINES.md) and a preassigned partition into disjoint pairs would discard useful losses.

## Rows and benchmarks

Let $0<w_1<\cdots<w_b=T$ be integer deadlines, $v_1>\cdots>v_b>0$ levels, and $0\le c_1<\cdots<c_{b-1}$ integer cutoffs with $c_i<w_i$. Write
\[
 d_i=v_i-v_{i+1},\qquad a_i=(w_{i+1}-c_i)v_{i+1}-(w_i-c_i)v_i,
\]
and require $a_i\ge0$. Use $w_j$ copies of type $j$, giving $n=\sum_j w_j$ items. In column $t=1,\dots,n$ their value is
\[
 S_j(t)=\mathbf1_{t\le w_j}\left(v_j+\sum_{h<j}d_h\mathbf1_{t\le c_h}\right).
\]
Every row is weakly decreasing. Write $\pi(s)$ for the type selected in slot $s$. The competitive ratio of a permutation is $\max_k M_k/F_k(\pi)$, where
\[
 F_k(\pi)=\sum_{s=1}^k\sum_{t=s}^k S_{\pi(s)}(t),
 \qquad M_k=\max_\pi F_k(\pi).
\]
With $H(u)=u(u+1)/2$ for positive $u$ and zero otherwise, the benchmark at $w_j$ is
\[
 B_j=M_{w_j}=v_j H(w_j)+\sum_{h<j}d_h H(c_h).
\]
Indeed, taking only type $j$ realizes the displayed value. Later types are pointwise dominated through $w_j$. Earlier types have no larger total row sum, by $a_i\ge0$, and if active lose at least as much as type $j$ on omitting the columns before their selection. Expired choices earn zero. Hence type $j$ maximizes each slot's reward separately at $w_j$.

## Deadline losses

In the first $T$ slots replace any row already expired at selection by a type $b$ row from after slot $T$. There are enough such rows and the replaced choices earn zero. Sort the first $T$ slots by type using adjacent swaps of inversions. Both rows stay active at selection. Only the column at the first swapped slot can change, and it cannot decrease because the earlier deadline has weakly larger entries while active. Thus to exclude a guarantee it suffices to consider sorted active words. Let $x_i$ be the number of choices of type at most $i$ in such a word. Then $x_i\le w_i$.

Define
\[
 A_i(x)=a_i x+d_i H(x-c_i-1),\qquad
 E_i(k,x)=d_i\big[H(k-x)-H(\min(k,c_i)-x)\big].
\]
A telescoping slot comparison gives
\[
 B_j-F_{w_j}=\sum_{i<j} A_i(x_i)+\sum_{j\le i<b} E_i(w_j,x_i). \tag{1}
\]
For $i<j$, shifting from type $i+1$ to $i$ in slot $s\le x_i$ loses the difference $a_i$ in total row sums, plus $d_i(s-1-c_i)_+$ for the omitted prefix. For $i\ge j$ shifting from $i$ to $i+1$ in slots $s>x_i$ loses $d_i$ per column after $c_i$ through $w_j$. Summing gives (1). All terms are nonnegative.

## A lower bound by a recurrence on prefixes

Choose integer targets $1\le q_i\le c_i+1$ for $i<b$. Call $i$ an overlap when $i+1<b$ and $c_{i+1}<w_i$. For each overlap require
\[
 d_i(w_i-c_i)\ge2d_{i+1}(w_i-c_{i+1}),\qquad
 2a_{i+1}\ge a_i. \tag{2}
\]
A single index $i$ has cost $a_i q_i$. A pair starting at an overlap $i$ has cost
\[
 a_i(q_i-1)+a_{i+1}(q_{i+1}+1).
\]
Let $L_j$ be the least total cost of partitioning $1,\ldots,j-1$ into such singles and adjacent pairs. Thus $L_1=0$, and $L_{i+1}$ is the minimum of
\[
 L_i+a_iq_i,\qquad L_{i-1}+a_{i-1}(q_{i-1}-1)+a_i(q_i+1), \tag{3}
\]
where the second term is included only when $i-1$ is an overlap.

**Claim.** For $R=N/D>1$, set $e=1-D/N$. If
\[
 \begin{aligned}
 L_j+E_j(w_j,q_j-1)+X_j&\ge eB_j &&(j<b),\\
 L_b&\ge eB_b,
 \end{aligned}\tag{4}
\]
where $X_j=E_{j+1}(w_j,q_{j+1})$ at an overlap and zero elsewhere, every permutation has ratio at least $R$.

Suppose a permutation has smaller ratio. Its loss is strictly below $eB_j$ at every deadline, including after sorting. Start at $j=1$ and maintain $\sum_{i<j}A_i(x_i)\ge L_j$ at each index visited. When $x_j\ge q_j$, advance by one, using the first term of (3).

Otherwise put $h=q_j-x_j\ge1$. Without overlap, (1) and (4) already contradict the assumed ratio. At an overlap, lowering $x_j$ from $q_j-1$ adds exactly $(h-1)d_j(w_j-c_j)$ to the loss since $q_j-1\le c_j$. Increasing $x_{j+1}$ above $q_{j+1}$ saves at most $d_{j+1}(w_j-c_{j+1})$ per slot. If $x_{j+1}\le q_{j+1}+2(h-1)$, (2) therefore gives a contradiction at $w_j$. Integrality forces
\[
 x_{j+1}\ge q_{j+1}+2h-1.
\]
Consequently
\[
 \begin{aligned}
 A_j(x_j)+A_{j+1}(x_{j+1})
 &\ge a_j(q_j-1)+a_{j+1}(q_{j+1}+1)
       +(h-1)(2a_{j+1}-a_j)\\
 &\ge a_j(q_j-1)+a_{j+1}(q_{j+1}+1).
 \end{aligned}
\]
Advance by two using the second term of (3). The last index cannot be skipped, since $b-1$ is never an overlap. At $b$, (1) contradicts (4). This proves the claim.

## Integer data

Each row of the table gives $(w_i,q_i,c_i,v_i)$ for one type. The final target and cutoff are unused.

~~~text
      w      q      c               v
      1      1      0   1663932054000
      3      2      1   1000000000000
      6      4      3    647328138968
     13      7      8    354740910536
     20     10     11    227875143597
     29     14     16    164026321434
     41     20     23    120760593366
     58     28     32     88009571184
     82     40     46     64614861265
    117     56     65     46799066952
    165     79     93     34508435627
    231    111    131     25428366290
    325    156    184     18641838095
    455    219    259     13729094507
    638    309    365     10088160922
    896    435    513      7391832799
   1255    614    724      5434366377
   1760    869   1021      3987990981
   2466   1235   1445      2930432316
   3468   1773   2059      2146019196
   4870   2539   2932      1576016876
   6838   3947   4391      1153736580
  11075   7330   8599       765373526
  18370      -      -       443663911
~~~

The overlaps start at indices $4$ through $21$ inclusive. For $N=831966027$, $D=500000000$, the margins in (4), multiplied by $N$, are zero at index one and positive at every other index, with minimum $8138021592$ among the positive margins. The comparison with the previous value follows from $831966027\cdot6016847-500000000\cdot10000000=5812293656869$.

The reduction in (3) is needed here. For example, $a_4=960797170484$ and $a_5=901597493439$. If the fourth count misses by one and the fifth exceeds its target by one, the loss passed to the next stage can be $59199677045$ below the all-singleton cost. The recurrence allows exactly that reduction at $L_6$.

For $N=133$, $D=80$, the shorter certificate is

~~~text
   w     q     c         v
   1     1     0   1330000
   3     2     1    800000
   6     4     3    519049
  13     7     8    286511
  20    10    11    185971
  29    14    16    135529
  41    20    23    101654
  58    29    33     75585
  83    42    48     55083
 118    60    69     40179
 165    87   100     29807
 235   136   150     21474
 383   254   297     14257
 636     -     -      8262
~~~

The overlaps start at $4$ through $11$. The first margin vanishes and the smallest other scaled margin is $9449$. Here $133\cdot6016847-80\cdot10000000=240651$.

## Independent check and attainment

Run `python3 -B check.py` for the [integer proof checks](check.py) and `python3 -B audit.py` for an [independent comparison](audit.py). Both use the Python standard library. The latter builds the entries, maximizes each slot separately at the deadlines, and obtains loss arrays by summing actual differences of slot rewards. It propagates the minimum past cost using all first counts $x<q_i$ individually. At each such count the deadline score is nondecreasing in the second count $y\ge x$, and the cost passed on is nondecreasing too. Hence one need only test the least $y$ allowing a strictly better ratio at this deadline, if it exists. This covers 64,236,709 count pairs in the large example and 76,127 in the small one without using (2) or the prescribed pair cost.

To attain the stated ratios, take the sorted word with cumulative counts
\[
 p_i=\lfloor(w_i+2)/4\rfloor\quad(i<b),\qquad p_b=T.
\]
Append the remaining items in any order. This word starts with type 2 and hence has ratio exactly $v_1/v_2=N/D$ at horizon 1. The check computes its actual column totals and compares with $M_k$ for all $k\le T$. For $w_{i-1}<k\le w_i$ only types $i-1$ and $i$ are needed for a slot optimum. All earlier types are dominated at $w_{i-1}$ by type $i-1$ and then expire, and all later types are dominated by $i$ through $k$. The difference in slot rewards of types $i-1$ and $i$ is nonincreasing in the slot up through $w_{i-1}$ by pointwise dominance there. Binary search locates the switch, and prefix sums give both totals. For the first interval just use type 1. There are enough copies to realize these maxima simultaneously.

After horizon 1 the largest ratios are $2444738736947485/1693343018816684$ at $k=638$ for the larger instance and $9249560/6453093$ at $k=13$ for the smaller one. Columns past $T$ are zero. This proves exact attainment for both arrays. In particular neither array can establish $5/3$. For the 24 deadlines and count targets above, [a weighted comparison](LIMIT.md) shows that no choice of levels or cutoffs can make (4) certify $1.663932056$. That limitation concerns this proof with these parameters. The general sharp ratio remains open.

## Extension to several successors

The same argument can use several later losses at once. This extension is separate from the two numerical examples. At each overlap $j$, choose $j<r_j<b$ with $c_{r_j}<w_j$ and set
\[
 g_i=d_i(w_j-c_i)\quad(j\le i\le r_j),\qquad
 X_j=\sum_{i=j+1}^{r_j}E_i(w_j,q_i).
\]
Require
\[
 g_j\ge 2g_{j+1},\quad g_{j+1}\ge\cdots\ge g_{r_j},\qquad
 a_j\le 2a_{j+1},\quad a_{j+1}\le\cdots\le a_{r_j}.
\]
Besides singletons, allow every interval $[j,k]$ with $j<k\le r_j$, at cost
\[
 \sum_{i=j}^k a_i q_i + a_k-a_j.
\]
Use the least partition costs with these intervals in (4). This again suffices to prove a ratio of at least $R$.

Indeed, suppose $x_j=q_j-h$ at a visited overlap, with $h\ge1$, and put $z_i=x_i-q_i$ for $i>j$. Since $q_i\le c_i+1$,
\[
 E_i(w_j,x_i)\ge E_i(w_j,q_i)-g_i z_i
 \qquad (j<i\le r_j).
\]
For a smaller count this holds with equality, while each slot added above the target saves at most $g_i$. By (4), a strictly better guarantee forces
\[
 \sum_{i=j+1}^{r_j}g_i z_i>(h-1)g_j.
\]
Write $P_s=\sum_{i=j+1}^s z_i$. The left side equals
$g_{r_j}P_{r_j}+\sum_{i=j+1}^{r_j-1}(g_i-g_{i+1})P_i$.
Its coefficients are nonnegative and sum to $g_{j+1}$. Hence some $P_k\ge 2h-1$ by integrality. Take the first such $k$. A second summation by parts gives
\[
 \sum_{i=j+1}^k a_i z_i
 =a_k P_k-\sum_{i=j+1}^{k-1}(a_{i+1}-a_i)P_i
 \ge a_k+2(h-1)a_{j+1}.
\]
Subtracting $h a_j$ leaves at least $a_k-a_j$. This proves the interval cost and permits the induction to resume at $k+1$. The pair rule is the special case $r_j=j+1$.
