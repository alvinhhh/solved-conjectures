# A lower bound for cumulative incremental selection

**Theorem.** For weakly decreasing nonnegative rows, the optimal competitive ratio is at least $10000000/6016847>831/500=1.662$. Already 37 rows suffice to exclude $13/8$, which exceeds $(1+\sqrt5)/2$.

The [integer checks](check.py) run with `python3 -B check.py` and require only the Python standard library.

Julian Born, Yann Disser, Maximilian J. Stahlberg and Linda Thelen ask in [§1.1 of *Cumulative Incremental Maximization of Decreasing Sequences*](https://arxiv.org/pdf/2612.24552v1#page=2) to narrow the gap between their lower bound of $8/5$ and upper bound of $7$. Their [§7](https://arxiv.org/pdf/2612.24552v1#page=13) gives the deadline blocks and sorting argument underlying this construction. Here later blocks share the high initial values of earlier blocks up to prescribed cutoffs. This raises the benchmark available to a permutation tailored to a later horizon. A single permutation must spend its early slots meeting the earlier horizons, so it misses much of that increase.

For an $n\times n$ array of row values $S_r(t)$, put
\[
 F_k(\pi)=\sum_{s=1}^k\sum_{t=s}^k S_{\pi(s)}(t),
 \qquad M_k=\max_\sigma F_k(\sigma).
\]
A ratio $R$ requires one permutation with $R F_k(\pi)\ge M_k$ for every $k$.

## Construction

Choose integer deadlines $0<w_1<\cdots<w_b=T$, values $v_1>\cdots>v_b>0$, and integer cutoffs $0\le c_1<\cdots<c_{b-1}$ with $c_j<w_j$. For $j<b$, write $d_j=v_j-v_{j+1}$ and require
\[
 a_j:=(w_{j+1}-c_j)v_{j+1}-(w_j-c_j)v_j\ge0.
\]
Put $n=\sum_j w_j$. Include $w_j$ copies of type $j$, whose value is zero for $t>w_j$ and otherwise
\[
 S_j(t)=v_j+\sum_{h<j}d_h\mathbf1_{t\le c_h}. \tag{1}
\]
Each row decreases weakly. Through $w_j$, the difference $S_j(t)-S_{j+1}(t)$ is zero for $t\le c_j$ and $d_j$ thereafter. Each earlier type therefore dominates every later one while the earlier type is active. In the other direction, the total of row $j+1$ exceeds that of row $j$ by $a_j$.

Write $H(x)=x(x+1)/2$ for $x\ge0$ and $H(x)=0$ for $x<0$. The benchmark at $w_j$ obtained by taking only type $j$ is
\[
 B_j=v_j H(w_j)+\sum_{h<j}d_h H(c_h). \tag{2}
\]
In fact $B_j=M_{w_j}$. At any slot $s\le w_j$, a later type earns no more than type $j$ through $w_j$ by pointwise dominance. An earlier active type has no larger total than type $j$ and loses at least as much from omitting columns before $s$. Expired choices yield zero.

## Forcing lemma

In the first $T$ slots one can assume every choice is active when made and the types are nondecreasing. Replace any expired choice by a type $b$ row from after slot $T$. There are enough such rows, and the replaced row would contribute zero. Swap any adjacent inverted pair. The shorter-deadline type is active in the second slot, so both rows are still active when chosen after the swap. Only the earlier column's total changes, and it cannot decrease by (1). These operations preserve every guarantee.

Fix integers $0=q_0<q_1<\cdots<q_b=T+1$ with $q_j\le w_j$ for $j<b$. Let $C_j$ be the number of choices of type at most $j$ in those $T$ slots. Since $C_b=T<q_b$, there is a first $j$ with $C_j<q_j$. Then
\[
 B_j-F_{w_j}(\pi)\ \ge\
 \sum_{h<j}\big[q_h a_h+d_h H(q_h-c_h-1)\big]
 +d_j\big[H(w_j-q_j+1)-H(c_j-q_j+1)\big], \tag{3}
\]
where the last term is omitted for $j=b$.

Indeed, compare each slot with type $j$ by telescoping over adjacent types. Every difference in this comparison is a nonnegative loss. For $h<j$, the loss from type $h+1$ to type $h$ in an active slot $s\le w_h$ is
\[
 a_h+d_h(s-1-c_h)_+.
\]
Here $a_h$ is the difference in total row sums, and the second term is the extra reward of type $h$ in the omitted initial columns. This loss occurs in each of the first $q_h$ slots because $C_h\ge q_h$. For $j<b$ all slots $q_j\le s\le w_j$ use a type later than $j$, losing at least the difference between types $j$ and $j+1$ through $w_j$. Its sum over these slots is the last term of (3). This proves the inequality.

For $R=N/D$, let $U_j$ be $B_j$ minus the right-hand side of (3). Positive margins $D B_j-N U_j$ for every $j$ exclude every permutation. Strictness for the optimal ratio follows since the instance has finitely many permutations.

### A 37-row example beyond the golden ratio

Use five types with the following data. The $c$ entry in the final row is unused.

| $j$ | $w_j$ | $c_j$ | $v_j$ | $q_j$ | $B_j$ | $U_j$ | $8 B_j-13 U_j$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 496 | 1 | 496 | 305 | 3 |
| 2 | 3 | 1 | 305 | 2 | 1830 | 1126 | 2 |
| 3 | 6 | 4 | 210 | 4 | 4505 | 2771 | 17 |
| 4 | 10 | 7 | 123 | 7 | 7730 | 4754 | 38 |
| 5 | 17 | — | 78 | 18 | 14159 | 8711 | 29 |

For example, the last type takes values 305 in column 1, 210 in columns 2–4, 123 in columns 5–7, 78 in columns 8–17, and zero thereafter. The row-sum increments $a_j$ are $419,440,318,411$. The five positive margins exclude $13/8$. Thus no large-instance limit is needed to cross the golden ratio.

The optimum on these 37 rows is exactly $915/563$. Indeed $\min_j B_j/U_j=1830/1126=915/563$, giving the lower bound. For attainment take type 1 first and type 5 in the next 16 slots. Direct slotwise maximization gives the following upper bounds on $M_k$, with the actual scores of this word below them for $k=1,\ldots,17$.

~~~text
M = 496, 915, 1830, 2195, 3245, 4505, 4664, 5393, 6500, 7730,
    7841, 8309, 9323, 10415, 11585, 12833, 14159
F = 496, 706, 1126, 1756, 2248, 2863, 3601, 4147, 4771, 5473,
    6253, 7111, 8047, 9061, 10153, 11323, 12571
~~~

The maximum ratio occurs at $k=3$, and all later columns past 17 are zero.

## Coupling neighboring deadlines

For a stronger test, set
\[
 A_i(t)=a_i t+d_i H(t-c_i-1),\qquad
 E_i(k,t)=d_i[H(k-t)-H(\min(c_i,k)-t)] \quad(i<b).
\]
In fact the slotwise comparison in (3) gives the identity
\[
 B_j-F_{w_j}=\sum_{i<j} A_i(C_i)+\sum_{j\le i<b} E_i(w_j,C_i). \tag{4}
\]
For $i<j$ the telescoping difference occurs in exactly the first $C_i$ positions. For $i\ge j$ it occurs in slots $C_i+1$ through $w_j$, where the adjacent types differ only in columns after $c_i$. Every term is nonnegative. The $A_i$ are nondecreasing and the $E_i$ are nonincreasing in their count argument.

Put $e=1-D/N$, $L_j=\sum_{i<j}A_i(q_i)$. Partition $1,\ldots,b-1$ in order into single indices and adjacent pairs. At each index $j$ require
\[
 L_j+E_j(w_j,q_j-1)+X_j>e B_j, \tag{5}
\]
where $X_j=E_{j+1}(w_j,q_{j+1})$ if $j$ starts a pair, and zero otherwise. At the last horizon require $L_b>eB_b$. Assume $c_i\ge q_i-1$ and, for each pair $(j,j+1)$, require
\[
 a_{j+1}\ge a_j,\qquad
 d_j(w_j-c_j)\ge d_{j+1}(w_j-c_{j+1})_+. \tag{6}
\]

**Claim.** These conditions rule out an $N/D$-competitive permutation.

Suppose one exists. At the start of each group, inductively assume the actual sum of the earlier $A_i(C_i)$ is at least $L_j$. This holds at $j=1$. A single index forces $C_j\ge q_j$ by (4) and (5), advancing the induction.

For a pair, first suppose $C_j\ge q_j$. Then (5) for its second index forces $C_{j+1}\ge q_{j+1}$ in the same way. Otherwise write $C_j=q_j-h$ with $h\ge1$. The loss $E_j(w_j,C_j)$ equals $E_j(w_j,q_j-1)$ plus
\[
 (h-1)d_j(w_j-c_j).
\]
This follows by summing the extra slots, all at most $q_j-1\le c_j$. If $C_{j+1}\le q_{j+1}+h-1$, the decrease from $X_j$ in the next loss is at most $(h-1)d_{j+1}(w_j-c_{j+1})_+$. By (6) the total loss would still violate the guarantee at $w_j$. Hence $C_{j+1}\ge q_{j+1}+h$. The shortfall in $A_j$ is $h a_j$ since $q_j\le c_j+1$. The surplus in $A_{j+1}$ is at least $h a_{j+1}$, making up the shortfall. This proves the induction at the next group. At $w_b$ the actual loss is now at least $L_b>eB_b$, a contradiction.

This test can force a loss even when it cannot force the two counts separately. In particular $X_j$ may be positive when the cutoff of the second type lies before the first deadline.

### Certificates with coupled deadlines

Pair starts here are **one-based**. Every other index below $b$ is a singleton unless it is the second member of a pair. The margins are $N$ times the left side of (5) minus $(N-D)B_j$, and $N L_b-(N-D)B_b$ at the last horizon.

For $831/500=1.662$, $n=60777$. There are 23 distinct rows.

~~~text
pair starts = 4, 6, 8, 10, 12, 14, 16, 18, 20
w = 1, 3, 6, 13, 19, 32, 43, 71, 92, 148, 190, 306, 391, 629, 806,
    1292, 1671, 2671, 3540, 5633, 8159, 13006, 22055
q = 1, 2, 4, 7, 10, 16, 22, 35, 46, 73, 95, 151, 196, 312, 406,
    648, 853, 1375, 1861, 3105, 4673, 8785, 22056
c = 0, 1, 3, 8, 11, 20, 25, 46, 53, 97, 111, 201, 229, 415, 473,
    860, 987, 1809, 2120, 3971, 5089, 10232
v = 10000000, 6016847, 3907156, 2162574, 1435745, 925072, 671156, 437901,
    325671, 216970, 161548, 107062, 80022, 53045, 39482, 26277, 19314,
    12919, 9196, 6216, 3985, 2718, 1514
margins = 143, 1092, 3278, 46394, 73845, 206078, 273384, 1139937, 1062645,
          4507748, 5454530, 17645712, 16417581, 98552165, 105269654, 426241079,
          330098834, 1597069453, 1837399283, 4263708470, 9118568660,
          2055130858, 1112361240046
~~~

For $1661/1000=1.661$, $n=1919$.

~~~text
pair starts = 4, 6, 8, 10
w = 1, 3, 6, 13, 19, 31, 42, 66, 86, 135, 181, 271, 427, 638
q = 1, 2, 4, 7, 10, 16, 21, 34, 44, 72, 94, 156, 254, 639
c = 0, 1, 3, 8, 11, 20, 24, 44, 50, 92, 107, 197, 332
v = 100000000, 60204695, 39158773, 21784996, 14559666, 9506851, 6765883,
    4667125, 3391052, 2334343, 1644847, 1188002, 752556, 537420
margins = 1605, 4141, 262, 100344, 129417, 385121, 463012, 1910631,
          2155079, 6504500, 11393244, 6983762, 1632382, 89825282482
~~~

Run `python3 -B coupled.py`. The [integer checker](coupled.py) builds the row entries, maximizes each benchmark slot over types, and sums the adjacent differences directly. It also checks the induction for each pair independently of (6). At each possible first count $x$ it finds the least second count $y\ge x$ satisfying both necessary score inequalities with prior loss set to $L_j$. Both inequalities improve as $y$ grows, and the loss carried forward can only increase. This covers 37,731,327 count pairs in the larger example. For the smaller example a second check enumerates all 20,259 count pairs individually.

The [level calculation](synthesis.py) reconstructs both value lists from the first level and the displayed integer parameters. At the start of a group, $v_j$, $B_j$ and $L_j$ are known. For a singleton, (5) is a linear inequality in the drop $d_j$. Choose the floor of the equality root plus one. For a pair, write $v_{j+1}=v_j-d_j$, $v_{j+2}=v_j-d_j-d_{j+1}$. The two inequalities in (5) are then linear in the two drops. For a pair, solve the two equalities and take the ceiling of the first drop plus one. With that drop fixed, solve the second equality and again take the ceiling plus one. This gives the tabulated integers. All strict inequalities are verified separately.

### Exact optimum for the 23-type instance

The best possible ratio on this particular instance is
\[
 R_0=\frac{10000000}{6016847}=1.6620000475\ldots.
\]
For the lower bound, replace $N/D$ in the certificate by $R_0$. The first margin becomes zero and all subsequent margins remain positive (minimum 6928454). For every ratio below $R_0$ the first inequality is strict again and all the others remain strict. Thus no permutation has smaller ratio.

For attainment, use a sorted active word with $C_i=\lfloor(w_i+2)/4\rfloor$ for $i<b$ and $C_b=T$. It selects type 2 first. This already realizes ratio $R_0$ at horizon 1. At subsequent horizons the largest ratio is $209371417/145327532$ at horizon 13.

Here are details of the finite check of attainment. At $k=a+t$ with $a=w_{j-1}<k\le w_j$, the only types needed to maximize individual slot rewards are $j-1$ and $j$. All earlier types are dominated by $j-1$ at $a$ and earn nothing new. All later types are dominated by $j$ through $k$. There are enough copies to realize all slotwise maxima. For $j\ge2$ put $m=a-c_{j-1}$, $d=d_{j-1}$. A slot $u\le a$ gains $(tv_j-d(a-\max(c_{j-1},u-1)))_+$ over its old optimum at $a$, so
\[
 M_k=B_{j-1}+v_j H(t)+\sum_{i=1}^{m-1}(tv_j-di)_+
                   +(c_{j-1}+1)(tv_j-dm)_+.
\]
The sum is $htv_j-dH(h)$ for $h=\min(m-1,\lfloor tv_j/d\rfloor)$. For the first interval simply use $M_k=v_1 H(k)$. The [exact check](exact.py) sums the actual column totals of the stated word and compares them to this formula for all 22,055 active horizons. All rewards stop thereafter. Run `python3 -B exact.py`.

## Certificates using single deadlines

Each list is in deadline order. For $33203/20000=1.66015$, $n=527593$. Only 22 different rows are required.

~~~text
w = 1, 3, 6, 12, 22, 38, 66, 113, 197, 339, 582, 1000, 1718, 2948, 5055,
    8662, 14827, 25326, 43112, 72945, 122096, 228525
q = 1, 2, 4, 7, 12, 21, 36, 62, 107, 184, 316, 543, 933, 1603, 2757,
    4750, 8210, 14280, 25158, 45650, 90872, 228526
c = 0, 1, 3, 7, 14, 25, 44, 76, 133, 230, 395, 679, 1168, 2007, 3449,
    5934, 10226, 17686, 30815, 54618, 102142
v = 100000000, 60235520, 39233025, 21920729, 12965154, 7812554, 4501088,
    2600307, 1476388, 845973, 483086, 275653, 157327, 89842, 51329, 29329,
    16760, 9585, 5486, 3143, 1800, 1003
margins = 29440, 12775, 152658, 210323, 227188, 3301324, 12204395,
          22498457, 76008352, 266685643, 242871218, 1756694948, 7026066578,
          3184661762, 42103546572, 227965977506, 307320146360, 233860622620,
          3827320510505, 6864730327784, 13133839329780, 39351599673332587
~~~

For $83/50=1.66$, $n=7680$.

~~~text
w = 1, 3, 6, 12, 22, 38, 66, 113, 193, 326, 540, 865, 1307, 1771, 2417
q = 1, 2, 4, 7, 12, 21, 36, 62, 106, 180, 301, 492, 767, 961, 2418
c = 0, 1, 3, 7, 14, 25, 44, 76, 132, 225, 378, 620, 980, 1412
v = 100000000, 60240963, 39246140, 21944718, 12999985, 7855628, 4549801,
    2653331, 1532813, 884087, 514948, 306204, 188687, 124692, 100539
margins = 71, 40, 248, 148, 788, 8432, 22503, 59261, 210507, 545336,
          1405111, 3446827, 2535793, 17225170, 432800062
~~~

The next two examples use $c_j=q_j-1$ for $j<b$. For $33/20=1.65$, $n=231$.

~~~text
w = 1, 3, 6, 12, 21, 37, 58, 93
q = 1, 2, 4, 7, 13, 23, 37, 94
v = 100000, 60606, 40128, 23567, 15766, 9692, 6325, 4643
margins = 2, 48, 162, 333, 1425, 103, 4831, 1493564
~~~

For $8271/5000=1.6542$, $n=3698$.

~~~text
w = 1, 3, 6, 12, 22, 40, 71, 125, 216, 365, 592, 885, 1360
q = 1, 2, 4, 7, 13, 23, 41, 72, 125, 214, 354, 538, 1361
v = 10000000, 6045218, 3975599, 2288060, 1477130, 901866, 563825,
    348019, 216888, 136847, 88329, 60244, 46474
margins = 1922, 2013, 10968, 62811, 86401, 1239504, 427577,
          10474711, 31805683, 20297697, 198405396, 240587631, 53789931221
~~~

For the single-deadline examples [check.py](check.py) constructs row entries and computes the benchmark directly. For each possible first miss, it independently maximizes each slot's contribution over all active types allowed by the count restrictions, without using (2) or (3). For the largest example it splits into intervals on which each allowed type has affine slot rewards and verifies a common maximizing type at both endpoints of each interval. It also checks all 268 sorted active type words for the 37-row instance without count restrictions. The [cross-check](audit.py) also verifies the printed data and margins against the loss formulas. The sharp ratio for unrestricted instances remains open.

[The analysis for separated cutoffs](DEADLINES.md) gives a complementary bound. With the extra condition $c_j\ge w_{j-1}$ for $2\le j<b$, the sharp worst-case ratio lies in $(1.66015,1.66016]$. The lower endpoint is excluded by the 22-type example above. The upper endpoint also limits what inequality (3) can prove, even without that extra condition. The coupled test (5) goes further because it uses the loss at the next type as well.
