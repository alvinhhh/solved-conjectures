# A weighted test for the deadline certificate

Keep the 24 deadlines $w_i$ and count targets $q_i$ in the [construction](PROOF.md). The certificate (4) yields $1.663932054$. It cannot yield
\[
 R_+=1.663932056=207991507/125000000
\]
or any larger ratio, even allowing all levels and cutoffs to vary subject to the hypotheses of the construction. In particular changing only those parameters cannot reach $5/3$ by (4). The test below concerns that certificate. It gives no general guarantee for permutations.

## A necessary list of inequalities

Use one comparison word $u^j$ per deadline $w_j$. Start from the cumulative counts $q_1,\ldots,q_{b-1},T$. When $j<b$ subtract one from count $j$. In the case $c_5<w_4$, also subtract one from count 4 and add one to count 5 **whenever $j\ge6$**. This gives nondecreasing counts $x_i^j\le w_i$ in each case. Put $x_0^j=0$. Each word is sorted by type.

With $N/D=R_+$, let
\[
 g_j=D B_j-N F_{w_j}(u^j).
\]
For (4) to hold at $R_+$, all $g_j$ must be nonnegative. Indeed, for indices before $j$, the word uses the singleton counts, except for a permitted pair $(4,5)$ when indicated. The past loss in (1) is at least the cost of that particular partition, hence at least $L_j$. The loss at index $j$ and the next loss include both terms prescribed in (4). Any further losses are nonnegative. For $j=b$ only the past loss is needed. This also explains why the comparison words may depend on $j$.

## Maximizing a weighted sum exactly

The two positive integer weight vectors $y$ are given in [barrier.py](barrier.py), one for each case $c_5<w_4$ and $c_5\ge w_4$. Consider
\[
 G=\sum_j y_j g_j.
\]
We prove $G<0$ on the entire nonzero cone of nonnegative decreasing rows supported up to $w_i$ with $S_i(t)\ge S_{i+1}(t)$ for $t\le w_i$. Here $B_i$ is just the score of repeating type $i$ through $w_i$. In the second case impose also $S_5(t)=S_6(t)$ for $t\le w_4=13$, which follows from $c_5\ge w_4$.

The coefficient in $G$ of the entry $S_i(t)$ is
\[
 D y_i t-N\sum_{j:\,w_j\ge t} y_j
     \big(\min(t,x_i^j)-x_{i-1}^j\big)_+.
\]
The first term counts the $t$ copies of type $i$ in column $t$ of its benchmark. The second counts the copies actually held in that column by each comparison word. Write $f_i(h)$ for the sum of these coefficients from $t=1$ to $h$, with $f_i(0)=0$.

Any such array is a positive linear combination of its nonempty zero-one superlevel sets, with weights equal to successive differences between distinct entry levels, starting at zero. At a positive level, row $i$ has $h_i$ initial ones, with $0\le h_i\le w_i$. Necessarily $h_1=1$ because a nonempty set reaches column one and $w_1=1$. Pointwise dominance requires exactly
\[
 h_{i-1}\ge\min(h_i,w_{i-1}).
\]
In the second case also $\min(h_5,13)=\min(h_6,13)$. Thus for $h_6<13$ one must take $h_5=h_6$, while for $h_6\ge13$ dominance already suffices.

Let $P_i(h)$ be the greatest total coefficient of a permitted set through row $i$ ending at length $h$. Start with $P_1(1)=f_1(1)$ and $P_1(0)=-\infty$. Then
\[
 P_i(h)=f_i(h)+\max_{\min(h,w_{i-1})\le z\le w_{i-1}}P_{i-1}(z),
\]
except for the equality case just described, where the maximum uses only $z=h$. A descending scan computes the maxima. The exact results for $\max_h P_b(h)$ are
\[
 \begin{array}{ll}
 -5204841978795426 & (c_5<w_4),\\
 -135812896904001543089 & (c_5\ge w_4).
 \end{array}
\]
Both are negative, so $G<0$ by linearity. This is incompatible with $g_j\ge0$ at every deadline. Since the required loss fraction $1-1/R$ increases with $R$, every larger target is also excluded for (4). Run `python3 -B barrier.py` for the integer calculation. Its running time is proportional to $b\sum_i w_i$.

## Reconstructing the levels

For the particular cutoffs in the table, the pair $(4,5)$ is available. Fix the comparison words above. No deadline sees a loss from more than one successor because $c_{j+2}\ge w_j$ whenever that cutoff exists. For $R=N/D$, the comparison margins are linear in the vector of levels. Form a matrix $M(R)$ by evaluating the linear forms on each coordinate vector of levels. Equivalently, in (4) replace the minimum partition cost by the cost of the indicated partition and multiply each gap by $N$. For this table the shifted counts do not exceed $c_i+1$, so the two descriptions agree.

At $R=1.663932054$ solve
\[
 M(R)z=(0,w_2^2,\ldots,w_b^2)^\top
\]
exactly, normalize $z_2=1$, multiply by $10^{12}$, and round to the nearest integers. The first equality fixes $z_1/z_2=R$. The resulting levels give the table in the proof. The [reconstruction](extremal.py) uses integer elimination, checks the original linear equations and verifies the rounded array against the actual minimum in (3). It also solves the transposed system at $1.663932055$ with right side $(-1,0,\ldots,0)^\top$. The positive solution gives a separate contradiction for those fixed cutoffs, since the weighted sum of comparison margins is then $-v_1$. The superlevel calculation above allows the cutoffs to vary as well.

## Independent verification

The [reverse check](crosscheck.py) computes the contribution of a row of length $h$ to a comparison word from the two triangular sums
\[
 H(\min(h,w_j)-x_{i-1}^j)-H(\min(h,w_j)-x_i^j).
\]
It maximizes from the last row backward. A length $h<w_i$ permits a following length at most $h$, while $h=w_i$ permits every following length, subject to the equality constraint in the second case. It reproduces both signed maxima, checks the printed tables, derives the two coefficient matrices by counting occupied slots directly, and verifies exact reconstruction. Run `python3 -B crosscheck.py`.

The same obstruction covers the several-successor extension at these fixed deadlines and targets. Both comparison partitions remain available, and the extra terms in its $X_j$ are included in the full loss of the comparison word. A certificate reaching 1.663932056 must therefore change the deadlines, the count targets, or how the prefix constraints are used.
