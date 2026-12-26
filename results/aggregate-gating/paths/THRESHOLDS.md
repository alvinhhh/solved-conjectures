# Exact number of iteration counts as the threshold varies

Use the [two-action common-discount construction](CUBIC.md), with even $k\ge2$ and $\eta=1/1000$ fixed, and the aggregate rule of [Qiao, Xu, Wang and Yao, Definition 5.1](https://arxiv.org/pdf/2612.19503v1#page=5). Keep the instance and its initial policy fixed. Then the number of distinct total iteration counts attained as $0<\vartheta\le1$ is exactly
$$
\boxed{1+\frac{9k^2-k}{2}}.
$$
This calculation uses the construction and its reset and cycle-gain formulas. It also identifies the additional thresholds contributed by followers.

## Records of the maximum path gain

Fix phase $j$ and write $U=U_{j-1}$, $c=1/(100k^2)$, $N=k(k+4)$. Consider its path sequence under single maximum-gain switches until exhaustion. While the clock and relays are fixed, the gains of unused links in order, in units of $d$, are $G_r=\gamma U-cr$, $1\le r\le4k$. Write $D$ for the current maximum path gain in the same units, and $q_j=e_j/d$. The full proposal passes when $\vartheta\max(D,q_j)\le q_j$, equivalently $\vartheta D\le q_j$. It can first pass only at a strict running minimum of $D$, including the initial position and the final zero. Conversely, every positive running minimum exceeds $0.9>q_j$, so choosing $\vartheta=q_j/D$ realizes it. At $\vartheta=1$ the first acceptance occurs at the final zero. A positive record with value $D$ gives the new boundary $\vartheta=q_j/D$, equality belonging to the earlier acceptance. If a value repeats, only its first occurrence matters.

There are $4k$ link records and $k/2$ further positive records, one from the position immediately before the first follower switch in each even round. To see this, write $p=4u$ for the common prefix length just before the two-round block $2u+1,2u+2$, where $0\le u<k/2$. Let $h=0,1,2,3,4$ be the number of links already switched in the current round. Put $D_{AB}=(x(A_0)-x(B_0))/d$, positive when $B_0$ is cheaper. If the prefix lengths are $a,b$, the exact expression is
$$
D_{AB}=2+U\frac{\gamma^{a+1}-\gamma^{b+1}}d+
c\left(\sum_{l<a}r_{A,l}\gamma^l-\sum_{l<b}r_{B,l}\gamma^l\right)
$$
where $r_{S,l}$ is the index of link $S_l$, with $l$ starting at zero. Expanding the difference of powers as a signed geometric sum and replacing each power and $U$ by one gives
$$
\begin{aligned}
D^0_{\rm odd}(h)&=2-h+c\big((2h-4)p+h(h+1)/2\big),\\
D^0_{\rm even}(h)&=h-2+c\big((4-2h)p+10-4h-h(h+1)/2\big).
\end{aligned}
$$
Indeed the first $p$ links contribute $-4p$ to the difference of the two index sums. The next four indices of $A$ start at $2p+1$ and those of $B$ at $2p+5$.

The signed geometric sum contains at most four terms. Each product $U\gamma^l$ in it differs from one by at most $(4k^2+2k)d\le5k^2d$. The two index sums contribute combined error at most $c\cdot16k^2\cdot2kd$. Thus $|D_{AB}-D^0|<21k^2d$, $|\gamma D_{AB}-D^0|<25k^2d$, and $|G_r-(1-cr)|\le5k^2d$. Here $30k^2d<c/2$ directly from the chosen $d$. In particular the signs at $h=2$ are fixed by $3c$ and $-c$. In both rounds the preferred head changes exactly at $h=3$.

In the odd round, at $h=3$ the follower gain in these units is within $25k^2d$ of $1-c(2p+6)$, strictly below $G_{2p+4}$. After the fourth link all $k$ followers gain more than one and switch. None of those gains sets a new minimum.

In the even round, at $h=3$ the follower gain $F=\gamma D_{AB}$ is within $25k^2d$ of $1-c(2p+8)$ and hence below $G_{2p+7}$. The comparison to $G_{2p+8}$ requires the exact expression. Now $a=p+4,b=p+3$, so
$$
F-G_{2p+8}
=\gamma[2-(1+\gamma^{p+4})U]
+c\left[2p+8+(2p+4)\gamma^{p+4}-4\sum_{l=1}^{p+3}\gamma^l\right]>0.
$$
For the second bracket, convexity of $s\mapsto\gamma^s$ bounds the sum by the sum along the chord between $0$ and $p+4$, at most $(p+3)(1+\gamma^{p+4})/2$. Thus the bracket is at least $2(1-\gamma^{p+4})>0$. All $k$ followers switch before the last link of the even round, and the first such switch gives one extra record. They have no incoming actions, so their common gain remains unchanged until all have moved. Thus no follower ties the next link for the maximum. The link gains decrease strictly, and each follower record falls strictly between consecutive link gains. This proves the asserted record list for any tie order.

## From records to distinct totals

All positive records lie strictly between $0.9$ and $1$. Hence their thresholds are strictly inside $(q_j,10q_j/9)$, disjoint across phases since $q_{j+1}=10^{-8}q_j$ for $1\le j<k$. For $\vartheta$ in this band every earlier phase accepts immediately and every later phase exhausts all $N$ path switches. A partial acceptance takes all remaining links, closes the ready pair and selects the head that was cheaper **before** this simultaneous update. Afterwards $B_0$ is cheaper. In a nonfinal phase any outstanding followers correct on the first of the three reset steps, with no effect on the reset or on subsequent phases. For $j<k$ each positive record therefore gives one more distinct total as its threshold is crossed upwards. There are $9k/2$ such increases per nonfinal phase. The value $N$ of the rejection count already occurs strictly inside the band, just above $q_j/G_{4k}$. Outside the bands each phase either accepts immediately or takes all $N$ switches, with no follower correction and no additional boundaries.

In the last phase add one correction step exactly when $A_0$ was cheaper at acceptance. As the rejection count increases, the correction can drop only on moving from the position before the third link of an even round to the position immediately after that link, the first even-round follower record. These consecutive positions differ by one rejection. The drop cancels that increase, once per even round. All other successive record positions strictly increase the total, including final exhaustion. Thus the final phase contributes $9k/2-k/2=4k$ increases. Starting with the immediate-acceptance count $4k-3$ gives $1+(k-1)9k/2+4k$ distinct counts as claimed.

## Exact set of totals

Put $s=k+4$, $N=ks$. Define
$$
\begin{aligned}
L &= \{0,1,2,3,s,s+1,s+2,s+3,2s-1\},\\
L_* &= \{0,1,2,4,s+1,s+2,s+3,2s-1\},\\
R(M)&=\{N\}\cup\bigcup_{u=0}^{k/2-1}(2us+M).
\end{aligned}
$$
Here addition to a set translates each element. The set of total update counts is
$$
(4k-3)+\left[R(L_*)\ \cup\ \bigcup_{i=1}^{k-1}\big(iN+R(L)\big)\right].
$$
The first set accounts for the last phase, including a possible extra full update. Each further translate accounts for one earlier phase with $i$ later phases exhausted. For example, at $k=2$ the totals are
$$
5,6,7,9,12,13,14,16,17,18,19,20,23,24,25,26,28,29.
$$

## Counts within one pair of rounds

Within block $u$, write $g_i=G_{8u+i}$. The table gives the number of rejections **before** a proposal, relative to $2us$, and the extra correction charged only in phase $k$.

| Offset | New minimum | Cheaper head before proposal | Final correction |
|---|---|---|---|
| $0,1,2$ | $g_1,g_2,g_3$ | $B_0$ | 0 |
| $3$ | $g_4$ | $A_0$ | 1 |
| $s,s+1,s+2$ | $g_5,g_6,g_7$ | $A_0$ | 1 |
| $s+3$ | $F$ | $B_0$ | 0 |
| $2s-1$ | $g_8$ | $B_0$ | 0 |

All link records decrease in rank order. The even follower record is strictly between $g_7$ and $g_8$. The odd follower batch and repeated even gains cannot create any further record. After all blocks comes the zero record at $N$ with no correction. This yields $R(L)$. Adding the last column merges only $s+2$ with $s+3$ in each block, giving $R(L_*)$, since $s\ge6$ and the last offset is $2s-1$. In particular the lost change in the total occurs just **above** $q_k/g_7$, when the first possible acceptance moves to the follower record. Crossing $q_k/F$ still increases the total by $k$.

Every positive record is in $(0.9,1)$. Its boundary lies inside $(q_j,10q_j/9)$. Since $q_{j+1}=10^{-8}q_j$, throughout that band earlier phases accept immediately and later phases exhaust. For each record the chosen $\vartheta=q_j/D$ therefore realizes it in the full run. The final zero is attained already for $q_j/G_{4k}<\vartheta<10q_j/9$. The intervening closed gaps add only shared endpoints. In particular $0<\vartheta\le q_k$ gives immediate acceptance everywhere, and $\vartheta=1$ gives exhaustion everywhere. No continuity assumption about the run is needed.

There are $k$ pair closures and $3(k-1)$ reset updates. Relative to this baseline, adjacent translates in the stated set of totals meet only at their common endpoint. The first contributes $1+8k/2$ values and each of the other $k-1$ contributes $9k/2$ new ones. Their sum is the claimed number.

[threshold_test.py](threshold_test.py) splits the entire threshold interval at the exact gain comparison in each visited policy. It checks these sets of counts for $k=2,4,6$. Use `binary.instance(k, 1)` once and vary the gate on the resulting actions. Calling `binary.verify(k, theta)` instead constructs a new instance with $\eta=\theta/1000$.
