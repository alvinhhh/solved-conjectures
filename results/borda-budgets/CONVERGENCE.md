# Convergence of the removal budget for connected graphs

[Questions and verification](README.md) · [Defect formula and strict upper bounds](PROOF.md) · [Problem 6.3](https://arxiv.org/pdf/2612.02800v2#page=15)

This argument uses the positive Borda model and the unrestricted picking words of [the budget proof](PROOF.md). For each directed edge $i\to j$, the walk $H_{ij}$ starts at zero. Each $i$ lowers the walk by one, each $j$ raises it by one except for the last $h$ occurrences of $j$, and all remaining steps have increment zero. Every turn of either endpoint counts as an endpoint turn, including the suppressed occurrences of $j$. At an endpoint turn charge the height after that step, and at every other turn charge the largest height from that turn onward. For a nonempty target bundle the sum is the directed defect. Universality requires that all such sums be nonpositive.

**Theorem 3.** For each fixed **connected** graph $G$ on $n\ge3$ vertices, the sequence $h_G(m)/\sqrt{m/n}$ converges. Its limit is positive by [v2 Theorem 3.5](https://arxiv.org/pdf/2612.02800v2#page=9) and strictly below $c_n$ by [Theorem 1](PROOF.md#theorem-1-a-gap-even-on-complete-graphs). The proof gives no exact formula for the limit. The connectedness assumption in this section is material.

### Proof

We describe a way to enlarge any sufficiently long near-optimal word. Most of the word will be enlarged by repeating intervals whose endpoints have the same vector of differences between pick counts. Near either end we instead replace each letter by a run of identical letters. Throughout, constants implicit in $O(\cdot)$ are uniform over the original words, with $G$ fixed. Subscripts indicate additional dependence.

**1. Estimates for the original word.** Let $W$ have length $m$ and be $h$-universal, with $h=h_G(m)=O(\sqrt m)$ by [v2 Theorem 3.5](https://arxiv.org/pdf/2612.02800v2#page=9). Write $N_i(t)$ for the number of $i$'s through turn $t$, and $F_i=\sum_{t=1}^m N_i(t)$. Let $B_i$ be the sum of the chronological scores of the last $h$ turns of $i$, or of all its turns if fewer. Write $H_{ij}$ for the defect walk, $M_{ij}(t)=\max_{y\ge t}H_{ij}(y)$, and $\lambda_{ij}(t)=M_{ij}(t)-H_{ij}(t)$. For $e=\{i,j\}$, let $A_e(t)=t-N_i(t)-N_j(t)$, and write $g\notin e$ when the letter at turn $g$ is outside the edge. The first formula of [Theorem 2.1 in the paper](https://arxiv.org/pdf/2612.02800v2#page=6) gives

$$
 F_j-F_i\le B_j,\qquad
 \sum_{g\notin e}\big(\lambda_{ij}(g)+\lambda_{ji}(g)\big)\le B_i+B_j. \tag{H}
$$

The first inequality follows already from the common chronological ranking, including when the target is empty. We use the second only after establishing that all bundles are nonempty. Initially $B_i\le hm$. Connectivity and $\sum_i F_i=m(m+1)/2$ give $F_i=m(m+1)/(2n)+O(hm)$. In particular every vertex has more than $h$ turns for large $m$. Also $A_e(m)\ge c m$ for a fixed $c>0$, since $u=N_i(m)+N_j(m)$ gives $u^2/2\le F_i+F_j\le m^2/n+O(hm)$ and $n\ge3$.

Let $s$ be the time just before the earliest of all the turns contributing to the $B_i$'s. We claim

$$
 m-s=O(h),\qquad B_i=O(m). \tag{I}
$$

Indeed, let $\ell=\min(m-s,\lfloor cm/2\rfloor)$ and put $t=m-\ell$. Some vertex has at most $h$ occurrences after $t$. Write $r_i=N_i(m)-N_i(t)$. For a third-party turn $g\le t$, evaluating the maximum for $i\to j$ at $m$ and that for $j\to i$ at $t$ gives

$$
 \lambda_{ij}(g)+\lambda_{ji}(g)\ge r_j-r_i-2h.
$$

Here the contributions before $t$ from ordinary count differences cancel, and at most $h$ upward steps are ignored in each direction. There are at least $cm/2$ such turns per edge. Using (H) and reversing the edge gives $|r_i-r_j|=O(h)$. Connectivity now gives $\ell=\sum_i r_i=O(h)$, proving (I).

For $0\le t\le s$, $H_{ij}(t)=D_{ij}(t):=N_j(t)-N_i(t)$. Define $R_e(t)$ as the range (maximum minus minimum) of $D_{ij}$ on $[t,s]$. Each third-party turn $g\le s$ contributes at least $R_e(g)$ to the sum in (H). Moreover the sum of its two lifts is at least $M_{ij}(s)-D_{ij}(s)$, by using a maximizing time after or at $s$ and the reverse walk at $s$. Hence

$$
 \sum_{\substack{g\le s\\g\notin e}} R_e(g)=O(m),\qquad
 A_e(t)R_e(t)=O(m),\qquad
 0\le M_{ij}(s)-D_{ij}(s)=O(1). \tag{J}
$$

For the last bound we used $A_e(s)\ge cm-O(h)$.

We need the first bound of (J) summed over *all* turns. Let $r(t)=\min_e A_e(t)$ and $t_0$ be the first time $r(t_0)\ge\lceil\sqrt m\rceil$. For $t_0\le t\le s$, abbreviate $r=r(t)$. We show $t=O(r)$. If $t\ge(1-c/2)m$, then $r\ge cm/2$. Otherwise choose an edge attaining the minimum, one of its endpoints $i$ with $N_i(t)\ge(t-r)/2$, and any vertex $j$ outside it, so $N_j(t)\le r$. By (J) and connectivity, $N_i-N_j$ varies by $O(m/r)$ on $[t,s]$, and by at most an additional $m-s=O(\sqrt m)$ after that. Before $t$ it is bounded below by $-r$. Therefore

$$
 O(m)\ \ge\ F_i-F_j
 \ \ge\ -tr+(m-t)\left((t-3r)/2-O(m/r+\sqrt m)\right),
$$

where the first inequality follows from (H), (I) and connectivity. Since $m-t\ge cm/2$ and $r\ge\sqrt m$, this proves $t=O(r)$. In particular $t_0=O(\sqrt m)$ because $r$ increases by at most one per step.

For $t_0\le t\le s$, each edge has at least $\gamma t$ third-party turns by $t$, with a constant $\gamma>0$. Thus $R_e(t)$ is at most its value at the $\lfloor\gamma t\rfloor$-th third-party turn, and each such index is used $O(1)$ times. Before $t_0$, $R_e(t)\le t_0+R_e(t_0)=O(\sqrt m)$. This proves $\sum_{t=1}^s R_e(t)=O(m)$. On $[s,m]$, $|D_{ij}(t)-D_{ij}(s)|\le m-s$, also giving a total $O(m)$. Since $\sum_t D_{ij}(t)=F_j-F_i=O(m)$, we obtain

$$
 |D_{ij}(s)|=O(1),\qquad
 \sum_{t=1}^s U(t)=O(m),\qquad U(t)=1+\max_e R_e(t). \tag{K}
$$


**2. Choosing intervals for repetition.** Fix $0<\delta<1/4$. For all sufficiently large $m$ there exists an integer $t\in[\delta^2m,\delta m]$ with

$$
 tU(t)=O\!\left(m/\log(1/\delta)\right).
 \tag{L}
$$

Indeed sum $U(v)=(vU(v))/v$ on this interval and apply (K). Put $U=U(t)$, which is $O_\delta(1)$ by (K) and monotonicity. On $[t,s]$ every $H_{ij}$ and $M_{ij}$ is $O(U)$ in absolute value by (J) and (K). Record the integer vector of all these quantities at every boundary $v\in[t,s]$.

Partition the steps $(t,s]$ into intervals with equal boundary vectors at their two ends and at most $O_\delta(1)$ leftover single steps. Starting at a boundary, jump to the last later occurrence of its vector if there is one, marking the intervening steps as an interval. Otherwise take a single leftover step. Each leftover step departs from the last occurrence of a different vector. There are only $O_\delta(1)$ possible vectors. Denote the total length of the marked intervals by $L$; then $L\ge(1-\delta)m-O(\sqrt m)-O_\delta(1)>0$.

An interval can be repeated arbitrarily often without changing the surrounding walk heights since every difference returns to its starting value. For each arc, its original $M_{ij}$ is constant from the left boundary through the right boundary by monotonicity. Thus repeated copies have no larger suffix maxima than the original, provided the maximum from the end of the middle onward does not increase. This follows also by working backwards, since all heights in each repeated interval are bounded by that common maximum. The same comparison applies to the leftover steps.

**3. Enlarging the word.** Fix $m,\delta,W$ as above and let $k$ be a large integer. First form the following word, before a final addition of rounds.

* Replace each of the first $t$ letters by $k$ identical copies. Then give each vertex $i$ another $(k-1)(\max_j N_j(t)-N_i(t))$ consecutive turns, in any fixed vertex order. This restores precisely the original differences at $t$, by adding the same net count to each original $N_i(t)$. The correction takes $O(kU)$ turns by connectivity and (K).
* In the middle repeat every marked interval $k^2$ times and keep each leftover step once.
* Replace every letter after $s$ by $k$ identical copies. We will slightly reorder this final segment below, preserving the number of occurrences of each vertex.

**Controlling the final segment.** A simple dilation could enlarge a positive excursion above the height at $s$, increasing maxima all the way back into the middle. The following reordering prevents this.

Measure ranks and times locally within the final segment. Write $b_i$ for the original number of turns of $i$ there, so $b_i\ge h$, and $c_i=b_i-h$ for the number retained when $i$ is the target. Write $X_i(u)$ for the local prefix counts in the original segment. Take an integer $B=O(1)$ bounding every $M_{ij}(s)-D_{ij}(s)$ in (J). Then for every arc and all local times $u$,

$$
 \min(X_j(u),c_j)\le X_i(u)+B. \tag{N}
$$

In the enlarged segment use auxiliary walks retaining the first $r_j=k\max(0,c_j-B)$ target occurrences of $j$. Thus at most $k(h+B)$ terminal occurrences are ignored and all suppressed occurrences are in this segment. For each neighbor $i$ we have $r_j\le kb_i$ by (N) at the end of the segment.

Let $\tau_{i,l}$ be the local time of the $l$-th occurrence of $i$ in the simple dilation, for $1\le l\le kb_i$. For each rank $l$, draw a directed arrow $j\to i$ for each neighbor $i$ of each vertex $j$ with $l\le r_j$, on the set of vertices having an occurrence of rank $l$. Give event $(i,l)$ the new time stamp

$$
 \tau'_{i,l}=\min\{\tau_{j,l}: j\text{ reaches }i\text{ along these arrows, including }j=i\}.
$$

Sort all events in increasing lexicographic order of $(\tau'_{i,l},l,\tau_{i,l})$. For a fixed vertex the stamps are nondecreasing in rank because the sets of vertices reaching it shrink with rank. The order therefore respects local ranks.

For an arc $i\to j$, consider the moment of a retained $j$-event of rank $l$. The stamp of $(i,l)$ is at most that of $(j,l)$, hence the first $l-1$ events of $i$ have occurred. The walk thus rises at most one above its height at $s$. If $M_{ij}(s)=D_{ij}(s)$, the original inequality (N) holds for this arc with zero in place of $B$. In the original segment the $\lceil l/k\rceil$-th event of $i$ then strictly precedes the corresponding event of $j$, since that event of $j$ was retained. Thus $\tau_{i,l}<\tau_{j,l}$ and even the $l$-th event of $i$ has occurred. In this case there is no rise above the starting height. The walk can rise only at a retained target occurrence. By integrality, in either case the enlarged maximum from $s$ onward is at most $M_{ij}(s)$, as required in step 2.

We check the cost of reordering. Let $Y_i(u)$ be the counts at time $u$ in the simple dilation. The analogue of (N) holds there with $kc_j,kB$, by linear interpolation within each run. If $\tau'_{i,l}\le u$, follow a simple path of arrows from a vertex $j$ with $\tau_{j,l}\le u$ to $i$. At each step the originating vertex has at least $l$ retained slots, and the interpolated inequality loses at most $kB$ in the count lower bound. Hence $Y_i(u)\ge l-(n-1)kB$. The number of events of $i$ stamped at most $u$ lies between $Y_i(u)$ and $Y_i(u)+(n-1)kB$. At least $u$ events in total are stamped by $u$. Therefore in the first $u$ sorted events the count of each vertex exceeds $Y_i(u)$ by at most $(n-1)kB$, and falls short by at most $(n-1)^2 kB$, since the counts sum to $u$.

Compare to the simple dilation with the original $kc_j$ retained slots. The sorted walk heights and suffix maxima differ pointwise by $O(k)$ from this reference, using the count bounds and $|r_j-kc_j|\le kB$. The segment length is $O(k\sqrt m)$. To account for changed endpoint positions, write the defect contribution as the sum of all suffix maxima minus the sum of lifts at endpoint turns. Replacing the sorted heights and maxima by their reference values costs $O(k^2\sqrt m)$. For the reference lifts, the total variation is $O(k\sqrt m)$, since the height changes by at most one per turn and the suffix maximum is monotone with range at most the segment length. The sorted and reference endpoint indicators have partial sums differing by $O(k)$ and identical totals. Summation by parts therefore bounds the effect of changing the indicator by $O(k^2\sqrt m)$ as well.

Finally, the simple dilation starts at $D_{ij}(s)=O(1)$ and multiplies relative heights by $k$ at run boundaries. Within a run corresponding to original turn $v$, its heights are at most $kH_{ij}(v)+O(k)$ and its suffix maxima at most $kM_{ij}(v)+O(k)$. Thus the reordered segment costs at most $k^2$ times its original contribution plus $O(k^2\sqrt m)$.

**The other two segments.** In the initial segment the height at each copy of $v\le t$ differs from $kH_{ij}(v)$ by at most $k$. The correction has heights $O(kU)$, and all subsequent heights are bounded above by $O(U)$. For the suffix maximum at any copy of $v\le t$ we therefore have an upper bound $kM_{ij}(v)+O(kU)$, using $M_{ij}(v)\ge D_{ij}(t)\ge-O(U)$. The correction itself contributes at most $O(k^2 U^2)$. The initial segment with its correction costs at most $k^2$ times the original initial contribution plus $O(k^2(tU+U^2))$.

The middle costs at most $k^2$ times its original contribution plus $O_\delta(k^2)$ for the unrepeated leftover steps. Combining these bounds, (L), and the original nonpositive defects, every auxiliary defect is at most

$$
 k^2 E,\qquad
 E=C\,m/\log(1/\delta)+C\sqrt m+C_\delta,
 \tag{M}
$$

with $C$ independent of $m,\delta$, and $C_\delta$ independent of $m$.

**4. All target lengths and slack.** Choose a constant $C_0$ bounding $|D_{ij}(s)|$ for all arcs by (K). The final height before padding is at most $D_{ij}(s)$, since $r_j\le kb_i$. Append $J=\lceil k\sqrt{8(E+1)}\rceil$ complete rounds and ignore all their upward steps. This cannot increase earlier maxima. Each round $r$ contributes at most $n(C_0-r+1)$, since the walk starts these rounds at height at most $C_0$ and decreases once per round. For large $k$ the total is at most $-nJ^2/4$, more than enough to absorb (M).

The length of this construction is $f(k)=Lk^2+O_{m,\delta}(k)$, with all terms other than $Lk^2$ affine in $k$, constant, or the single ceiling defining $J$. Given any sufficiently large target length $M$, choose the largest $k$ with $f(k)\le M$. Then $M-f(k)=O_{m,\delta}(k)$. Add further copies of one fixed marked interval in the middle until the deficit is less than that interval's length. These copies add only $O_{m,\delta}(k)$ to any defect, since the middle heights and maxima are bounded for fixed $m,\delta$, and the repetition argument is unchanged. They are absorbed by the remaining quadratic slack. Append the bounded number of missing turns at the end and ignore all their upward steps, where the height is now negative. Thus

$$
 h_G(M)\le k(h+B)+J+O_{m,\delta}(1).
$$

Here the true walk for this common budget is pointwise at most the auxiliary walk for each arc, since all ignored target occurrences form a suffix of its occurrences. As $M\to\infty$ with $m,\delta$ fixed, $k/\sqrt M\to1/\sqrt L$, so

$$
 \limsup_{M\to\infty}\frac{h_G(M)}{\sqrt M}
 \le \frac{h_G(m)+B+\sqrt{8(E+1)}}{\sqrt L}.
$$

Take $m\to\infty$ along a subsequence realizing the liminf, still with $\delta$ fixed. The right side has limsup at most

$$
 \frac{\displaystyle\liminf_{m\to\infty}h_G(m)/\sqrt m+
 \sqrt{8C/\log(1/\delta)}}{\sqrt{1-\delta}} .
$$

Letting $\delta\downarrow0$ proves convergence. Multiplication by the fixed factor $\sqrt n$ gives the requested normalization. $\square$
