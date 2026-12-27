# A scalar stability estimate for every number of colors

Here we extend the bounds of [Yaqubi–Mirzavaziri, §5 and Question 8.5](https://arxiv.org/pdf/2612.39302v1#page=7). This uses one extra scalar, the trace $L$ of Theorem 5.1. The conclusion even bounds the clique number $\omega$. The error coefficients need not be optimal.

Use the paper's two positive parameters and write
$$
q=4\min_<\operatorname{Var}(\mathrm{exc}_<)-\operatorname{Var}(\mathrm{fix}),\qquad
L=\mathbb E\sum_C |C|,\quad B=\mathbb E\sum_C|C|^2,\quad D=L-3q
$$
with all sums over cycles of length at least three. Thus $D$ is twelve times the difference between the mean variance over all orders and its minimum. Assume $n\ge3$, $L>0$, and let $a_n=n-1$ for even $n$, $a_n=n$ for odd $n$.

**Theorem.** If $\omega(G)\le k$ for $3\le k\le n$, then for all positive parameters
$$
B\le kL+a_n\frac{n(n-k)(n-3)}{2}D.
\tag{1}
$$
Under the uniform law one has
$$
 B\le \frac{k+3}{2}L+a_n C_{n,k}D,\qquad
 C_{n,k}=\max_{4\le j\le n}\left[
 \frac{j(j-3)}2\left(j-\frac{k+3}2\right)_+
 +\frac{(j-4)(k-j+2)_+(n-j+1)}2\right]
\tag{2}
$$
where an empty maximum is zero. A simpler version follows by bounding the bracket by $n^3$, giving
$$
\boxed{\quad \chi\ge\omega\ge \left\lceil\frac{2B-2a_n n^3 D}{L}-3\right\rceil\quad}
$$
when $\omega\ge3$. If $\omega=2$ the same last bound holds since (for $L>0$) there are no clique cycles, and the nonclique estimate below bounds $B$ by $a_n n^3 D$. One can use that same estimate to test $\omega\le2$ directly. The test at $k$ only needs $n,k,B,L,q$. Thus even order-dependent variance can certify arbitrarily many colors. The error term may be large. These estimates are intended for small $D$.

The coefficients of $L$ cannot be reduced for any fixed $n\ge k\ge3$ with a finite multiple of $D$. For (2) take $K_k$ with isolates, which has $D=0$ and $B/L=(k+3)/2$. For (1) take the same graph with $x\downarrow0$ at fixed $y>0$, concentrating on Hamilton cycles of the clique, so $B/L\to k$. Neither assertion says the coefficient of $D$ is sharp.

### 1. Open wedges are controlled by the order gap

An open wedge on a permutation cycle is a vertex whose two neighbors there are nonadjacent in $G$. Write $W_j$ for the expected number on $j$-cycles, and $W=\sum_j W_j$. Then
$$
W\le a_n D.
\tag{3}
$$
Partition all unordered pairs into $a_n$ matchings by the round-robin construction. On an odd number of vertices labeled modulo $n$, assign the pair $\{i,j\}$ to $i+j$ modulo $n$. For even $n$ use the same construction modulo $n-1$ with one extra vertex paired with the unused vertex in each matching. Retain just the nonedges. In each matching identify each surviving pair as a color class, taking other vertices as singleton colors. Randomize the positive color priorities and use independent fair signs at all vertices, ordering by signed priority. On a cycle, the sign at a vertex has coefficient $1_{p_i>p_{i-1}}-1_{p_i>p_{i+1}}$ in the circulation. Its expected squared coefficient is $1/3$ for differently colored neighbors and zero otherwise. Thus $D$ dominates the expected open wedges from this matching. Sum over matchings to obtain (3).

### 2. A nonclique vertex set forces open wedges in expectation

Let $N_j$ be the expected number of $j$-cycles whose vertex set is not a clique. For all positive parameters,
$$
2N_j\le (j-3) W_j\qquad (j\ge4).
\tag{4}
$$
Fix a nonclique $j$-set supporting a Hamilton cycle and condition on this set being one cycle. Every directed Hamilton cycle on it is equally likely, since the complement and the factor $x$ are common. Let $w$ be the number of open wedges and $s$ the number of nonuniversal vertices in its induced graph.

For a fixed nonuniversal $u$ call it removable if its two cycle neighbors are adjacent. Conditional on removability and the remaining cyclic order after erasing $u$, the insertion slot is uniform among consecutive pairs of neighbors of $u$. There is at least one such slot and at most $j-3$, because there is a nonneighbor and the neighbors occur in runs. Each run of length at least two gives two endpoint incidences of open wedges with endpoint $u$ across the slots, one at each end of the run. A run of length two gives both incidences in its one slot. The expected number with endpoint $u$ is therefore at least $2\Pr(u\ \mathrm{removable})/(j-3)$. Summing over the $s$ vertices, each open wedge has two nonuniversal endpoints, and at most $w$ of the $s$ vertices fail removability. Hence
$$
 (j-2)\mathbb Ew\ge s.
$$
For $s\ge3$, $j\ge5$, this gives $\mathbb Ew\ge2/(j-3)$. For $s=2$ only a single edge is missing and both endpoints are always removable, giving $2/(j-3)$ directly. For $j=4$ a missing diagonal gives two wedges. This proves (4), with equality on the complete graph less one edge for each fixed support.

Only nonclique cycles of length above $k$ contribute positively to $B-kL$. Use (4), take the largest coefficient $j(j-k)(j-3)/2$ at $n$, and apply (3). This proves (1).

### 3. Under uniform weights, clique cycles cannot increase too quickly in length

Let $T_m$ denote the expected number of vertices on $m$-cycles spanning cliques. For $3\le m<n$,
$$
T_{m+1}-T_m\le (n-m-1)W_{m+2}.
\tag{5}
$$
Take $W_{n+1}=0$. Write $Z(H)$ for the number of supported permutations on $H$. Fix an $m$-clique $S$, put $H=G-S$ and let $U$ be the common neighbors of $S$ in $H$. In a uniform supported permutation of $H$ let $F_U$ count fixed points of $U$. Counting every $(m+1)$-clique by each of the $m+1$ possible omitted vertices gives exactly
$$
Z(G)(T_{m+1}-T_m)
=m!\sum_{S} Z(H)(\mathbb E_H F_U-1).
$$

We claim that
$$
\mathbb E_H F_U-1\le(n-m-1)
\sum_{v,w\in U,\ v\ne w,\ vw\notin E}
\Pr_H(v,w\ \text{both fixed})
$$
where the pairs are **ordered**. Condition on all cycles of the permutation of $H$ except those entirely in $U$ whose vertices span a clique, including singletons among the cycles left free. On the remaining $t$ vertices $R\subseteq U$ the distribution is uniform among permutations all of whose cycles span cliques. All fixed points in $U$ are in $R$. Write $A(R)$ for this restricted count. The cases $t\le1$ are immediate.

For each $v\in R$ delete $v$ from its cycle. Conversely each allowed permutation on $R-v$ has $t$ candidate insertions including a singleton. All work when $v$ is universal on $R$ and at most $t-1$ fail otherwise. Also $A(R-v)\le(t-1)A(R-v-w)$ for any distinct $w$ by deletion of $w$. Consequently
$$
\begin{aligned}
t\big(\sum_{v\in R} A(R-v)-A(R)\big)
&\le (t-1)\sum_{(v,w)\text{ ordered nonedge in }R} A(R-v)\\
&\le (t-1)^2\sum_{(v,w)\text{ ordered nonedge in }R} A(R-v-w).
\end{aligned}
$$
Divide by $t A(R)$, use $(t-1)^2/t\le n-m-1$, then average. This proves the claim.

Finally, for each ordered nonedge $v,w$ in $U$ and each permutation on $H-v-w$, there are $m!$ directed cycles on $S\cup\{v,w\}$ with a marked consecutive path $v\to s\to w$. Choose $s$ from $S$ and arrange the rest freely. All these arcs exist since $S$ is a clique with common neighbors $v,w$. The marked wedge recovers the ordered pair and the other $m$ vertices recover $S$, so these occurrences contribute at most $Z(G) W_{m+2}$. This proves (5).

Put $r=(k+3)/2$. The clique contribution to $B-rL$ telescopes to
$$
\sum_{m=3}^{k}(m-r)T_m
=\sum_{m=3}^{k-1}\frac{(m-2)(k-m)}2(T_{m+1}-T_m).
$$
Apply (5) and substitute $j=m+2$. The nonclique contribution is at most $\sum_{j=4}^n j(j-r)_+(j-3)W_j/2$ by (4). Combine and apply (3) to get (2).

### Strict examples with positive order gap

For fixed $h\ge4$ take $K_h$ disjoint from an even cycle $C_m$ of growing length under uniform weights. The clique contributes $(L,B,q)=(h-2,(h-2)(h+3)/2,(h-2)/3)$. The cycle contributes $(mp,m^2p,0)$ with $p=2/(\mathrm{Lucas}_m+2)$ by Example 5.4. Orders can be chosen independently. Thus $D=mp>0$ and $n^4D\to0$. The simple bound tends to $h$ before rounding, so gives exactly $h$ for all sufficiently large even $m$. Theorem 5.2 permits three since $q\le L/3\le B/9$. For a concrete example take $h=5,m=60$. This use of $L$ is additional to the data of Theorem 5.2.

The elementary checks in [verify.py](verify.py) verify (4) and (5) on every labelled five-vertex graph under uniform weights. The proof does not use these checks.
