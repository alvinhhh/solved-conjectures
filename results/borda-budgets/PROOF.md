# A strict removal-budget gap for Borda drafts

[Questions and verification](README.md) · [Problem 6.3](https://arxiv.org/pdf/2612.02800v2#page=15) · [Lean theorems](../../lean/DraftGap.lean)

## Question and source

Marcin Anholcer, Maciej Bartkowiak, Bartłomiej Bosek and Jarosław Grytczuk, *First in, last out: fair drafts along a line and in the long run*, [arXiv:2612.02800v1](https://arxiv.org/pdf/2612.02800v1#page=14), Problem 7.3, p. 14, ask whether the unrestricted normalized budget tends to the constant for permutation rounds. [Version 2](https://arxiv.org/pdf/2612.02800v2#page=15), dated 24 December 2026, Problem 6.3, p. 15, explicitly separates convergence from the value of the limit and assumes each component has at least three vertices. Theorem 1 below disproves the proposed value by a strict bound on the limsup. The two bounds here address the proposed value only.

Write $h_G(m)$ for the least $h$ such that some length-$m$ picking word guarantees $\mathrm{EF}h\mathrm{X}$ on $G$ for every positive-Borda profile under sincere picking. Thus along each directed edge $i\to j$, agent $i$ values her own bundle at least as much as any remainder of $j$'s bundle after removing $h$ goods (or all of them if fewer). For a graph with $n\ge3$ vertices and an edge, the optimum $H_G(T)$ over $T$ complete permutation rounds satisfies

$$
 H_G(T)=c_n\sqrt T+O(1),\qquad
 c_n^2=\frac{2(n-2)(n+1)}{n(n+2)}
$$

by Anholcer, Bartkowiak, Bosek and Grytczuk, v1, Theorem 5.5, or [v2, Theorem 3.4, p. 8](https://arxiv.org/pdf/2612.02800v2#page=8). Their unrestricted result [v2, Theorem 3.5, p. 9](https://arxiv.org/pdf/2612.02800v2#page=9) gives bounds of order $\sqrt{m/n}$ for the graphs in Problem 6.3.

## Theorem 1. A gap even on complete graphs

For every fixed $n\ge3$ and every graph $G$ on $n$ vertices with an edge, write

$$
 \beta=\frac{(n-2)(n+1)}{n+2},\qquad
 d_*=\frac{4\beta}{2n+1}=\frac{2n}{2n+1}c_n^2 .
$$

Then for all sufficiently large $m$,

$$
 h_G(m)\le \sqrt{d_*\,m/n}+5,\qquad
 \limsup_{m\to\infty}\frac{h_G(m)}{\sqrt{m/n}}
 \le c_n\sqrt{\frac{2n}{2n+1}}<c_n .
 \tag{A}
$$

Thus **no graph in v2 Problem 6.3 can have the proposed limit**. The limsup bound does not require or establish convergence.

### Proof

**Defect calculation.** By [Theorem 2.1, equation (2.1)](https://arxiv.org/pdf/2612.02800v2#page=6) of either version (v2, p. 6), the worst $\mathrm{EF}h\mathrm{X}$ defect for an arc $i\to j$ can be computed by a walk $H$ starting at zero. It steps down at every $i$, steps up at every $j$ except its last $h$ occurrences, and otherwise stays put. The formula assumes a nonempty target bundle, as in both constructions below. The defect sums $H(t)$ over turns of the endpoints (using the height just after each step, including suppressed target turns) and $\max_{y\ge t}H(y)$ over all other turns. This formula already accounts for the worst choice of goods to remove. Nonpositivity for all arcs suffices.

Consider a prefix of $K$ permutation rounds followed by a suffix containing at least $h$ turns of every vertex. The walk resets to zero after each prefix round. Suppose the walk never exceeds zero in the suffix. If $A$ counts the prefix rounds with $j$ before $i$, and $b'$ is the last such round (zero if none), the prefix contribution to the defect is at most

$$
 2A-K+(n-2)b'.
 \tag{B}
$$

Indeed, the two endpoint values in a round sum to $+1$ when $j$ precedes $i$, and $-1$ otherwise. The other terms are at most one and vanish after round $b'$. Consequently if vertex $i$ precedes $j$ for the first $u$ rounds and follows $j$ thereafter, the prefix contributions in the two directions are bounded by

$$
 i\to j:\ (n-1)K-2u,\qquad j\to i:\ nu-K .
 \tag{C}
$$

**Word.** Choose one vertex $z$ and an order $P$ of the remaining $n-1$ vertices. A bar denotes reversal. Set

$$
 h=4\left\lceil\frac{\sqrt{d_*\,m/n}}4\right\rceil,\qquad
 k=h/2,\qquad K=\left\lfloor\frac{m-(2n+1)k}{n}\right\rfloor.
$$

Take $m$ large enough that $K\ge1$ and both phase boundaries below are interior. Set

$$
 y=\frac{n}{n+2}=\frac{1+\beta}{n},\qquad x=\frac{1+\beta/4}{n},
 \qquad a=\lfloor xK\rfloor,\quad b=\lfloor yK\rfloor .
$$

Since $0<x<y<1$, we may use the following word.

$$
 W=\underbrace{(zP)^a(Pz)^{b-a}(\overline P z)^{K-b}}_{\text{prefix}}
   \ \underbrace{R\,z^{3k}\,R}_{S},\qquad
 R=(P\overline P)^{k/2}.
 \tag{D}
$$

Every ordinary vertex has $2k=h$ turns in $S$, while $z$ has $3k$. In the prefix the relative order changes once for each pair of vertices, at round boundary $a$ for pairs containing $z$, and at $b$ for ordinary pairs.

**Suffix contributions.** Write $D_{ij}$ for the negative of the contribution from $S$ to the defect $i\to j$. For distinct ordinary vertices $v,w$ we claim

$$
\begin{aligned}
 D_{vw}&=(2n+1)h^2/4+h/2,\\
 D_{zv}&=3(2n+1)h^2/8+3h/4,\\
 D_{vz}&=(n+1)h^2/8+h/4.
\end{aligned} \tag{E}
$$

In the first two cases all suffix occurrences of the target are ignored. The walk is nonincreasing, so each turn contributes its current height. Each occurrence of the source decreases the sum by the number of turns from that occurrence through the end. The suffix is a palindrome of length $(2n+1)k$, so the average of these numbers for each source is $((2n+1)k+1)/2$. Multiplying by $2k$ or $3k$ proves the first two equations.

For $v\to z$, the walk drops to $-k$ in the first $R$, returns to zero on the first $k$ occurrences of $z$, stays at zero through the other $2k$, and drops again in the last $R$. All third-party terms in the first $R$ are zero because the walk later returns to zero. The endpoint terms through the central block sum to

$$
 -k(k+1)/2-k(k-1)/2=-k^2 .
$$

The last $R$ contributes $-k((n-1)k+1)/2$ by the same palindrome calculation, proving the third equation. In all cases the walk is nonpositive throughout $S$, as required in (B).

**Comparison.** The choice of $h$ gives $h^2\ge d_* K$. For ordinary pairs (C) with $u=b$ bounds both prefix contributions by $\beta K+2$, since $n-1-2y=ny-1=\beta$. The first line of (E) gives $D_{vw}\ge\beta K+h/2$. For pairs containing $z$, use (C) with $u=a$ to get

$$
\begin{aligned}
 z\to v:\quad (n-1)K-2a
 &\le \left(1+\frac{3}{2n}\right)\beta K+2
 \le \tfrac32\beta K+2\le D_{zv},\\
 v\to z:\quad na-K
 &\le \tfrac14\beta K
 \le \frac{n+1}{2(2n+1)}\beta K\le D_{vz}.
\end{aligned}
$$

Here $h\ge4$ absorbs the rounding errors. All defects are nonpositive even on $K_n$.

**Padding.** The word has length $nK+(2n+1)k$. If it falls short of $m$, append the missing $r<n$ turns using distinct vertices and increase the budget to $h+1$. With this new budget the walk on the original word can only decrease pointwise, since at least the old last $h$ occurrences of every target are still ignored. The appended part has no upward steps and starts at a nonpositive height, so every new term is nonpositive. More precisely, if $m_0$ is the original length and $\widetilde H$ the new walk, for $t\le m_0<u$ we have

$$
 \widetilde H(u)\le\widetilde H(m_0)\le H(m_0)\le\max_{y\ge t} H(y).
$$

Thus even a strictly negative old suffix maximum cannot increase. Since $h<\sqrt{d_*\,m/n}+4$, one extra removal gives the additive constant five. This proves (A). $\square$

For the equality question this construction alone suffices. The next result shows how to obtain a strict gain even while keeping the total counts equal for all sufficiently large $m=nT$ on a noncomplete graph.

## Theorem 2. Balanced totals on noncomplete graphs

Let $G$ be a fixed graph on $n\ge3$ vertices with at least one edge and an independent set of size $q\ge2$. Put

$$
 d=\frac{2(n-2)(n+1)}{n^2+(n+2)q}.
$$

Then

$$
 h_G(m)\le \sqrt{d\,m/n}+3\quad\text{for all sufficiently large }m,
 \qquad
 \limsup_{m\to\infty}\frac{h_G(m)}{\sqrt{m/n}}\le\sqrt d<c_n.
$$

This applies to every noncomplete graph in Problem 6.3, including every path $P_n$ with $n\ge3$. One may take $q=\alpha(G)$. For sufficiently large $m=nT$ the witness gives every agent exactly $T$ picks.

### Proof

**An arbitrary balanced suffix.** Start with $K$ permutation rounds and append a suffix $S$ containing exactly $h$ occurrences of each vertex in any order. For every arc $i\to j$, the suffix walk is nonincreasing from zero. As in the first case of (E), the contribution is $-D_i$, where $D_i$ sums the chronological scores $m+1-t$ of the turns $t$ of $i$ in $S$, with $m=n(K+h)$.

**Construction.** Write $m=nT$ for now. Let $L$ be an independent set of size $q$, and let $U=V(G)\setminus L$, of size $p=n-q$. Choose orders $P,Q$ of $U,L$, respectively, and use a bar for reversal. Set

$$
 h=2\left\lceil\frac{\sqrt{dT}}2\right\rceil,\qquad K=T-h,\qquad
 x=\frac{1+qd/2}{n},\qquad a=\lfloor xK\rfloor.
$$

For large $T$, $h\ge4$ and $K>0$. We have $0<x<1$ since $d<2$ and $q\le n-1$. Use the word

$$
 \underbrace{(P Q)^a(\overline Q\,\overline P)^{K-a}}_{\text{prefix}}
 \ \underbrace{(P\overline P)^{h/2}(Q\overline Q)^{h/2}}_{S}.
 \tag{F}
$$

Thus the last $h$ picks of every vertex of $U$ occur before the last $h$ picks of every vertex of $L$. In each of the two suffix blocks, the paired orders give every vertex of its group the same sum of scores. The scores in the first block range from $nh$ down to $qh+1$, and in the second from $qh$ down to 1. Hence

$$
 D_i=
 \begin{cases}
 (n+q)h^2/2+h/2,&i\in U,\\
 qh^2/2+h/2,&i\in L .
 \end{cases} \tag{G}
$$

**Both directions of every edge.** Name the endpoints $i,j$ in their order in $PQ$. Necessarily $i\in U$, because $L$ is independent. Apply (C) with $u=a$ to obtain

$$
 \delta^h_{ij}\le(n-1)K-2a-D_i,\qquad
 \delta^h_{ji}\le na-K-D_j.
$$

The parameters solve the two linear balance equations

$$
 n-1-2x=(n+q)d/2,\qquad nx-1=qd/2.
$$

In fact, multiplying the first by $n$ and the second by 2 eliminates $x$ and gives precisely the stated $d$. Now $h^2\ge dT\ge dK$. By (G) and the rounding of $a$,

$$
 \delta^h_{ij}\le (n+q)(dK-h^2)/2+2-h/2\le0,\qquad
 \delta^h_{ji}\le q(dK-h^2)/2-h/2\le0 .
$$

This includes edges with both endpoints in $U$. The resulting word is $h$-universal.

**Other lengths.** For $m=nT+r$, $0<r<n$, append $r$ distinct vertices to (F) and allow $h+1$ removals. For each arc the new walk on the original word is pointwise at most the old walk, since at least the former last $h$ occurrences of the target are still ignored. The appended segment has no upward steps and begins at a nonpositive height. As in Theorem 1, every new height is at most the old terminal height. Thus none of the old suffix maxima increases, and all new terms in (2.1) are nonpositive. This proves the same guarantee with one extra removal. Since $h<\sqrt{dT}+2$, the claimed additive bound follows.

Finally $n^2+(n+2)q\ge n(n+2)+4$, giving the strict comparison. $\square$

### Three-vertex example

Take the path $A-B-C$, $P=B$, $Q=AC$. Then $d=8/19,\ x=9/19$, and the word is

$$
 (BAC)^a(CAB)^{K-a} B^{h}(ACCA)^{h/2}.
$$

The two bounds for a leaf $v$ read

$$
 \delta^h_{Bv}\le 2K-2a-(5h^2+h)/2,\qquad
 \delta^h_{vB}\le 3a-K-h^2-h/2 .
$$

Thus even on $P_3$ the unrestricted limsup is at most $\sqrt{8/19}$, strictly below the permutation-round constant $\sqrt{8/15}$. The construction varies the local frequencies only in a suffix of order $\sqrt T$. Its effect on the defect is of order $T$.
