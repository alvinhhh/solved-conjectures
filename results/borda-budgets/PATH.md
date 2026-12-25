# The additive error for universal drafts on paths

[Questions and verification](README.md) · [Problem 6.1](https://arxiv.org/pdf/2612.02800v2#page=15)

**Theorem.** For all sufficiently large $n$,

$$
 \left\lfloor\frac{9n}{2}\right\rfloor-12
 \le \max\sigma(P_n) \le 3\left\lfloor\frac{3n}{2}\right\rfloor+4 .
$$

In particular the answer to Problem 7.1 in [v1] (Problem 6.1 in [v2]) is yes. The upper bound is $9n/2+4$ for even $n$ and $9n/2+5/2$ for odd $n$. The lower bound is due to Anholcer, Bartkowiak, Bosek and Grytczuk [v1, Theorem 4.3]. Moreover, every longest word has at most 12 items per vertex and at most 23 items on any edge for sufficiently large $n$.

## Setup

In the positive Borda model of [v1, §2], each agent ranks the $m$ items by assigning the scores $1,\ldots,m$ bijectively and additively. On each turn the named agent takes her favourite remaining item. A word is universal on the path $P_n$ if for every profile and every ordered pair of neighbours, the observer values her own bundle at least as highly as the neighbouring bundle after removal of any one of its items. This is envy-freeness up to any item (EFX) along the path. Write $\sigma(P_n)$ for the set of possible lengths of universal words.

Let a universal word of length $m$ on the path have turn sets $X_v$, sizes $b_v$, maximum size $M$ and heaviest edge size $Q=\max_{ij\in E}(b_i+b_j)$. It suffices to consider $m\ge 4n$. By [v1, Corollary 3.6(i)] we have $m<5n$ for all sufficiently large $n$. In particular $m+1\le n(n-1)$, so [v1, Lemma 3.4] gives $Q=o(m)$, uniformly over such words. We need no sharper estimate here.

Set

$$
 \ell=\lfloor(m-Q)/3\rfloor+2,\qquad s=m-\ell,\qquad
 N_v=|X_v\cap(s,m]|.
$$

This suffix is one turn longer than the one in [v1, Proposition 3.2]. Every edge has $O_{ij}=m-b_i-b_j\ge 3\ell-6$. An outside turn for edge $ij$ is a turn of neither endpoint. The pair budget is the sum of the chronological values $m+1-t$ of the two agents’ last turns [v1, Corollary 2.2]. If both endpoints have at least two suffix turns, the proof of [v1, Lemma 3.1(a)] charges at least one unit for each of the $O_{ij}-\ell+N_i+N_j$ outside turns through $s$. As the last turns are distinct and both at least $s+2$, the budget is at most $2\ell-3$, forcing $O_{ij}\le3\ell-7$, impossible. For $N_i\ge3,N_j=1$, the same unit charge follows from [v1, Lemma 3.1(b), proof]. Here the last turns are at least $s+3,s+1$, respectively, and these two bounds cannot both be attained since that would require four picks in three slots. Again the budget is at most $2\ell-3$, a contradiction.

Finally $N_i\ge4,N_j=0$ is impossible. The neighbour has a nonempty bundle by EFX, and [v1, Lemma 3.1(c)] gives

$$
  2(O_{ij}-\ell+4)-Q\le 2\ell-2,
$$

since its term $a(\rho_1-1)+E$ is at least $-b_i$. The left side is at least $4\ell-4-Q$, impossible as $Q=o(m)$. Also, at most two vertices can have $N=3$, by [v1, Proposition 3.2(iii)] applied to the suffix of length $\ell-1$ before adding one turn.

Thus the unordered pairs of suffix counts on edges are

$$
 (0,0),\ (1,0),\ (1,1),\ (2,0),\ (2,1),\ (3,0).
$$

Define

$$
 L_v=b_v-\mathbf 1_{N_v\ge2},\qquad S_{ij}=3-N_i-N_j\ge0.
$$

## A bound on the variation of the adjusted sizes

We prove that there exist nonnegative edge errors $e_{ij}$ such that

$$
 |L_i-L_j|\le S_{ij}/2+e_{ij},
 \qquad \sum_{ij\in E}e_{ij}\le 588Q^2/m. \tag{1}
$$

The point is that an edge of type $(2,1)$ has essentially no freedom to change the adjusted size. The same holds even for types $(1,1)$ and $(2,0)$.

For an edge write $U=X_i\cup X_j$, $q=|U|$ and

$$
 B_{ij}=Q\,|U\cap[1,49Q]|,\qquad e_{ij}=6 B_{ij}/m .
$$

Each turn belongs to at most two such unions on the path, proving the sum bound in (1).

First suppose both bundles are nonempty. For the arc $i\to j$, use the walk $H=H_{ij}$ of [v1, §2.2], with weight $+1$ on the turns of $j$ except its last, $-1$ on those of $i$, and zero elsewhere. Write $K=H_{ji}$ for the reverse walk. Then

$$
 -2\le H(y)+K(y)\le0,\qquad H(m)=b_j-b_i-1,
 \qquad H(s)-H(m)=N_i-(N_j-1)_+.
$$

Here $u_+=\max(u,0)$. Let $d=(N_i-(N_j-1)_+)_+$. By [v1, Theorem 2.1, (2.1)], the worst defect of this arc satisfies

$$
 0\ge\delta_{ij}=\sum_{t\in U}H(t)+\sum_{g\notin U}\max_{y\ge g}H(y).
$$

Each turn outside $U$ contributes at least $H(m)$, and each such turn through $s$ contributes at least $H(m)+d$, by taking the better of $s,m$.

For $t\in U$, we need a lower bound on $H(t)$. If $t\le49Q$, the shortfall from $H(m)$ is at most $q\le Q$. Otherwise, for each outside turn $g\le t$ its two lift gains $\max_{y\ge g}H(y)-H(g)$ and $\max_{y\ge g}K(y)-K(g)$ sum to at least

$$
 H(m)-H(g)+K(t)-K(g)\ \ge\ H(m)-H(t)-2 .
$$

There are at least $t-q$ such turns, and their total charge is at most $2m$ by [v1, Corollary 2.2]. Hence

$$
 H(m)-H(t)\le 2+\frac{2m}{t-q}\le 2+\frac{m}{24Q}.
$$

The later turns of $U$ together therefore lose at most $2Q+m/24$. Universality now gives

$$
 0\ge\delta_{ij}\ge m(b_j-b_i-1)+(s-q)d-B_{ij}-2Q-m/24 .
$$

Since $s\ge 2m/3-2$, $d\le3$ and $Q=o(m)$, the terms lost beyond $B_{ij}$ are at most $5Q+6+m/24\le m/6$ for all sufficiently large $n$. Thus

$$
 b_j-b_i-1+2d/3\le 1/6+B_{ij}/m.
$$

The integral version is

$$
 b_j-b_i\le 1-\lceil 2d/3\rceil+e_{ij}. \tag{2}
$$

Indeed, if $r=b_j-b_i-1+\lceil 2d/3\rceil$ is a positive integer, the preceding left side is at least $r-2/3\ge r/3$, so $B_{ij}/m\ge r/3-1/6\ge r/6$. If either bundle is empty, the other has at most one item by EFX, and (2) holds directly in both directions.

Apply (2) in both directions. For $(N_i,N_j)=(2,1),(2,0),(3,0)$ it gives $|b_i-b_j-1|\le e_{ij}$. For $(1,1)$ it gives $|b_i-b_j|\le e_{ij}$. For $(1,0),(0,0)$ it gives $|b_i-b_j|\le1+e_{ij}$, and $S_{ij}\ge2$. These are precisely the estimates needed for (1).

## Counting along the path

A vertex with at most four items exists since $m<5n$. Its adjusted size is at most four, whereas some adjusted size is at least $M-1$. Sum (1) on the subpath between the two vertices and use nonnegativity to extend the sum to all edges. As the endpoints have suffix counts at most three,

$$
 M-5\le\tfrac12\sum_{ij\in E}S_{ij}+588Q^2/m
 =\tfrac12(3(n-1)-2\ell+N_1+N_n)+588Q^2/m
 \le 3n/2+3/2-\ell+588Q^2/m .
$$

It follows from $m\le3\ell+Q-4$ and $Q\le2M$ that

$$
 m\le9n/2+31/2-M+1764Q^2/m. \tag{3}
$$

Here $1764Q^2/m=o(M)$ since $Q\le2M$ and $Q=o(m)$. Absorbing this term already proves the additive $O(1)$ result. In fact (3) shows that $M=O_C(1)$ whenever $m\ge 9n/2-C$ for fixed $C$.

## Improving the constant

Now take a longest word. By [v1, Theorem 4.3] we have $m\ge\lfloor9n/2\rfloor-12\ge9n/2-25/2$. Thus $Q=O(1)$, $m=9n/2+O(1)$, and $\ell=3n/2+O(1)$. All errors in (2) are strictly less than one, so the integral inequalities in (2) hold with zero error.

Write $A=\max_v L_v$. The vertices with $N\ge2$ form an independent set, so $Q\le2A+1$ and, if $A\le4$, then $m\le4n+\lceil n/2\rceil$, which suffices. Assume $A\ge5$. Let $Z$ be the number of zeros among the suffix counts. Since at most two counts equal three,

$$
 \ell\le n-Z+\lceil n/2\rceil+2,
$$

so $Z=O(1)$. There is a vertex $c$ with $N_c\in\{1,2\}$ and $L_c\le4$, since otherwise $m\ge5(n-O(1))$.

Put $f_v=\mathbf 1_{N_v\in\{1,2\}}$ and $P_v=3L_v-f_v$. We have

$$
 |P_i-P_j|\le S_{ij}. \tag{4}
$$

Indeed, on $(2,1),(2,0),(3,0),(1,1)$ the adjusted sizes agree, and the only change of $f$ in this list is on $(2,0)$, costing one. On $(0,0)$ the sizes differ by at most one. If $(N_i,N_j)=(0,1)$, (2) forces $b_j-b_i\in\{0,1\}$, so $P_j-P_i\in\{-1,2\}$.

Let $r$ be the number of endpoints with suffix count three. Then

$$
 \sum_{ij\in E} S_{ij}\ge 3(A-4)+r. \tag{5}
$$

To see this, follow the path from $c$ to a vertex $x$ with $L_x=A$. By (4) the cost is at least $P_x-P_c\ge3(A-4)+1-f_x$. If the endpoint beyond or at $x$ has count three, its extra unit is already included when $f_x=0$. When $f_x=1$, the remaining segment costs at least one because its endpoint potentials differ modulo three. Likewise the segment from $c$ to the other endpoint costs at least one if that endpoint has count three. These segments have disjoint edge sets.

Since $N_1+N_n\le4+r$, (5) gives

$$
 2\ell\le3n+1-3(A-4),\qquad
 m\le 3\left\lfloor\frac{3n+1-3(A-4)}2\right\rfloor+2A-3.
$$

The right side decreases with integral $A\ge5$. At $A=5$ it is $3\lfloor 3n/2\rfloor+4$, as claimed.

Dropping the floor in the last inequality gives $m\le9n/2+(33-5A)/2$ for $A\ge5$. If $A\ge12$, this is at most $9n/2-27/2$, contradicting the lower bound. Thus $A\le11$, so $M\le12$ and $Q\le23$.

## Further consequence for near-optimal words

For any fixed $C$, every universal word with $m\ge9n/2-C$ has $Q=O_C(1)$ by (3). Thus $\ell=3n/2+O_C(1)$ and the sum of the nonnegative integral $S_{ij}$ is $O_C(1)$. Only $O_C(1)$ edges can have positive slack. At most four edges meet a vertex with count three. Every remaining zero-slack edge has suffix counts $(1,2)$ in some order and, by (2) with integral rounding, corresponding sizes $(a,a+1)$. Thus deleting $O_C(1)$ edges leaves path segments on each of which the sizes alternate between two successive integers, with the lower integer fixed on each segment. This conclusion need not identify the same lower integer on different segments.

## Sources and scope

- [v1] M. Anholcer, M. Bartkowiak, B. Bosek and J. Grytczuk, [First in, last out: fair drafts along a line and in the long run](https://arxiv.org/pdf/2612.02800v1), 1 December 2026. The proof uses the exact defect and pair budget on pp. 4–5, the final interval and heaviest edge results on pp. 5–7, and the construction on p. 8. Problem 7.1 is on p. 14.
- [v2] [Revision of 24 December 2026](https://arxiv.org/pdf/2612.02800v2), abstract and Problem 6.1 on p. 15. The revision gives an $O(\sqrt n)$ error and retains the constant-error question. The numbering in the proof is that of v1.

The argument applies for sufficiently large $n$. It gives neither the exact maximum nor an explicit starting value of $n$.

[v1]: https://arxiv.org/pdf/2612.02800v1
[v2]: https://arxiv.org/pdf/2612.02800v2#page=15
