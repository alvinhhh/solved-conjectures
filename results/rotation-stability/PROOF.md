# Linear stability for Xu's sharp stable-pair bound

Huibo Xu, [Counting Stable Matchings: One-Sided Entropy and Sharp Stable-Pair Bounds](https://arxiv.org/pdf/2612.30765v1#page=25), §9 p. 24, asks how close a near-extremal instance must be to an antichain of disjoint binary rotations covering the men.

**Answer.** Let a strict complete marriage instance have $n$ men, $n$ women, $m$ distinct stable pairs and $S$ stable matchings. Put $D=m/4-\log_2 S$. The rotation poset, with its original order retained under deletions, contains an antichain of $g$ binary rotations, each on two men involved in no other rotation, with
$$m-4g\le 20000D.$$
Thus at most $20000D$ men are uncovered and at most $10000D$ rotations need be deleted. For $n=0$ take $g=0$ and omit fractions. For $n>0$, when $S\ge 2^{(1-\varepsilon)m/4}$, the uncovered fraction of men is at most $10000\varepsilon$. The order in $\varepsilon$ is sharp.

This measures distance in the rotation poset with its incidence data. Deleting a rotation here just restricts the poset. We make no assertion about preference-list edits or the effect of removing people and then computing stable matchings again.

## A quantitative version of Xu's Lemma 7.2

For a loopless multigraph $G$ with labeled edges put $B=v+2e$ and $\Gamma=3/(2\sqrt2)$. Let $q$ count isolated double-edge components. Let $b$ sum $B$ over all components *except* two-vertex components with one, two or three edges. We claim that the number $Z$ of matchings satisfies
$$Z(G)\le 2^{B/4-b/20000}\Gamma^q.$$

Induct on the vertex count, using multiplicativity to assume connectedness. The empty graph gives equality, and the one-vertex case is immediate. For two vertices joined by $k$ edges the assertion is equality for $k=1,2,3$. For $k\ge4$ use $5<2^{10(1/4-1/20000)}$ and $(k+2)/(k+1)\le6/5<2^{2(1/4-1/20000)}$.

For at least three vertices choose a minimum degree vertex $x$ of degree $d$. Branch on leaving $x$ unmatched or using one of its $d$ labeled edges, deleting $x$ or both endpoints respectively. For each remaining graph $H$ write
$$w=B(G)-B(H),\qquad L=b(G)-b(H),\qquad r=2^{-w/4}\Gamma^{q(H)}.$$
If $h$ edges are removed, $w\ge 2h$. Every exceptional component of $H$ has an edge to the deleted vertices in $G$, so $q(H)\le h$ and $L\le w+8h\le5w$.

The estimates in [Xu, pp. 19–20, (16)–(20)](https://arxiv.org/pdf/2612.30765v1#page=20) give $\sum r\le 99/100$. For clarity, these are the pre-rounding upper bounds from that case split, counting one term per labeled edge plus the unmatched term. Each is below $99/100$ by direct substitution, for example using $2^{-1/4}<841/1000$ and $\Gamma<1061/1000$.

| Minimum degree and neighbors | Upper bound |
|---|---|
| $d=1$, neighbor of degree 2 | $2^{-3/4}+3/8$ |
| $d=1$, higher neighbor degree | $2^{-3/4}\Gamma+9/32$ |
| $d=2$, two neighbors, $t=0,1,2$ of degree at least three | $2^{-5/4}\Gamma^t+(2-t)9/32+t\,27/128$ |
| $d=2$, one neighbor | $2^{-5/4}\Gamma+\Gamma/2$ |
| $d\ge3$ | $24/25$ |

Here is the calculation behind the table. The unmatched branch has $w=1+2d$, and $q(H)$ is at most the number of neighbors with remaining degree at least two. For a neighbor $y$ of degree $D$ joined to $x$ by $s$ edges, the matched branch deletes $d+D-s$ edges. Each new double component uses at least one of the $d+D-2s$ edges from $x,y$ to survivors. Hence the contribution per labeled edge is at most
$$
  2^{-1/2-(d+D-s)/2}\Gamma^{d+D-2s}.
$$
For fixed $d,s$ this decreases by a factor $3/4$ per unit increase in $D$. Using the smallest possible $D$ in each case gives the first four rows. In the last row the expression increases with $s$ at fixed $d,D$. For at least two neighbors take $s\le d-1$, $D\ge d$. For just one take $s=d$, $D\ge d+1$. Together with the unmatched term this gives the common upper bound
$$
 2^{-1/4}(3/4)^d + d\, 2^{-(d+2)/2}\Gamma^2.
$$
Both terms decrease for integers $d\ge3$, and at three they are below $9/25$ and $3/5$ respectively.

To keep this slack uniformly after charging $L$, use $\Gamma<2^{1/8}$ and $q(H)\le w$, giving $r\le2^{-w/8}$. Thus
$$\sum r2^{L/80}\le\sum 2^{-w/16}\le1+d2^{-d/8}\le9,$$
since every branch deletes at least $d$ edges and $2^u\ge u$ for $u\ge0$. By Hölder with interpolation weight $80/20000=1/250$,
$$\sum r2^{L/20000}\le(99/100)^{249/250}9^{1/250}<1.$$
The strict inequality follows from $9\cdot 99^{249}<100^{249}$. The left side is exactly the sum of the inductive upper bounds divided by the desired bound as $b(G)=B(G)$ and $q(G)=0$. This proves the claim.

## Applying the graph estimate

We use the rotation representation and the shrinking argument of [Xu, §§7.1–7.4](https://arxiv.org/pdf/2612.30765v1#page=19). The $S$ stable matchings correspond to antichains. Each rotation is a labeled hyperedge on its male participants. Intersecting hyperedges are comparable, and
$$m=n+\sum_\rho |\rho|,\qquad a=\sum_\rho (|\rho|-2).$$
Shrink each hyperedge to any pair, obtaining $G$ with $B=m-a$. Antichains remain matchings. Each omitted incidence touches at most two components of $G$, those of the retained edge and the omitted vertex. An untouched component on two vertices can have only one edge. Otherwise the first two rotations in that component along a linear extension swap the same partners back, violating strict monotonicity. In particular $q\le2a$.

Keep the untouched single-edge components for now. Among their rotations take a maximal matching of $p$ comparable pairs in the comparability graph. In a uniform matching of $G$ each such component is selected independently with probability $1/2$. An antichain cannot select both endpoints of any of these $p$ pairs. Consequently
$$S\le (3/4)^p Z(G)\le (3/4)^p 2^{m/4-b/20000}(\Gamma^2 2^{-1/4})^a.$$
As $\Gamma^2 2^{-1/4}<2^{-1/16}$ and $3/4<2^{-1/3}$, we have $D\ge b/20000+a/16+p/3$.

Discard both endpoints of every matched pair. By maximality the remaining $g$ rotations are incomparable in the original poset, and their men belong to no other rotation. Each discarded exceptional component touched by an omission costs at most eight in $B$, and at most $2a$ components are touched. Hence
$$m-4g\le a+b+16a+8p\le 20000D.$$
By the incidence identity, $m-4g$ counts the uncovered men plus all incidences of discarded rotations. Finally $(n-2g)/n\le 2(m-4g)/m$, using $n-2g\le m-4g$ and $m\ge4g$. This gives the stated fractions.

## Sharpness and scope

For sharpness take $t$ independent binary blocks from Xu §7.4 and one fixed couple. Rank all internal partners first. Then $S=2^t$, $n=2t+1$, $m=4t+1$. At $\varepsilon=1/(4t+1)$ the hypothesis is exact, yet at least $1/(2t+1)$ of the men must remain uncovered. This proves sharpness of the linear order for coverage.

Xu proves the sharp bound and exact equality structure. The additional steps here are a uniform penalty for all other graph components and a count of the comparabilities between the remaining binary rotations. See the [verification notes](README.md#verification) for the division between the written argument and the conditional Lean proof.
