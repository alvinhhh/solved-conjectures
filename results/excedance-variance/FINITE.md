# Three colors with only the two moments of Theorem 5.2

Use $x,y>0$ and the notation $q,B,O$ in the [main theorem](PROOF.md). All cycle sums omit lengths one and two. These refinements retain exactly the scalar inputs of [Yaqubi–Mirzavaziri, Theorem 5.2](https://arxiv.org/pdf/2612.39302v1#page=7).

## 1. A larger finite-size correction

For $n\ge3$ let $N$ be the largest odd integer at most $n$. Then
$$
\boxed{\quad\frac{18}{1-\rho}(q-O)\le B-9O,\qquad
\rho=\min\{1/7,3/N\}\quad(\chi\le3).\quad}
$$
In particular **21 works through $n=22$**. This is a sufficient estimate. No optimality in $n$ is claimed here.

A bipartite graph is immediate. Fix three nonempty classes of sizes $r_i$ and let $u_i$ be the largest odd integer at most $r_i$. In class $i$ choose signs uniformly with sum zero for even $r_i$ or sum $+1$ or $-1$ equiprobably for odd $r_i$. By squaring the sum, the magnitude of the resulting negative pair correlation is $1/u_i$ for $r_i\ge2$. Use the same formal cap for singletons, for which there is no pair constraint. Put
$$
A=\sum_{i=1}^3\frac{u_i}{1+u_i},\qquad
\rho_*=\frac3A-1 .
$$
Concavity of $z/(1+z)$ and $\sum_i u_i\le N$ give $\rho_*\ge 3/N$. We may use any $0\le\rho\le\min(1/7,\rho_*)$, including the sharper size-dependent endpoint.

Choose probabilities $p_i$ summing to one with
$$
\frac{1+\rho}{3}\frac{u_i}{u_i+1}\le p_i\le\frac{1+\rho}{3}.
$$
The lower bounds sum to at most one and their upper bounds sum to at least one. Take color $i$ as the middle priority with probability $p_i$ and order the remaining two arbitrarily. For that middle class use balanced signs mixed with independent fair signs to realize pair correlation $-\rho_i$, with
$$
\rho_i=\frac{1+\rho}{3p_i}-1\in[0,1/u_i].
$$
For a singleton take a fair sign. Other classes can take positive signs. Sort by signed priority, breaking ties arbitrarily.

For a given directed cycle let $t_i$ count vertices of color $i$ with differently colored neighbors on the cycle. Write $d^2$ for the square of the grouped color circulation, unchanged by permutations of the three colors since these act by cyclic shifts or reversal. When $i$ is middle, only signs of color $i$ occur in the circulation, the squared coefficients sum to $t_i$, and the coefficient sum has square $d^2$. Hence
$$
\mathbb E_{\rm order}d_C^2
=\sum_i p_i\big((1+\rho_i)t_i-\rho_i d^2\big)
=(1+\rho)t_C/3-\rho d^2 .
$$
For a singleton the two terms involving $\rho_i$ cancel since $t_i=d^2$. Write $t_C=\sum_i t_i$ and $o_m=m\bmod 2$. Triangles give one. Four-cycles have $t_C\le2$. For odd $m\ge5$ use $d^2\ge1$ and $t_C\le m$. For even $m\ge8$ use $t_C\le m$. After subtracting $o_m$ and dividing by $m^2-9o_m$ each of these nontriangular cases costs at most $(1+\rho)/24$. For $m=6$ the cyclic word of steps $\pm1\bmod 3$ has an even number of changes. With no change $t_C=6,d^2=4$, giving $(1-\rho)/18$. Otherwise $t_C\le4$, giving at most $(1+\rho)/27$. Now $(1+\rho)/24\le(1-\rho)/18$.

## 2. Sharp six-vertex coefficient over all positive weights

For $n=6$ and $\chi\le3$,
$$
\boxed{\quad22(q-O)\le B-9O\qquad(x,y>0).\quad}
$$
The coefficient is best possible as a uniform constant over positive $x,y$. For $x,y\ge1$ the last section here proves the best coefficient is 33. For $n\le5$ there is no positive excess. For any fixed $n\ge6$ the six-vertex obstruction plus isolates also rules out a uniform coefficient above 22.

**Proof.** Assume $q>O$. The grouped order of any proper three-coloring then has some hexagon colored $ABCABC$ up to rotation and reversal. Otherwise all squares equal parity on lengths at most six. Label this hexagon $012345$ in order. Each additional edge is a chord $i(i+2)$ modulo six, as opposite vertices share a color. Denote the chord index set by a string. Modulo the dihedral action there are only 13 possibilities.

Let $s=xy$ and $t=s^2+x$. A four-cycle has residual partition function $s^2$ or $t$ according as the remaining pair is a nonedge or an edge. Five- and six-cycles have residual weights $s,1$. Write $a,b,c,d$ for their **undirected** counts in those four categories. Thus
$$
P=\frac{Z(B-9O)}{8x}=4(as^2+bt+cs)+9d,\qquad
R=\frac{Z(q-O)}{8x}.
$$
The grouped order gives $R\le h$, the number of cyclically repeated three-color hexagons. Equivalently, count the complete pairs of chords $i,i+3$. If there are $f$ such pairs, $h=1$ when $f=0$ and $h=2^{f-1}$ otherwise, by the parity of matching switches. The following table includes explicit alternative upper bounds when needed. Orders are listed from least to greatest.

| Chords | $(a,b,c,d)$ | $h$ | Additional bound on $R$ | Witness order |
|---|---|---:|---|---|
| none | 0,0,0,1 | 1 | 0 | 012543 |
| 0 | 0,0,1,1 | 1 | 0 | 012543 |
| 01 | 0,1,2,2 | 1 | $t$ | 013254 |
| 02 | 1,0,2,1 | 1 | 0 | 012543 |
| 03 | 1,0,2,1 | 1 | 0 | 012543 |
| 012 | 0,3,4,3 | 1 | | |
| 013 | 2,1,4,2 | 1 | $s^2+t$ | 013254 |
| 024 | 3,0,3,1 | 1 | $s^2$ | 012543 |
| 0123 | 1,5,8,5 | 1 | | |
| 0124 | 3,3,7,3 | 1 | | |
| 0134 | 4,2,8,4 | 2 | $2(s^2+t)$ | 014325 |
| 01234 | 3,7,14,8 | 2 | | |
| 012345 | 3,12,24,16 | 4 | | |

The entries are small direct counts. For each 4-, 5-, or 6-subset fix its first vertex to be its minimum label and list permutations of the others with second label below the last. Retain only cycles with all consecutive edges present, including the closing edge. For the witness orders only four-cycles can exceed parity. The nonzero lists are $0132$ for chords 01, $0132,0135$ for 013, $0124$ for 024, and $0132,0135,0234,0435$ for 0134. Each adds one residual weight to $R$ for that order. The [checker](verify.py) also enumerates all 120 orders up to rotation and reports the componentwise minimal cost vectors.

In the rows without a witness, $9d\ge22h$. In rows 01, 013 and 0134 one has $9d=18h$ and the four-cycle part of $P$ is at least four times the witness bound. In row 024, $P=12s^2+12s+9\ge33\min(1,s^2)$ by considering $s\le1$ and $s\ge1$ separately. This proves $P\ge22R$ throughout.

For row 01 in fact $R=\min(1,t)$. If $D,D'$ are the circulations of $012345,021345$ and $T,T'$ those of $012,123$, then $D-D'=T+T'$ and the circulation of $0132$ is $T-T'$. Since $T,T'=\pm1$, some listed even cycle is nonzero and contributes at least its residual weight. This matches the two upper bounds. With $x=1$ and $y\downarrow0$ the ratio $P/R=22+8y+4y^2$ approaches 22. The limit is used only for sharpness.

## 3. Two sharp six-vertex inequalities when both parameters are at least one

In this section $P$ denotes the unscaled uniform total specified in the table, equal to $8$ times the preceding $P$ at $x=y=1$.


For $n=6$ and $x,y\ge1$, in particular the uniform law, three-colorability implies **both**

$$
\boxed{\quad q-O\le 4/25,\qquad 33(q-O)\le B-9O.\quad}
$$

Both constants are attained under the uniform law, on different graphs. For graphs with no cycle longer than five, the stronger equality $q=O$ holds whenever they are three-colorable, for all positive weights. Indeed the grouped color order has squared circulation $o_m$ on every cycle of length $3,4,5$.

**Proof for six vertices.** In a grouped three-color order, take each color step around a proper cycle to be $+1$ or $-1$ modulo 3. Let $w$ count steps from color 2 to 0 minus steps from 0 to 2, with colors numbered 0, 1, 2. The sum of the signed steps equals $3w$ by telescoping the ordinary color differences. To obtain circulation, reverse the signs of wraparound steps, giving $3w-2w=w$. Thus for lengths at most five the squared circulation is as above. At length six it is zero except for a cyclic repetition $ABCABC$ or its reverse, when it is four. Call such an undirected Hamilton cycle counted, and let $h$ be their number for a chosen coloring. The two directed permutations around each counted hexagon have weight $x$ each. Hence

$$
0\le Z(q-O)\le 8xh,
$$

where $Z$ is the partition function. A coloring with $h=0$ settles the claim. Assume $q>O$, so every three-coloring must have $h>0$.

Label the vertices along one counted cycle $0,1,\dots,5$. Its opposite pairs are the three color classes. The only possible further edges are the chords $e_i=\{i,i+2\bmod6\}$ with indices read modulo 6. Between each pair of color classes the hexagon already supplies a perfect matching. An alternative matching is available precisely when both chords in an opposite pair $e_i,e_{i+3}$ are present. Let $f$ be the number of such complete pairs. Every counted cycle chooses one matching per class pair. Switching one matching switches the union between a hexagon and two triangles, as seen by composing the three bijections on two-element sets. Therefore $h=1$ for $f=0,1$, $h=2$ for $f=2$, and $h=4$ for $f=3$.

If there are chords of just one parity and fewer than three, the other parity is independent and its complement bipartite. This yields an unbalanced three-coloring, impossible for $q>O$. The same holds with no chords. If there are chords of both parities, either two chord indices are consecutive or the only two are opposite. In the latter case take indices $0,3$. Vertices 1 and 4 have degree two, so the original hexagon is the only Hamilton cycle. The proper word $ABCACB$ around it gives $h=0$, again impossible.

It follows that for $h=1$ the graph contains the first or second template below, up to dihedral symmetry. For $h=2$ or $4$ it contains the third or fourth, respectively. The entries use uniform weights. $N_m$ is the total number of length-$m$ cycles over all supported permutations, counting both directions, and $P=16(N_4+N_5)+36N_6=Z(B-9O)$.

| Chord indices added to the hexagon | $h$ used | $Z$ | $N_4$ | $N_5$ | $N_6$ | $P$ |
|---|---:|---:|---:|---:|---:|---:|
| $0,1$ | 1 | 50 | 4 | 4 | 4 | 272 |
| $0,2,4$ | 1 | 61 | 6 | 6 | 2 | 264 |
| $0,1,3,4$ | 2 | 116 | 16 | 16 | 8 | 800 |
| all six | 4 | 265 | 54 | 48 | 32 | 2784 |

These are finite counts with a recurrence independent of order search. For a vertex $u$, sum over all directed cycles through $u$, including its singleton and possible transpositions. For each such cycle $C$, add the smaller graph's count $Z(G-V(C))$ to $Z$ and add $N_m(G-V(C))+\mathbf1_{|C|=m}Z(G-V(C))$ to $N_m$. Start at $Z(\varnothing)=1$, $N_m(\varnothing)=0$. The [checker](verify.py) independently enumerates all $6!$ successor tuples for each row.

Adding edges cannot decrease these nonnegative totals. At $x,y\ge1$ every permutation has weight at least $x$, so the actual $Z$ and $Z(B-9O)$ are at least $x$ times the table entries. Each row has $Z\ge 50h$ and $P\ge264h$. Combining with $Z(q-O)\le8xh$ gives both inequalities.

**Sharpness without order search.** For the first template, let $D,D'$ be the circulations around $012345$ and $021345$, and $T,T'$ those around triangles $012,123$. The directed four-cycle $0132$ has circulation $T-T'$, while $D-D'=T+T'$. Each triangle has circulation $\pm1$, so at least one even cycle has nonzero circulation. Its two directions and fixed complement give at least 8 unnormalized excess above $ZO$ under uniform weights. This matches the grouped upper bound and gives $8/50=4/25$.

For the second template, start with the directed triangle $024$ of circulation $s=\pm1$. Replacing each of its edges in turn by the corresponding two-step path on the hexagon changes the circulation by $\delta_i$. If any resulting four-cycle has nonzero circulation the same lower bound follows. Otherwise each $\delta_i=-s$, and doing all replacements gives hexagon circulation $s-3s=-2s$. Again the excess is exactly 8, so the ratio is $8/264=1/33$.

**Application beyond clique number.** For the uniform wheel $K_6-E(C_5)$ the [hand counts](WHEELS.md) are $Z=108$, $Zq=74$, $ZO=42$, $ZB=1250$. Thus $q-O=8/27>4/25$ and $33\cdot32=1056>872=Z(B-9O)$. Either same-statistic test certifies four colors on this graph of clique number three. Theorem 5.2's displayed inequality permits three. The bounds with $33$ and $4/25$ here assume six vertices and $x,y\ge1$. The coefficient $22$ in §2 holds on six vertices for all $x,y>0$.
