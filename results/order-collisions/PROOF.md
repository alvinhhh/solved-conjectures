# When forgetting the edge weights preserves every order class

In [Question 8.4](https://arxiv.org/pdf/2612.39302v1#page=12), Yaqubi and Mirzavaziri ask which graphs give exactly $N(G)$ distinct polynomials $E_{G,<}(x,y,t)$. We give a characterization by forbidden linear balances between matching counts. At each fixed cycle rank there is one finite list of tests for graphs of **arbitrary size**. The tests are functions of the rank, the signed cycle vectors, the cycle lengths and matching polynomials of vertex deletions. They use no vertex orders as input. In particular, the characterization is fixed-parameter tractable in the cycle rank. The [examples](FAMILIES.md) give direct structural descriptions, including arbitrary simple graphs of cycle rank at most two and graphs consisting of any number of internally disjoint paths with common endpoints.

## The data

Let $G$ be a finite simple graph with $n$ vertices and $r=|E|-n+\#\mathrm{components}$. A supported permutation sends each vertex to itself or a neighbor. Its monomial has exponents given by the number of cycles (including singletons), the number of fixed points and the number of vertices sent to a later vertex. The sum of these monomials is $E_{G,<}$. In the paper $N(G)$ is the product over blocks $B$ of $\lceil T_B(1,0)/2\rceil$, with $T$ the Tutte polynomial.

By [§6 of the paper](https://arxiv.org/pdf/2612.39302v1#page=8), there are $N(G)$ similarity classes. Orders in one class always give the same polynomial. Two orders are similar precisely when the **absolute** circulations agree on every simple cycle. Here a circulation is the number of ascents minus the number of descents on a traversal. The nontrivial implication follows from Lemma 6.2 as in the proof of Theorem 6.3(ii). Thus we must detect a coincidence between two different absolute circulation profiles.

Choose a spanning forest with reference directions on all edges, including the $r$ chords outside the forest. Direct the fundamental cycle $C_i$ of chord $i$ forward on that chord. For each other simple cycle choose one traversal. Let $a_C\in\{-1,0,1\}^r$ be the signed incidence on the chords of that traversal. Write $l_C$ for its length. In particular $a_{C_i}=e_i$.

We need one table $D_b$ of nonnegative integers for each $b\in\{-1,0,1\}^r$. A flow with these chord values, if it exists, is unique since a forest supports no nonzero circulation. Form it by summing the directed fundamental cycles multiplied by the respective $b_i$. Unless its nonzero edges are a disjoint union of directed simple cycles with unit flow, set $D_b=0$. The empty union is allowed. In a valid union let $s$ count its cycles and $U$ be its vertices. If $m_j(H)$ counts matchings of size $j$ in $H$, set
$$
 D_b(s+j+f,f)=m_j(G-U),\qquad f=n-|U|-2j,
 \qquad 0\le2j\le n-|U|,
$$
and put zero in every other cell. All cycles in the union have length at least three. A matching records the transpositions and the remaining vertices are fixed. Each permutation is represented once, since the union has specified directions.

## The criterion

For $d=2r$ put $H=4[4(d+1)]^d$. Use integer vectors $z$ in the box $[-H,H]^r$ passing
$$
 z_i\equiv l_{C_i}\pmod2,\qquad |a_C\cdot z|\le l_C-2\quad\text{for every simple cycle }C. \tag{1}
$$
For a pair $z,z'$ passing (1), ignore it if $|a_C\cdot z|=|a_C\cdot z'|$ for every $C$. Otherwise impose the following test. Form the integer matrix
$$
 R_{h,b}=\mathbf1_{b\cdot z=h}-\mathbf1_{b\cdot z'=h},\qquad -rH\le h\le rH .
$$

**Theorem.** The graph gives exactly $N(G)$ polynomials if and only if **each tested pair** has at least one nonzero entry in
$$
 (RD)_{h,(u,f)}=\sum_b R_{h,b}D_b(u,f). \tag{2}
$$
For rank zero there are no tested pairs. For any rank, the matrices $R$ can be listed in advance from $r$ alone. Cycle data only determine which tests apply. In (1) even the lengths need only be retained up to $rH+2$ together with their parities. The full graph still enters the matching counts.

The point of the cutoff is that the feasible circulations themselves can be unbounded as the graph varies at fixed rank. Even a single long cycle has arbitrarily many absolute circulation classes. Testing all classes without a cutoff would lose fixed-parameter tractability.

## Realizability and the polynomial

If $z_i$ is the circulation of an order around $C_i$, then every circulation is $a_C\cdot z$. Indeed, signed cycles are determined as flows by their chords. An order must satisfy (1). Conversely, **without any box restriction**, every point satisfying (1) is realized by an order.

To see this, give each forest edge reference value 1 and set the chord values to give the prescribed $z_i$. The resulting edge values $h_e$ are odd by (1). For each reference edge $uv$, introduce arcs $uv,vu$ of lengths $(1-h_e)/2,(1+h_e)/2$. All directed simple cycles of length at least three have length at least one in this system by (1), and two-edge backtracks have length one. Take integral shortest distances $p_v$ from an extra source with zero arcs to every vertex. Then $h_e+2(p_v-p_u)$ belongs to $[-1,1]$, so by parity is a sign. These signs preserve the prescribed circulations. Orient each edge according to its sign. A directed cycle would violate (1), hence a topological order realizes the signs.

For fixed $(u,f)$ the number of permutations with those cycle and fixed-point counts and with $e$ excedances is
$$
 \sum_{b:\ b\cdot z=2e-(n-f)}D_b(u,f). \tag{3}
$$
Indeed every transposition has one ascent and one descent. Each directed long cycle contributes its circulation to twice the number of ascents minus the number of moved vertices. This proves (3). Consequently a tested pair giving zero in (2) witnesses a collision. It remains to prove that testing inside the box always suffices.

## An integer compression lemma

Given $w\in\mathbb Z^d$, there exists $w^*\in[-H,H]^d\cap\mathbb Z^d$ congruent to $w$ coordinatewise modulo two such that for **every** $a\in\{-1,0,1\}^d$,
$$
 \operatorname{sgn}(a\cdot w^*)=\operatorname{sgn}(a\cdot w),
 \qquad |a\cdot w^*|\le |a\cdot w|.
 \tag{4}
$$

Put $B=4(d+1)$, so $H=4B^d$. If $M=\|w\|_\infty>H$, partition the unit cube into $B^d$ half-open boxes of side $1/B$. Two of the $B^d+1$ fractional-part vectors of $jw/M$ for $0\le j\le B^d$ share a box. Subtracting gives an integer $1\le k\le B^d$ and $v\in\mathbb Z^d$ with $\|kw/M-v\|_\infty<1/B$. Set $w'=w-2v$.

For a ternary row put $A=a\cdot w$, $t=a\cdot v$. Then $|t-kA/M|<1/4$. If $A=0$ the integer $t$ is zero. If $A\ge1$, then $t\ge0$ by integrality, and
$$
 A\ge A-2t>(1-2k/M)A-1/2>0.
$$
The negative case follows by negation. This proves (4) for one step. Every extremal coordinate of magnitude $M$ has corresponding $v_i=\pm k$ of the same sign, hence strictly decreases in magnitude. Other magnitudes cannot increase. Iterate until $M\le H$. The parity does not change.

## Compressing an actual collision

Take any two nonsimilar orders giving equal polynomials, with vectors $z,z'$. Apply (4) to their concatenation. The new vectors still satisfy (1) by testing rows $(a_C,0)$ and $(0,a_C)$. The original witnesses to unequal absolute circulation survive, because equality of absolute values is the vanishing of one of $(a_C,a_C)$ or $(a_C,-a_C)$.

For every fixed $(u,f)$, match the two multisets of permutations in (3) by their original excedance counts. For each matched pair of chord vectors $b,c$, the ternary row $(b,-c)$ vanishes on $(z,z')$. It still vanishes after compression. Thus **the same pairing** gives equality of the two new histograms, even if formerly distinct counts merge. This yields a tested pair with zero in (2), completing the equivalence.

## Cost

There are at most $2^r-1$ simple cycles. List them by taking the symmetric difference of fundamental cycles for every nonempty subset of chords and retaining connected 2-regular supports. This works by the same forest uniqueness argument over the two-element field. The $3^r$ directed flow candidates follow directly from the signed fundamental cycles.

To compute any required matching polynomial, enumerate subsets of the surviving chords that form a matching, delete their endpoints and omit all unused chords. The remaining edges are a forest. Count its matchings by the two rooted-tree states, according as a vertex is already matched to its parent or free to take at most one child edge. Keep a variable marking matching size. This uses $2^r$ times polynomial work per directed flow.

Finally there are at most $(2H+1)^{2r}$ pairs. All arrays have sizes bounded by a function of $r$ times a polynomial in $n$, and their counts have polynomial bit length since they count permutations or matchings. Even direct evaluation takes $2^{O(r^2\log(r+1))}$ times polynomial bit complexity in the graph size. A failed test supplies two explicit orders by the shortest-path construction.
