# Width of configurations of chains

Let $W(k)$ denote the supremum of widths in Definitions 5.1, 5.3 and 5.4 of Cao, Qi and Wang (CQW), [*Directed k-Disjoint Shortest Paths in Polynomial Time*, arXiv:2611.34013v1](https://arxiv.org/abs/2611.34013v1). Put $L=\lceil\log_2(2k)\rceil$.

**Theorem.** For $k\ge2$,
$$
 W(k)\le 4k+2\cdot 10^6 k^2 L^2.
 \tag{A}
$$
For all sufficiently large $k$,
$$
 W(k)\ge k\log_2 k/16384.
 \tag{B}
$$
This answers [CQW Question 11.2](https://arxiv.org/pdf/2611.34013v1#page=62). It also rules out a linear bound for their width parameter. The two orders remain different. No graph realization is assumed in (A).

The proof counts small, well-separated obstructions to sorting. We distinguish the length of the cheaper cycles witnessing an obstruction. Many separated obstructions in one small region force an obstruction with shorter cycles there. Thus at the smallest available cycle length bound only polynomially many pieces need to be counted. An interface construction using two monotone coordinates permits cuts of quadratic cost. A cut on one chain reduces the current count by a constant factor. When the count vanishes, a directed distance argument subdivides the region until every nonsortable piece has lost at least half the active chains.

## 1. Setup and dependencies

Write $p_{ij}=\pi_i-\pi_j$, including $p_{ii}=0$, and put
$$
 d(x,y)=\max_{i,j}|p_{ij}(x)-p_{ij}(y)|,\qquad
 \ell(x,y)=\max_i (\pi_i(y)-\pi_i(x)).
$$
Use the minimum cross distance for two nonempty sets. All subconfigurations retain the ambient $k$ potentials and the induced chain lists. Write $T(X)=\{i:X_i\ne\varnothing\}$, $m=|T(X)|$, and take the empty diameter to be zero.

In $u\preceq_i v$ all $p_{ij}$ weakly increase. When all are equal the order also requires $\pi_1(u)\le\pi_1(v)$. When all pair coordinates agree, all potential increments coincide, so any one potential gives the same tie break. A chain is strictly ordered in this relation and two vertices are tied precisely when all potentials coincide. Distinct vertices may have distance zero. If $u\preceq_i v$, then
$$
 \ell(u,v)=\pi_i(v)-\pi_i(u),\qquad
 d(u,v)=\max_j(p_{ij}(v)-p_{ij}(u)).
 \tag{1}
$$
Indeed the increment of $\pi_i$ is largest and $d$ is the range of the potential increments. In particular distance between two vertices on a chain cannot decrease upon extending the interval at either end.


A processed vertex is held if it has an unprocessed neighbor on its own chain or an unmet demand on another chain. Chain $X_l$ encloses a vertex $v$ from a different chain if there are vertices of $X_l$ weakly below and weakly above it in $\preceq_l$. Let $p^*$ be the last below and $q^*$ the first above. The respective sets are initial and final parts of the chain, since $\preceq_l$ is transitive. If the bounds agree, the common vertex is tied with $v$ and must be processed. Otherwise two consecutive vertices anywhere in $[p^*,q^*]$ suffice and are required. A nonenclosing chain imposes no demand. The width $w(X)$ is the minimum over vertex orders of the maximum number held at a prefix.

We use CQW Lemmas 6.3, 6.6 and 7.1 in the following form.

* Sortability is hereditary. Configurations at a single position are sortable, as are configurations with at most two active chains (a singleton index has selector $\pi_i$, and empty chains impose no conditions). A sortable configuration has width at most $4k$.
* In a nonsortable configuration, for every bipartition of the active indices, one side contains the support $C$ of a cheaper cycle. Writing $f_i,e_i$ for the first and last vertices of the indicated configuration, this means a cyclic permutation $\sigma$ of $C$, $|C|\ge 2$, with
$$
 \sum_{i\in C} w_{i,\sigma(i)}<0,\qquad
 w_{ij}=\pi_i(f_i)+\ell(f_i,e_j)-\pi_j(e_j).
 \tag{2}
$$
In fact the sum is the CQW deficit, by cancellation and (1). If neither side had such a cycle, Lemma 7.1 would supply both selectors. In particular $w_{ii}=0$.

We also use the serial processing rule of CQW Lemmas 8.7–8.8, whose proof for the required witnesses is included in §3. No graph realization or additional path monotonicity is assumed.

## 2. Short obstructions

For $b\ge2$, say $Z$ has property $Q_b$ if every red-blue coloring of its active chains has a monochromatic cheaper simple cycle of length at most $b$. A loop is never cheaper. A single-position configuration cannot have $Q_b$, since the cycle weights then telescope. Here we use weights
$$
 w^Z_{ij}=\max_a\{p_{ia}(f_i^Z)-p_{ja}(e_j^Z)\},
 \qquad p_{ia}=\pi_i-\pi_a,
 \tag{3}
$$
with first and last chain vertices of the indicated configuration. This is (2) written as a maximum, and the sum of the weights on a cheaper cycle is strictly negative. Weights on existing indices cannot increase when enlarging the configuration, by weak monotonicity of every own pair coordinate. Thus $Q_b$ is preserved upon enlargement. CQW Lemma 7.1 implies that every nonsortable configuration has $Q_k$.

Consider a family of nonempty subconfigurations with
$$
 d(U,V)>4\max\{\operatorname{diam}U,\operatorname{diam}V\}
 \tag{4}
$$
for every two distinct members. On a common chain the members occur in disjoint ordered stretches. Otherwise a vertex of one would lie between two vertices of the other, contradicting (1) and (4). For each member $U$ and active chain $i$ choose $u_i\in U_i$. Let $I_{ij}(U)$ be the closed interval between $p_{ij}(u_i)$ and $p_{ij}(u_j)$.

**Comparing two members.** If the orders on $i,j$ agree, $I_{ij}(U)$ meets $I_{ij}(V)$, since one endpoint goes weakly up and the other weakly down. If the orders disagree, assume $U$ comes first on $i$ and $V$ first on $j$. Write $a=\operatorname{diam}U$, $a'=\operatorname{diam}V$, $D=d(u_i,v_i)$. Choose $r$ with $p_{ir}(v_i)-p_{ir}(u_i)=D$ and note $p_{jr}(v_j)\le p_{jr}(u_j)$. Both endpoints for $U$ lie within $a$ of $p_{ir}(u_i)-p_{jr}(u_j)$, and likewise for $V$. Thus
$$
 \min I_{ij}(V)-\max I_{ij}(U)\ge D-a-a'>2\max(a,a').
 \tag{5}
$$
Moreover **the transposition of $i,j$ is cheaper on the union**. In (3), the first $i$-vertex and last $j$-vertex of the union can be bounded using $u_i,u_j$, giving
$$
 w^{U\cup V}_{ij}\le\max_s\{p_{is}(u_i)-p_{js}(u_j)\}\le p_{ij}(u_i)+a.
$$
Similarly $w^{U\cup V}_{ji}\le-p_{ij}(v_i)+a'$, and (5) makes the sum negative.

If the orders agree, the transposition cannot be cheaper in both members. For instance when $U$ comes first on both, (3) gives
$$
 w^U_{ij}+w^V_{ji}\ge p_{ij}(e_j^U)-p_{ij}(f_j^V)\ge0,
$$
using the $i$-term in each maximum and monotonicity on $j$. Swap $i,j$ and add.

### 2.1. The shortest level

Any family satisfying (4) all of whose members have $Q_2$ has size at most $k^4$.

Choose one cheaper transposition in each member using the constant coloring. Group by that pair $r,s$. Within the group, the orders on $r,s$ are opposite by the comparison just proved. For each other index $j$ occurring in the group choose a minimum-diameter member $U(j)$ containing it. In every member $V$, color $r$ red and $s$ blue. If $j$ is present and $V\ne U(j)$, color $j$ according as the comparison of $V$ with $U(j)$ on $j$ agrees with $r$ or $s$. For $V=U(j)$ choose either color.

Every red occurrence of $j$ has $I_{rj}(V)$ meeting $I_{rj}(U(j))$. The latter interval has length at most $\operatorname{diam}U(j)$, so no two such occurrences can have the gap in (5). Hence the red occurrences agree with the order on $r$. Similarly blue ones agree with $s$. Choose a monochromatic cheaper transposition in each member by $Q_2$. A fixed pair with a fixed color cannot recur, since the orders on that pair would agree. Thus each group has at most $2\binom k2$ members and there are at most $\binom k2$ groups, as required.

### 2.2. Shortening in a union

If $b\ge3$ and at least $2k^2$ members satisfying (4) have $Q_b$, their union $Z$ has
$$
 Q_{b'},\qquad b'=\max\{2,\lfloor7b/8\rfloor\}. \tag{6}
$$

Fix a coloring of $Z$. If any two members have opposite orders on any same-color pair present in both, the transposition is cheaper on $Z$ by (5) and the weight comparison. Otherwise **for every same-color pair, all members containing the pair are ordered consistently on its two chains**. The order is allowed to depend on the pair.

Choose a monochromatic cheaper cycle of length at most $b$ in each member. If $U$ is before $V$ on chain $j$, formula (3) gives
$$
 w^Z_{ih}\le w^U_{ij}+w^V_{jh} \tag{7}
$$
whenever the indicated indices are present. Indeed at any common coordinate in the two maxima the middle terms sum to $p_{ja}(f_j^V)-p_{ja}(e_j^U)\ge0$, and the outer endpoints of the union can only decrease the difference.

For each directed arc occurring in the chosen cycles, designate a minimum-weight occurrence and mark all other occurrences. There are at least $4k^2$ arc occurrences and at most $k^2$ are unmarked. Some cycle, of length $q$, has at least $3q/4$ marked arcs. If $q\le b'$, this cycle already suffices by monotonicity. Otherwise $q\ge3$. Each marked arc $i\to j$ indicates a vertex to remove. If its designated occurrence is earlier on both chains, indicate $j$. In the union the two-arc portion $i\to j\to h$ can be replaced by $i\to h$ at no higher cost, by taking the designated occurrence followed by the current second arc in (7). If the designated occurrence is later on both chains, indicate $i$, using the preceding arc followed by the designated occurrence. The agreement for same-color pairs ensures these are the only cases.

At least $3q/8$ vertices are indicated since each receives at most two indications. Greedily keep an indicated vertex and discard it and its at most two neighbors from further consideration. This gives at least $q/8$ pairwise nonadjacent indicated vertices. Remove them simultaneously. The two-arc portions being replaced are arc-disjoint, and unchanged arcs do not increase in weight. We obtain a monochromatic negative cycle of length at most $7q/8$. A loop would contradict $w^Z_{ii}=0$, so this proves (6).

## 3. Quadratic interfaces

### 3.1. Witnesses and serial processing

On its own chain a vertex has its neighbors as witnesses. On each other enclosing chain $X_l$, with bounds $p^*,q^*$ from CQW Definition 5.4, use the tied vertex if $p^*=q^*$ and otherwise any two consecutive vertices of $[p^*,q^*]$. A chain with no demand contributes nothing. Write $\mathrm{wit}(S)$ for the union of the witnesses of vertices in $S$. For a fixed choice of witnesses set
$$
 \partial S=(\mathrm{wit}(S)\setminus S)\cup\{v\in S:N(v)\not\subseteq S\}.
$$
In particular the interface contains both ends of each chain edge with exactly one end in $S$.

If the parts of a partition taken in sequence have width at most $w_0$ individually, and all prefixes of whole parts have interfaces of size at most $s$, then
$$
 w(X)\le w_0+2s. \tag{8}
$$
This is CQW Lemma 8.8. For clarity, the following verifies its use with any witnesses of the stated kind. Let $S_-,S_+$ be the prefixes just before and just after a part $V$. First process all as yet unprocessed vertices in $P=\partial S_-\cup\partial S_+$. Then process $V$ in its own order, skipping vertices already processed. At the completion of each prefix $S$ the processed set is exactly $S\cup \mathrm{wit}(S)$, by nesting of the prefixes and of their fixed witness unions. No vertex in $S$ is then held. While processing the pins $P$, only pins can be held. Subsequently all witnesses of $V$ outside it have been processed, and so have both ends of every chain edge crossing $V$.

Consequently a held vertex in $V$ must also be held when restricted to the processed vertices in $V$. This is immediate for an unprocessed neighbor or tied witness. For an unmet nontied demand at least one of its two witnesses is unprocessed and hence in $V$. The whole interval between the bounds is in $V$, since otherwise a crossing edge would give a processed consecutive pair in the interval. The bounds and the intervening chain list thus remain the same in $V$. The processed vertices of $V$ beyond the local order prefix are all pins, and adding vertices cannot create a new unmet demand for an already processed vertex. Outside $S_+$ only pins have been processed. This proves (8). For a binary split only the interface of the first part is needed, since the empty and full prefixes have empty interfaces. Thus a binary split costs at most $s$. Different applications of (8) can choose different witness systems.

### 3.2. A cut with two monotone coordinates

For a center $o$, write $p_{ij}^o(x)=p_{ij}(x)-p_{ij}(o)$. The first two cut functions used below are
$$
 d(o,x),\qquad \max_a p_{ja}^o(x)\quad(j\text{ fixed}).
$$
For each target chain $l$, express $g=A_l-B_l$ by the corresponding row below.

| $g$ | $A_l$ | $B_l$ |
|---|---|---|
| $d(o,x)$ | $\max_a p_{la}^o$ | $\min_a p_{la}^o$ |
| $\max_a p_{ja}^o$ | $\max_a p_{la}^o$ | $p_{lj}^o$ |

The proof works for any such representation with the following properties, including the one in §4. Both coordinates are 1-Lipschitz for $d$ and nondecreasing under $\preceq_l$. For any source chain $i$, both $A_l-A_i$ and $B_l-B_i$ equal $p_{li}$ up to an additive constant. Put $s_l=A_l+B_l$. On the list $X_l$, $s_l$ weakly increases. Interpolate the vertex pairs $(s_l,g)$ in order by line segments to give a function $G_l$ of $s_l$. Equal abscissae have equal ordinates because both $A_l,B_l$ are monotone, and $G_l$ is 1-Lipschitz since $|\Delta g|\le\Delta s_l$ along this list. A one-point domain is allowed.

For a vertex $v$ enclosed by $X_l$ we have $s_l(p^*)\le s_l(v)\le s_l(q^*)$. Define
$$
 H(v)=G_l(s_l(v))-g(v)
$$
for this target. Suppose $H(v)\le0$. If the bounds coincide, take the tied witness. If they differ, take a consecutive pair **within the actual interval** $[p^*,q^*]$ whose projected segment contains $(s_l(v),G_l(s_l(v)))$. Such a pair exists by monotonicity of the abscissae, including when the interval projects to a single point. When $g(v)<c$, a tied witness is inside $S_c=\{g<c\}$. If a chosen pair has an end outside $S_c$, that edge crosses the cut since its interpolated value at $s_l(v)$ is strictly below $c$.

For $H>0$, group separately for each ordered pair of distinct chains $i,l$. On $X_i$ put
$$
 t=A_i+B_i+p_{il}.
$$
This parameter is nondecreasing, and its range on any subset of diameter at most $D$ is at most $3D$. Between any two vertices on $X_i$,
$$
 |\Delta s_l|+|\Delta g|=2\max\{|\Delta A_l|,|\Delta B_l|\}\le 2|\Delta t|. \tag{9}
$$
Indeed, in forward order each of $\Delta A_l,\Delta B_l$ is the corresponding nonnegative increment on $i$ minus the nonnegative increment of $p_{il}$. In particular $|\Delta H|\le 2|\Delta t|$ for enclosed vertices.

Visit the enclosed vertices with $H>0$ in nondecreasing order of $g$, breaking ties arbitrarily. If some earlier representative $w$ satisfies $|t(v)-t(w)|<H(w)/2$, assign $v$ to one such representative. Otherwise make $v$ a new representative. For $w$ take a consecutive pair $z,z'$ on $X_l$ whose projected segment contains $(s_l(w),G_l(s_l(w)))$. A singleton enclosing chain would force a tie and $H=0$, so a segment exists. Use this same pair for every member of the group.

To check validity, the interpolated $A_l,B_l$ at this point are $A_l(w)+H(w)/2$ and $B_l(w)-H(w)/2$. By (9) the first is strictly above $A_l(v)$ and the second strictly below $B_l(v)$, also for $v=w$. Thus $z'\not\preceq_l v$ and $v\not\preceq_l z$. The lower set of $v$ on $X_l$ ends at $p^*$ and its upper set begins at $q^*$. Consecutiveness now puts both $z,z'$ inside $[p^*,q^*]$ and rules out equality of the bounds. Neither of the two coordinates has to increase strictly along a chain.

### 3.3. Counting crossings

For the fixed witnesses just constructed, every interface vertex of $S_c$ is an endpoint of a crossing edge or of a representative's pair with
$$
 g(w)<c\le g(w)+H(w). \tag{10}
$$
Indeed $g(w)\le g(v)<c$ for an inside group member. If the value of the segment at $s_l(w)$ is below $c$ but a witness is outside, the edge itself crosses.

For a fixed ordered pair $i,l$, two representatives $w,w'$ with $w$ chosen first have $H(w)\le2|t(w')-t(w)|$. By (9), $H(w')\le4|t(w')-t(w)|$. The intervals of radii $H(w)/6$ about $t(w)$ have disjoint interiors. For $\lambda>0$, if a set of representatives lies in a region of diameter at most $D$, shortening those radii to $\min(H(w),\lambda)/6$ gives
$$
 \sum_w \min(H(w),\lambda)\le 9D+\lambda. \tag{11}
$$
The centers span at most $3D$ and the shortened intervals lie in a range of length at most $3D+\lambda/3$.

Let $c$ be uniform on $(a,b)$, $\lambda=b-a>0$, and assume $\{g<b\}$ has diameter at most $D$. For (10) only representatives in this region matter. By (11) their expected count per ordered pair is at most $9D/\lambda+1$. On one chain, from the first to the last vertex in the region the total variation of $g$ is at most the increase of $s_l$, hence at most $2D$, even if intermediate vertices leave the region. Only two adjacent edges outside this stretch can also cross. Thus the expected number of crossing edges per chain is at most $2D/\lambda+2$. Counting two endpoints each gives
$$
 \mathbb E |\partial S_c|
 \le 2m(2D/\lambda+2)+2m(m-1)(9D/\lambda+1)
 \le (18D/\lambda+4)m^2. \tag{12}
$$
In particular some $c\in(a,b)$ satisfies the bound. Only finitely many vertex levels are involved, so we can avoid equality with any of them.

## 4. Halving the diameter in a bounded number of cuts

Consider a configuration of diameter at most $D>0$ and with at most $M$ active chains. The number of points in any subset at pairwise distance greater than $b>0$ is at most
$$
 k\big(1+(k-1)D/b\big). \tag{13}
$$
In fact, along chain $i$, the sum $\sum_a p_{ia}$ increases by at least the distance between successive selected vertices by (1), and the total increase is at most $(k-1)D$.

We will subdivide into parts of diameter at most $D/2$ at total width cost at most
$$
 90000 L^2 M^2 \tag{14}
$$
beyond the largest width of a part. The cuts may be chosen afresh within each piece.

### 4.1. A directed distance

Define
$$
 d_+(x,y)=\max_a\{p_{ak}(x)-p_{ak}(y)\}.
$$
This is nonnegative, satisfies the directed triangle inequality, and $d(x,y)=d_+(x,y)+d_+(y,x)$, by the range formula for potential increments. For any nonempty set $B$, the function $g_B(x)=\min_{y\in B}d_+(x,y)$ is 1-Lipschitz for $d$. We may apply (12) to this function. Indeed $g_B=A_l-B_l$ with
$$
 A_l(x)=p_{lk}(x),\qquad B_l(x)=\max_{y\in B}\min_a\{p_{la}(x)+p_{ak}(y)\}.
$$
Both coordinates are 1-Lipschitz and nondecreasing under $\preceq_l$, and $A_l-A_i=B_l-B_i=p_{li}$.

### 4.2. Balanced cuts on centers

Stop on any piece of diameter at most $D/2$, including the empty set, before counting its centers. Set $r=D/(128L)$. Choose a maximal subset of the vertices at pairwise distances greater than $r/8$. Assign every vertex to a selected center at distance at most $r/8$, keeping these assignments for this diameter-halving procedure. By (13) there are at most $1024k^2 L$ centers. Work recursively inside a current piece, using just the $n$ centers with an assigned vertex still present in it. A center itself need not be in the current piece. Put $h=\lceil\log_2 n\rceil\le 7L$, using $10+2\log_2 k+\log_2 L\le8+3L\le7L$.

Draw an arc from center $x$ to center $y$ when $d_+(x,y)\le r$, including loops.

* Suppose two sets $A,B$ of at least $n/5$ centers each have no arc from $A$ to $B$. Then $g_B>r$ on $A$ and $g_B=0$ on $B$. All vertices assigned to $A$ have $g_B>7r/8$, and all assigned to $B$ have $g_B\le r/8$. By (12), a level in $(r/8,7r/8)$ gives a binary cut of cost at most $(18D/(3r/4)+4)M^2\le3100 L M^2$. Each child retains at most $4n/5$ centers.
* Otherwise every two sets of at least $n/5$ centers have an arc from the first to the second. We claim that more than $3n/5$ centers are in a set of $d$-diameter at most $(4h+2)r$.

For the claim, repeatedly remove any nonempty set of size at most $n/5$ whose outgoing neighbors outside it in the current graph number less than its own size. If the union removed first reached size $n/5$, it would have size less than $2n/5$, and fewer than $2n/5$ outgoing neighbors in the remainder, by summing the bounds at removal. This would leave more than $n/5$ centers with no incoming arc from the removed union, a contradiction. Hence the remaining set $W_+$ has size greater than $4n/5$, and in its induced graph adding outgoing neighbors at least doubles the size of any nonempty set of size at most $n/5$. Do the same independently with reversed arcs to get $W_-$.

The intersection $K=W_+\cap W_-$ has size greater than $3n/5$. For every $x,y\in K$, within $h$ steps one can reach at least $n/5$ centers from $x$ in $W_+$, and at least $n/5$ centers can reach $y$ in $W_-$. An arc connects these two sets in the required direction. The resulting directed walk has length at most $2h+1$. The directed triangle inequality in both directions proves the claim.

All vertices assigned to $K$ lie within $(4h+2)r+r/8<15D/64$ of any fixed center in $K$, since $h\le7L$ and $L\ge2$. By (12) take a ball there of radius in $(15D/64,D/4)$ costing at most $1156M^2$. The inside has diameter less than $D/2$, and the outside retains fewer than $2n/5$ centers.

In either case any child requiring further work has at most $4n/5$ centers. There are at most $28L+1\le29L$ cuts along any branch since $(4/5)^4<1/2$. The binary version of (8) sums costs along a single branch, giving (14) since $29\cdot3100\le90000$.

## 5. Width induction

### 5.1. Counting at the shortest available level

Fix a number $M\le k$ and work in configurations with at most $M$ active chains. Until the next change of $M$, require the support of every counted member to have size at least $M/2$. Take $b_0=k$ and iterate (6) to reach $b_s=2$. There are at most $7L$ levels since $(7/8)^6<1/2$.

Let $P_j(X;h)$ be the maximum cardinality of a family of subconfigurations satisfying (4), each of diameter at most $h$, having $Q_{b_j}$, and meeting this support requirement. Write
$$
 P_j(X)=P_j(X;\operatorname{diam}(X)/1024).
$$
Counts are monotone in both the containing set and the permitted diameter. If any count is positive, let $j$ be the largest such index. Then
$$
 1\le P_j(X)\le8192 k^4. \tag{15}
$$
At $b_j=2$ this follows from §2.1. Otherwise put $D=\operatorname{diam}X$, $h=D/1024$. We have $D>0$, since at one position the weights telescope around every cycle. Choose one vertex from each member of a maximizing family and a maximal subset of these chosen vertices at mutual distances greater than $h/4$. Its size is at most $k(1+4096(k-1))\le4096k^2$, by (13).

Assign each member to a selected center within $h/4$ of its chosen vertex. If a center has at least two members, their chosen vertices are pairwise within $h/2$, so each such member has diameter less than $h/8$ by (4). Their union has diameter at most $3h/4$. If there are at least $2k^2$ of them, (6) gives a member at the next level. Its support still meets the requirement, contradicting the choice of $j$. This proves (15).

### 5.2. Reducing the count by a cut on one chain

Use $j$ as in §5.1, $P=P_j(X)$, $D=\operatorname{diam}X$ and $h=D/1024$. Choose a minimum-radius closed ball $Y_*$ in $X$, centered at a vertex $o\in X$, such that
$$
 P_j(Y_*;h)\ge P/9.
$$
Here the cutoff is fixed at the parent value. Its radius $\rho$ exists and is positive by finiteness and the single-position observation.

For $R_t=9(4/3)^t\rho$, $t\ge0$, choose $c_t\in(R_t,4R_t/3)$ with the interface of $S_t=\{x:d(o,x)<c_t\}$ at most $148M^2$. Use (12) with the same witnesses at every level, relevant diameter $8R_t/3$ and interval length $R_t/3$. Stop at $S_T=X$ and take $V_0=S_0$, $V_t=S_t\setminus S_{t-1}$, omitting empty blocks. Serial processing costs at most $296M^2$ beyond the maximum block width.

For each $t\ge1$,
$$
 d(V_t,Y_*)>3R_t/4-\rho\ge4\max\{2\rho,(8R_t/3)/1024\},
$$
since $R_t\ge12\rho$. Any maximizing family for $P_j(V_t)$ can be joined with one for $P_j(Y_*;h)$ in the parent. All individual diameters fit the parent cutoff and the cross pairs satisfy (4). Thus $P_j(V_t)\le 8P/9$.

Put $Z=V_0$. If $P_j(Z)\le8P/9$ the reduction is complete. Otherwise let $\mathcal A$ maximize $P_j(Z)$ and put
$$
 \delta=\operatorname{diam}(Z)/1024\le24\rho/1024=3\rho/128.
$$
Every member uses at least $M/2$ chains. Some chain $i$ meets at least half the family. Take one vertex of $Z_i$ from each member meeting it, and let $u$ be a median of these chosen vertices in chain order, choosing either middle vertex if their number is even. More than $2P/9$ choices are at or before $u$, and more than $2P/9$ are at or after $u$, counting the median in both.

Use the scalar $g(x)=\max_a(p_{ia}(x)-p_{ia}(u))$. On $Z_i$ this is zero up to $u$ and equals $d(u,x)$ thereafter. It is 1-Lipschitz on all vertices. Apply (12) within $Z$ to choose $c\in(\rho/8,3\rho/4)$ giving interface at most $696M^2$ for $Z^-=\{g<c\}$, since the diameter divided by the level interval length is at most $24\cdot8/5$. Write $Z^+=Z\setminus Z^-$.

* For every choice at or before $u$, all vertices of its member have $g\le\delta$, so that member has distance greater than $4\delta$ from $Z^+$ since $5\delta\le15\rho/128<\rho/8$.
* Of the choices at or after $u$, fewer than $P/9$ members can lie entirely in the closed ball about $u$ of radius $15\rho/16$, by minimality of $\rho$ and $\delta\le h$. For each remaining choice the chosen vertex has distance greater than $15\rho/16-\delta$ from $u$, hence that value as a strict lower bound on $g$. All vertices of its member have $g>15\rho/16-2\delta$, so its distance from $Z^-$ is greater than $4\delta$. Here $6\delta\le18\rho/128<3\rho/16$.

Thus for each child $Y$, a maximizing family for $P_j(Y)$ can be joined in $Z$ with at least $P/9$ members of $\mathcal A$. All cross pairs satisfy (4) and all individual diameters are at most $\delta$. Hence $P_j(Y)\le P_j(Z)-P/9\le8P/9$. By the binary version of (8) this last split costs at most $696M^2$. Including the outer blocks, each reduction costs at most $1000M^2$.

### 5.3. Accounting for support changes

Begin a phase with $M$ equal to the current number of active chains, initially at most $k$. Keep $M$ fixed until a descendant has fewer than $M/2$ active chains, then begin a new phase there. Sortable pieces are finished at cost at most $4k$ by CQW Lemma 6.6, in particular the empty configuration.

While any count in §5.1 is positive, use the largest positive level and apply §5.2. Under restriction the level cannot go up. At an unchanged level the count decreases by a factor at most $8/9$. By (15) and $(8/9)^6<1/2$, there are at most $1+6\log_2(8192k^4)\le55L$ reductions at a given level. With at most $7L$ levels, these steps cost at most $385000 M^2 L^2$ per phase along any branch.

If no count is positive in a nonsortable configuration $Z$ of diameter $D$, use (14) ten times, halving the diameter bound each round, at cost at most $900000 L^2 M^2$. All final parts have diameter at most $D/1024$. A nonsortable part has $Q_k$, so it must have support smaller than $M/2$ or else it alone would have given a positive count at level zero in $Z$. Thus these ten halvings are needed only once per phase along any branch.

Serial processing takes a maximum over the recursive widths. We may therefore sum all costs along a single branch. Its successive phase values of $M$ have squared sum at most $4k^2/3$. The total width is at most
$$
 4k+\frac43 k^2 L^2(385000+900000)
 \le 4k+2\cdot10^6 k^2 L^2.
$$
This proves (A).

## 6. A superlinear lower bound

For all sufficiently large $k$ there is a configuration of width at least
$$
 \frac{k\log_2 k}{16384}.
 \tag{16}
$$
We give the details of the underlying graph construction so the lower bound needs no expander or girth theorem.

### 6.1. A graph covered by long shortest paths

For even $n$ sufficiently large, put $q=\lfloor (\log_2 n)/12\rfloor$. Form two Hamilton cycles by independently drawing uniform permutations of the same $n$ vertices and joining consecutive entries cyclically. Regard the union as an undirected multigraph with edges distinguished by cycle.

Fix an $n/2$-set $S$. In either random permutation its membership string is uniform among $\binom n{n/2}$ balanced binary strings. Crossing edges count changes, including the wraparound. At most
$$
 2\sum_{j\le n/16}\binom nj
 \le 2\cdot16^{n/16}(17/16)^n
 \le 2\cdot2^{3n/8}
$$
strings have at most $n/16$ changes. The first bound records a starting bit and the change positions, the second follows by expanding $(1+1/16)^n$, and $(17/16)^8<2$. Since $\binom n{n/2}\ge2^n/(n+1)$, independence and a union bound show that the probability that some balanced cut has at most $n/16$ edges in the union is at most
$$
 2^n\left(2(n+1)2^{-5n/8}\right)^2=o(1).
$$

For $2\le r\le 2q$, the expected number of cycles of length $r$ is at most $8^r$, counting a parallel pair as a 2-cycle. Indeed there are at most $n^r2^r$ ordered vertex lists with edge colors to try, requiring distinct colors for the two parallel edges when $r=2$. For $z\le r$ specified distinct edges of a single color the probability they all occur in its Hamilton cycle is at most
$$
 \frac{2^z}{(n-1)(n-2)\cdots(n-z)}\le(4/n)^z.
$$
For $z=0$ the bound is one. For positive $z<n/2$ the edges must form disjoint paths, since a proper cycle or degree above two is impossible. Contract the paths and count at most two orientations per path in the remaining circular order to get the displayed bound. Multiplying for the two colors proves the expectation estimate. Summing the geometric series gives $O(8^{2q})=O(\sqrt n)$, so with probability tending to one there are at most $n^{2/3}$ such short cycles by Markov's inequality.

Fix an outcome satisfying both properties and delete one edge from each short cycle, deleting at most $n^{2/3}$ edges in total. The resulting graph $G$ is simple, of maximum degree four and girth greater than $2q$. Every balanced cut still has at least $n/32$ crossing edges for sufficiently large $n$.

Split each surviving run of each original Hamilton cycle into paths of at most $q$ edges, also splitting an intact cycle around its circular order. There are at most $n^{2/3}+2$ nonempty runs or intact cycles and at most $2n$ edges. Include each isolated vertex as a singleton path, adding at most $2n^{2/3}$ paths. This covers all vertices and edges by at most
$$
 2n/q+3n^{2/3}+2\le3n/q
$$
paths. Every such path is shortest between its endpoints, since a strictly shorter alternative would yield a cycle of length at most $2q$ in their union.

### 6.2. Converting the graph to a configuration

Orient the listed paths arbitrarily and give each its own chain, using a distinct copy of a vertex on each path through it. For the chain starting at $s_i$ assign to every copy of $v$ the potential
$$
 \pi_i(v)=\min\{n,\operatorname{dist}_G(s_i,v)\},
$$
using $n$ for unreachable vertices. Add empty chains as needed with constant zero potentials. On each step of path $i$ its own potential increases by one, since every prefix is shortest. All potentials increase by at most one. Thus every own pair coordinate weakly increases. If all these increments are zero, every potential increases by one and the $\pi_1$ tie breaker orders the step strictly. Each chain therefore satisfies Definition 5.3. Copies of the same original vertex are tied, and each chain has at most one such copy.

In any processing order stop just when exactly $n/2$ original vertices have a processed copy, and call that set $S$. At least $n/128$ distinct vertices in $S$ have a neighbor outside $S$, by the cut bound and the maximum degree. For each such vertex $v$ choose one crossing edge and a chain carrying it. If the copy of $v$ on that chain is processed, it is held by the unprocessed neighbor. Otherwise any processed copy of $v$ on another chain is held by its demand for the missing tied copy. The latter is the unique tied vertex on the chosen chain, hence both bounds. Distinct original vertices yield distinct held vertices. The width is at least $n/128$.

Finally take $n=2\lfloor k\log_2 k/128\rfloor$. For all sufficiently large $k$, we have $n\ge k$, $q\ge(\log_2 n)/13$, and $3n/q\le39n/\log_2 n<k$. Since $n\ge k\log_2 k/128$, padding with empty chains proves (16) and hence (B).

## 7. The quadratic sphere cost is tight

There is a separate matching lower bound for the spherical version of (12). Even allowing the witnesses to depend on the radius, some configurations require $\Omega(k^2)$ outside vertices to meet all demands of the points inside **every** ball about a fixed vertex with radius in $(1,2)$. This limitation holds for sortable configurations, so it is specific to the cut method.

Take $n\ge1$, $k=2n+2$, with $n$ target chains, $n$ source chains, and two further indices $a,b$. The first $2n$ potentials are identically zero. Specify positions by pairs $(A,B)$ meaning $\pi_a=-A,\ \pi_b=-B$. Put the all-zero vertex $o$ alone on chain $a$, leaving chain $b$ empty. For $A\ge0\ge B$, distance to $o$ is $A-B$. Define
$$
 A(t)=3t/2-5/4,\qquad B(t)=t/2-5/4,\qquad
 \eta_i=8^{-i-1}\quad(1\le i\le n),\qquad h=\eta_n/8.
$$
Use the grid of multiples of $h$ in $[1,9/4]$. Each target chain contains its own copies of $(A(t),B(t))$ on this grid, and source chain $i$ contains $(A(t),B(t)+\eta_i)$. Use increasing $t$ on every chain. Both coordinates strictly increase, all the displayed positions satisfy the sign condition, and the required chain orders follow. The first $2n$ indices have the common selector zero, and the two remaining indices have selector $\pi_a$ since chain $b$ is empty. Thus CQW Lemma 6.6 applies.

Fix any $1<c<2$. For source $i$ choose the least grid value $t_i\ge c+\eta_i/2$. Then
$$
 c+\eta_i/2\le t_i<c+5\eta_i/8,\qquad
 t_i-\eta_i<c.
$$
Thus the selected source vertex is inside the ball. On every target its two bounds are precisely the grid vertices at $t_i$ and $t_i+2\eta_i$, since the lower comparison is limited by $A$ and the upper one by $B$. Both grid values exist, all comparisons at the bounds are strict in at least one coordinate, and the whole interval lies outside the ball. The intervals are disjoint as $i$ varies. Indeed each is contained in
$$
 [c+\eta_i/2,\ c+21\eta_i/8],
$$
and $\eta_{i+1}=\eta_i/8$. Each of the $n$ targets therefore needs at least two exterior vertices per source, giving at least $2n^2$ distinct exterior vertices. This proves the stated obstruction for every radius in the interval. In (12) the region $d(o,x)<2$ has diameter at most four and $\lambda=1$. The construction therefore gives the same quadratic order as the upper bound. For odd $k\ge5$, add an empty chain with potential zero. This duplicates a coordinate, preserves all comparisons and distances, and extends the class with selector zero.

## 8. Scope

The upper bound applies to abstract configurations including repeated positions, ties across chains, and empty chains. It yields the corresponding $n^{O(k^2\log^2 k)}$ implication in the positive-weight setting of CQW Lemma 5.7 and Theorem 4.1. Indeed, take $p=4k+2000000 k^2 L^2+1$ for the sweep memory. In their normalized unit-cost model $k\le n$ and $m\le n^2$, where $n$ counts vertices and $m$ counts arcs. The sweep prefactor $2^k(ck(p+1))^{c(p+1)}$ is then also $n^{O(p)}$. The lower bound concerns this width parameter alone. It gives no running-time lower bound for graph algorithms. The algorithmic question 11.1 has separate results by [Amiri](https://arxiv.org/abs/2611.36595) and [Lochet, Ramanujan and Saurabh](https://arxiv.org/abs/2611.36548). Our claim concerns a single processing order in Definition 5.4, with all enclosing-chain demands counted throughout that order. The proof does not give a linear exponent.
