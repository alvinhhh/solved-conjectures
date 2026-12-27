# Ramsey numbers of even cycles with leaves at one vertex

[Overview](README.md) · [Regular colorings](REGULAR.md) · [Finite checks](verify.py)

Let $C_{2\ell}^k$ be a cycle of length $2\ell$ with $k$ new leaves at one common vertex. Copies are ordinary subgraphs. Extra edges may be ignored. We write $R$ for the two-color diagonal Ramsey number.

**Theorem.** For $\ell\ge4$ and $k\ge1$,
$$
 R(C_{2\ell}^k)=\max\{3\ell+k-1,\ 2\ell+2k-1\}.
$$
In particular the first expression holds up to and including $k=\ell$, where the value is $4\ell-1$. The second holds from $k=\ell$ onwards. The same formula for $\ell=3$ follows from [Shah, Corollary 1.2](https://arxiv.org/pdf/2612.03131v1#page=2).

The two ranges requiring attention are $k<\ell$ above the known cutoff and $k=\ell$. These are the remaining questions in [§7.2 of the December 5 manuscript in Phal's repository](https://github.com/shubhamphal/arxiv-2612-03131/blob/06787c0e3da4341cdd635bdbe00142d85d8fd697/paper/arxiv_2612_03131.tex#L664-L667). [Low and Kapbasov, Theorem 3.13 and Conjecture 4.2, p. 232](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=12) already give the first expression when $k\le\lfloor\ell/2\rfloor+1$ and conjecture it throughout $1\le k<\ell$. At $k=\ell$ their proposed star value agrees with the theorem. The star prediction above the midpoint is one too high when $k+\ell$ is odd.

The whole range $k\ge\ell+1$ is already stated in [Phal's repository, Theorem 1.1](https://github.com/shubhamphal/arxiv-2612-03131/blob/06787c0e3da4341cdd635bdbe00142d85d8fd697/paper/arxiv_2612_03131.tex#L82-L91) with [Lean source](https://github.com/shubhamphal/arxiv-2612-03131/blob/06787c0e3da4341cdd635bdbe00142d85d8fd697/Arxiv261203131.lean#L8251-L8256). The odd-sum range of [Shah's Question 6.1](https://arxiv.org/pdf/2612.03131v1#page=9) is also treated [here](https://github.com/octopus-sios/math-killer/blob/dce8e2ae4781ca17ae48cc729554f1002b1820c8/results/ramsey-pendant-hexagon-broom/PROOF.md). [Fischetti's December 16 deposit](https://doi.org/10.5281/zenodo.25270285) includes the midpoint $R(C_8^4)=15$ and is marked as unchecked. We give the whole argument for $\ell\ge4$ below, including a separate construction in the regular case. We do not need these prior upper bounds.

## Lower bounds

Use the two constructions of Low and Kapbasov, [Theorems 3.6 and 3.9, pp. 228–229](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=8). In each, color two disjoint cliques red and all edges across the cut blue.

* For orders $2\ell+k-1$ and $\ell-1$, neither red component is large enough, and a blue cycle would use $\ell$ vertices of the smaller clique.
* For two cliques of order $\ell+k-1$, neither red component is large enough, and every blue $2\ell$-cycle leaves only $k-1$ blue neighbors outside it at each of its vertices.

These colorings are one vertex short of the respective expressions in the theorem.

## Below the midpoint

We use the classical $R(C_{2\ell})=3\ell-1$ of Faudree–Schelp and Rosta for $\ell\ge3$, as stated in [Low and Kapbasov, Theorem D](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p221.pdf#page=13). We also use Jackson's covering theorem, stated as [Theorem 1.1 here](https://arxiv.org/pdf/1905.03758v1#page=1). In a bipartite graph with $m$ vertices on one side, each of degree at least $\delta$, and at most $2\delta-2$ on the other, there is a cycle covering the first side whenever $2\le m\le\delta$. We include the needed proof in Fact A below. A related path construction for brooms appears in [Erdős, Faudree, Rousseau and Schelp, Theorem 2.2](https://users.renyi.hu/~p_erdos/1982-27.pdf#page=4). The argument here keeps the closing edge of the cycle.

Let $1\le k<\ell$ and suppose that a coloring on $3\ell+k-1$ vertices has no monochromatic copy. For **any** monochromatic $2\ell$-cycle $C$ and **any** $\ell$-element subset $H$ of $V(C)$ we can find a cycle of the other color meeting $V(C)$ in exactly $H$. Indeed, there are $\ell+k-1\le2\ell-2$ exterior vertices. Each vertex of $H$ has at most $k-1$ neighbors there in the color of $C$, or it would be a center. Thus each has at least $\ell$ exterior neighbors of the opposite color. Apply Jackson's theorem with $H$ as the first side and $\delta=\ell$.

Take a monochromatic $2\ell$-cycle by the ordinary cycle Ramsey theorem. Fix a vertex $x$ on it. Of the $2\ell-1$ edges joining $x$ to other cycle vertices, at least $\ell$ have the same color, say red. Choose $k$ of these red neighbors as $T$. If the cycle is red, change cycles once, retaining $x$ and all of $T$. This is possible because $k+1\le\ell$. Now we have a blue cycle containing $x$ and $T$. Change cycles again, retaining $x$ and omitting $T$, possible because $2\ell-k\ge\ell$. The resulting red cycle has the $k$ red leaves $T$ available at $x$, a contradiction.

## At and above the midpoint

For $k\ge\ell\ge4$ set $h=k+\ell-1$. Consider a coloring of $K_{2h+1}$. When every vertex has degree $h$ in each color, the [regular case](REGULAR.md) constructs a copy at each prescribed center in either prescribed color. This case is impossible at $k=\ell$, since then $h$ and $2h+1$ are both odd and $(2h+1)h$ cannot be a degree sum. In every other coloring some vertex has at least $h+1=k+\ell$ neighbors in a color.

We prove that this large degree suffices. The proof first converts blue cycles containing enough blue neighbors of the chosen vertex into red cycles through it. This lets us set aside a small set of red neighbors before invoking the ordinary cycle Ramsey theorem. The red cycle it supplies can then be rerouted through the chosen vertex while leaving enough red neighbors free.

## 1. Red paths and rows

Suppose this coloring has no monochromatic copy. Choose $v$ with maximum color degree over all vertices and colors and call that color red. Put
$$
\begin{aligned}
 A&=N_R(v),& a&=k+\ell+s,\\
 B&=N_B(v),& b&=k+\ell-2-s,\\
 d&=k-1,& q&=\ell-1-s .
\end{aligned}
$$
Here $a=|A|,\ b=|B|=d+q,\ s\ge0$. Every vertex has red degree at least $b$, because every blue degree is at most $a$. In particular each vertex of $B$ has a red neighbor in $A$. If it has exactly one, it is red to all other vertices of $B$.

A red $2\ell$-cycle through $v$ containing at least $q$ vertices of $B$ suffices. It uses at most $\ell+s$ vertices of $A$, leaving at least $k$ for the leaves.

For a blue $2\ell$-cycle $C$ avoiding $v$, put
$$
 D=V\setminus(V(C)\cup\{v\}),\quad
 U=V(C)\cap B,\quad X=V(C)\cap A,\quad t=|U|.
$$
We have $|D|=2d$. Each vertex of $C$ has at most $k-1$ blue neighbors outside $C$, hence at least $k$ red neighbors there. Regard its red neighborhood in $D$ as a row. Rows in $X$ have size at least $d$, and rows in $U$ have size at least $d+1$. The row of $v$ on $D$ is $F=D\cap A$, of size
$$
 |F|=d+t-q .
$$

We identify a labeled row with its set when taking intersections. A path of rows on $D$ is an ordering of distinct labeled rows $x_1,\ldots,x_p$ with distinct representatives $y_i\in x_i\cap x_{i+1}$ for $1\le i<p$. A cycle also has a distinct closing representative in $x_p\cap x_1$. Equal subsets with distinct labels are allowed. In the graph these are alternating paths and cycles.

## 2. Three switching facts

For all three facts the ground set has $2d$ points and all rows have size at least $d$. Call a row **strict** if it has size at least $d+1$.

**The common switch.** Given a row path or cycle with representative set $Y$, let $L=D\setminus Y$, $R_i=x_i\cap L$, and for a new row $z$ let $I=\{i:y_i\in z\}$, $r=|I|$. Call a representative touched if it belongs to $z$. Here insertion permits reordering the old rows and changing representatives, retaining every old row. If insertion of $z$ is impossible, then
$$
 z\cap L,\qquad R_i\quad(i\in I)
 \tag{1}
$$
are pairwise disjoint. A common point $w$ of $z$ and $R_i$ permits inserting $w,z$ just before $y_i$. For a common point $w$ of $R_i,R_j$, $i<j$ in $I$, go from $x_i$ via $w$ to $x_j$, run backwards to $x_{i+1}$, go via $y_i$ to $z$, then via $y_j$ to $x_{j+1}$ and follow the remaining path or cyclic arc. An arc may consist of a single row. Both operations preserve the end rows on a path. Reversing the orientation gives the analogous disjointness for successors of the touched representatives.

**Fact A (Jackson, strict cycles).** Any $m$ strict rows with $2\le m\le d+1$ form a cycle. For $m=2$ use two distinct points in the intersection. Inductively put $p=m-1$ rows on a cycle and insert the last row $z$. If $r=0$, its intersection with each old row contains at least two unused points. Replace any representative by two distinct choices with $z$ between them. If $r>0$ and insertion fails, (1) gives
$$
 2d-p\ge d+1-r+r(d+1-p)=d+1+r(d-p)>2d-p
$$
since $p\le d$. This proves Fact A.

**Fact B (strict insertion on a path).** Suppose $2\le p\le d$, the old rows come from $X\cup U$, and the two end rows are in $X$. A new row $z$ from $U$ can be inserted, keeping all the old rows and both ends in $X$, unless the old rows are all the same $d$-set $H$ and $|H\cap z|=1$.

The end labels themselves may change. Put $e=d-p+1\ge1$. Failure implies by (1)
$$
 d+e\ge d+1-r+re,\qquad (r-1)(e-1)\le0.
$$
If $r\ge1$, equality holds. In either orientation each row incident with any touched representative has exactly $e$ unused points. Such a row has size $d$ and contains all of $Y$, so is in $X$.

When $r=1$ the two incident rows have the same unused set, namely the $e$ points of $L\setminus z$. Replace the touched representative by a point of this set, reducing to $r=0$ without changing the row order.

When $r\ge2$, we have $e=1$. The positions $I\cup(I+1)$ number at least $r+1$, and each of their rows has a single unused point in the $r$-element set $L\setminus z$. Two such points agree. Since these rows all contain $Y$, permute them to place the two agreeing rows at distinct positions of $I$, contradicting (1). This permutation may change an individual end, but both ends stay in $X$.

When $r=0$, each $x_i\cap z$ is nonempty and entirely unused. If two adjacent rows permit distinct choices in those intersections, insert $z$ between them using these choices. Otherwise all the intersections equal the same singleton. The size bounds force $|z|=d+1$ and every old row to consist of $D\setminus z$ and that singleton. This proves Fact B.

**Fact C (starting a path).** If two rows in $X$ intersect and are different sets, then for any $2\le p\le\min(d,|X|)$ there is a path on $p$ rows of $X$ containing that pair.

Begin with that pair. When the current path has $j<p$ rows, try adding any unused row $z$ from $X$. Write $e=d-j+1\ge2$. With extension at the last end allowed, (1) also includes $R_j$, the unused set of the last row. Indeed a point shared with $z$ lets us append, and one shared with $R_i$ for $i\in I$ permits the common switch stopping at $z$. Thus failure forces
$$
 d+e\ge d-r+(r+1)e.
$$
Consequently $r=0$, with equality. The last row contains all of $Y$ and is disjoint from $z$. From $y_i$ one can therefore go directly to the last row and run backwards to $x_{i+1}$, making $x_{i+1}$ last without changing the row or representative sets. Reversing the entire path also makes $x_1$ last. If none of these paths can be extended, every row on the path is disjoint from $z$, hence equals $D\setminus z$, contradicting the two distinct initial rows. This proves Fact C.

## 3. Blue cycles

If $s\ge\ell-1$, then $q\le0$ and $a\ge3\ell-1$. Take a monochromatic $2\ell$-cycle in $A$. A red one lets us replace one vertex by $v$. For a blue one, each of its $2\ell$ rows on $D$ retains size at least $d$ under at least $d$ of the $2d$ single-point deletions. By averaging there is one deletion tolerated by at least $\ell$ rows. Use those $\ell$ rows, with $v$ replacing the deleted point in the ground set. Each row now has size at least $d+1$. Fact A gives a red cycle, and if $v$ is absent we can replace any representative by $v$. This settles this range.

Henceforth $0\le s\le\ell-2$, so $1\le q\le\ell-1$. We prove that **no blue $2\ell$-cycle avoiding $v$ has $t\ge q$**. Suppose such a cycle exists, with the notation of Section 1.

### 3.1. Many $B$ vertices

If $t\ge\ell-1$ and $t>q$, the rows of $v$ and any $\ell-1$ rows from $U$ are strict. Fact A supplies a red cycle through $v$ with at least $\ell-1\ge q$ vertices of $B$.

### 3.2. Fewer $B$ vertices

Suppose $q\le t<\ell-1$. Set $p=\ell-t$, so $2\le p\le d$. We seek a row path on $p$ rows from $X$ and all $t$ rows from $U$, with both ends in $X$. Closing via $v$ then gives a red $2\ell$-cycle containing at least $t\ge q$ vertices of $B$.

If two $X$ rows intersect and are different, Fact C supplies a starting path of $p$ rows containing that pair. Insert all the $U$ rows one by one by Fact B. Its exception is impossible since the two different rows stay present.

Otherwise distinct sets among the $X$ rows are disjoint, and if two occur they are complementary $d$-sets $H,K$. Take $p$ rows in $X$ including both types. Order them in two blocks with one row from $U$ between. That row sees a point in each of $H,K$. Use these for the two links to it, and distinct remaining points of each set within its block. This is possible since $p\le d$. Insert any remaining $U$ rows by Fact B.

If all $X$ rows coincide, start with $p$ of them. Fact B works unless the common set is a $d$-set $H$ and every $U$ row meets $H$ in just one point, since we can choose the first insertion and subsequent insertions already have a strict row present. In the exceptional case every $U$ row consists of $K=D\setminus H$ and a single point of $H$.

If $|H\cap B|\ge q$, take $\ell$ rows of $X$ with $\ell-1$ distinct representatives in $H$ including at least $q$ points of $B$. Close via $v$. Otherwise $|H\cap A|\ge d-q+1\ge2$. If $K\cap A\ne\varnothing$, take the red cycle in the order
$$
 v,h',X_1,\ldots,X_{\ell-1-t},h_0,U_1,\ldots,U_t,k',v,
$$
where $h_0$ is the unique point of $U_1$'s row in $H$, $h'\in(H\cap A)\setminus\{h_0\}$, and $k'\in K\cap A$. Link consecutive $X$ rows by distinct remaining points of $H$ and consecutive $U$ rows by distinct remaining points of $K$. We use $\ell-t\le d$ points of $H$ and $t\le d$ of $K$, and the cycle contains all $t$ vertices of $U$.

Finally, if $K\subseteq B$, the cut from $X$ to $K$ is blue. There are at least $|X|-t=2\ell-2t\ge4$ edges of $C$ within $X$, including two disjoint ones. Take these as two blocks and add $\ell-3$ singleton blocks in $X$, possible since $|X|\ge\ell+2$. Join the blocks cyclically with $\ell-1$ distinct points of $K$. This gives a blue $2\ell$-cycle with $\ell-1>q$ vertices of $B$, excluded by Section 3.1.

### 3.3. Exactly $t=q=\ell-1$

Both $F=D\cap A$ and $T=D\cap B$ have size $d$. Use Fact A to put the $p=\ell-1$ rows of $U$ on a cycle. We try to insert $F$, the row of $v$. This would give a red $2\ell$-cycle through $v$ with at least $q$ vertices of $B$.

Apply (1) with $z=F$ and $e=d-p\ge0$. Failure implies
$$
 d+e\ge d-r+r(e+1),\qquad (r-1)e\le0.
$$
If $r\ge1$, equality holds. Every row incident to a touched representative contains all of $Y$ and has $e+1$ unused points outside $F$. For $r=1$ both incident rows therefore have the same unused set $L\setminus F$, so replace the touched representative by a point there and reduce to $r=0$.

For $r\ge2$ we have $e=0$, so $p=d$. If $r<d$, the cyclic positions $I\cup(I+1)$ number more than $r$, since $I$ is a nonempty proper subset. Two of their rows have identical singleton unused sets in the $r$-element pool $L\setminus F$. Permute these rows among themselves as in Fact B to contradict (1). If $r=d$, the representatives are all of $F$, and every row consists of $F$ and one further point. These further points are distinct by (1).

For $r=0$, each row meets $F$ and the intersections are entirely unused. Unless all intersections are the same singleton, insert $F$ at a consecutive pair admitting distinct choices. Thus the only possible obstructions are

1. Every $U$ row equals $T\cup\{f\}$ for a common $f\in F$.
2. We have $d=\ell-1$, and each $U$ row equals $F$ together with a point of $T$, these points assigned bijectively.

In fact **every row of $X$ equals $F$**. Suppose $x\in X$ has a different row, so it meets $T$, and choose any other label $y\in X$.

In obstruction 1, if $x$ meets $F\setminus\{f\}$, use cyclic row order $v,x,U_1,\ldots,U_{\ell-2}$. Use a point of $x\cap(F\setminus\{f\})$ first, a point of $x\cap T$ next, $\ell-3$ other points of $T$ internally and $f$ last. Otherwise $x$ has at least $d-1\ge2$ points of $T$. Put $\ell-2$ rows of $U$ between $x$ and $y$. Reserve any point of $y\cap(T\cup\{f\})$ for the last link, possible by size. Choose a different point of $x\cap T$ for the first link, fill the interior with $\ell-3$ unused points of $T$, and close via $v$.

In obstruction 2, put $\ell-2$ rows of $U$ between $x$ and $y$, beginning with the row matched to a chosen point of $x\cap T$. Use that point first. The last $U$-row differs from the first, so it excludes this point and intersects $y$ by size. Reserve a point of that intersection for the last link and use $\ell-3$ other points of $F$ internally. Close via $v$.

Each construction gives a red $2\ell$-cycle through $v$ with $\ell-2$ vertices of $U$ and at least one point of $T$, a contradiction. Thus the entire cut $X\times T$ is blue. If $d\ge\ell$, alternate $\ell$ vertices from each side and apply Section 3.1.

For $d=\ell-1$, the original blue cycle has $d+2$ vertices of $X$ and $d$ of $U$. Take the last two vertices of an $X$-run of length at least two, the following $U$-run of length $m\ge1$, and the next $X$. Keep this string $X,X,U^m,X$ for even $m$ and drop its first $X$ for odd $m$. The arc has $2r$ edges, where $r=\lfloor m/2\rfloor+1\le m$. Join its ends by an alternating path using $n=d+1-r$ vertices of $T$ and $n-1$ further vertices of $X$. Indeed $1\le n\le d$ and at most $3+n-1\le d+2$ vertices of $X$ are used altogether. This blue cycle has $2r+2n=2d+2$ edges and $m+n\ge d+1$ vertices of $B$, contradicting Section 3.1.

## 4. Reserving neighbors

Take an inclusion-minimal $S\subseteq A$ meeting every red $A$-neighborhood of a vertex of $B$. If $|S|\ge\ell$, choose distinct $x_1,\ldots,x_\ell$ in $S$. By minimality there are distinct $y_i\in B$ with $x_i$ their only red neighbor in $S$. Thus the segments $x_i y_{i+2}x_{i+1}$ with indices modulo $\ell$ make a blue $2\ell$-cycle with $\ell>q$ vertices of $B$, contrary to Section 3.

Hence $|S|\le\ell-1$. Outside $S\cup\{v\}$ there are at least $2k+\ell-1\ge3\ell-1$ vertices. Choose $W$ of order $3\ell-1$ there containing as many $B$ vertices as possible. Take a monochromatic $2\ell$-cycle $C$ in $W$. It has at least $q$ vertices of $B$, since either $W\subseteq B$, or $B\subset W$ and at most $\ell-1\le d$ of the $d+q$ vertices of $B$ are left outside the cycle. Thus $C$ is red by Section 3. Each of its vertices in $B$ has a red neighbor in $S$ off the cycle.

## 5. Red cycles with more than $q$ vertices of $B$

Write $r=|A\cap V(C)|$. In this section $r\le\ell+s$.

First suppose $r=0$. If a cycle vertex $y$ has at least two red neighbors in $A$, pair $y$ with a cycle vertex four steps away. Keep the long arc of order $2\ell-3$, append distinct red $A$-neighbors at its ends and close via $v$. Otherwise every cycle vertex has exactly one red neighbor in $A$ and these vertices form a red clique by Section 1. If their neighbors differ, choose two vertices with different neighbors as the ends of a red path of order $2\ell-3$ in this clique and finish as before. If all have the same neighbor $x$, the blue cut from $V(C)$ to $A\setminus\{x\}$ gives a blue alternating $2\ell$-cycle, contrary to Section 3.

Let $r>0$. If two $A$ vertices lie two steps apart on $C$, replace their common intermediate vertex by $v$. Otherwise the $A$ positions and their shift by two are disjoint, so $r\le\ell$. If $r=\ell+s$, then $s=0,\ r=\ell$, and shifting by two interchanges the two types. The pattern is $AABB$ repeated up to rotation. Take the long arc from the first $A$ of a block to its last $B$, omitting one $A$ and one $B$, append a red neighbor in $S$ at the $B$ end and close via $v$.

Now $r+1\le\ell+s$. If an $A$ and a $B$ vertex are three steps apart, use the long arc of order $2\ell-2$ between them, append a red neighbor in $S$ at the $B$ end and close via $v$. This uses at most $r+1$ vertices of $A$.

Otherwise the types are invariant under shifting by three. Both occur, so $3\mid\ell$, and the absence of $A$ vertices two steps apart forces $ABB$ repeated, with $r=2\ell/3$ and $\ell\ge6$. Fix any $B$ vertex $y$ on $C$. One of the two positions four steps from it is a $B$ vertex. The long arc to that position omits precisely one $A$ among three omitted vertices. If $y$ had two red neighbors in $A$ outside $C$, we could choose one distinct from the other end's reserved neighbor in $S$, append them and close via $v$, using $r+1$ vertices of $A$. Thus $y$ has just one such neighbor off $C$.

Orient $C$ so the successor of $y$ is in $A$. Take another $B$ vertex $z$ such that the forward arc from $z$ to $y$ has at least three edges. If $zy$ is red, start at the successor of $y$, go forwards to $z$, across to $y$, then backwards to the third successor of $z$, stopping at $y$ if already there. This omits just the first two successors of $z$ and ends in $B$ by periodicity. Append a reserved neighbor and close via $v$. Hence $y$ has at most two red neighbors in $B\cap V(C)$. This gives
$$
 b\le d_R(y)\le (2\ell/3+1)+(b-4\ell/3+2)<b,
$$
a contradiction.

## 6. Red cycles with exactly $q$ vertices of $B$

Three consecutive $A$ vertices would let us replace their middle vertex by $v$, retaining all $q$ vertices of $B$. Thus the gaps of $A$ vertices between consecutive $B$ vertices have size 0, 1 or 2. Since $2\ell-q=q+2+2s$, the number of size-two gaps exceeds the number of empty gaps by $2+2s$. There are at least two size-two gaps, and $2\ell\le3q$ gives $q\ge3$.

No red chord can skip a single $A$ vertex. Otherwise bypass it and insert $v$ on the edge joining the two $A$ vertices of another size-two gap, retaining all $q$ vertices of $B$.

Orient $C$. Write any size-two gap as $b_i x_i y_i c_i$, with $b_i,c_i\in B,\ x_i,y_i\in A$. Delete $x_i,y_i$ to leave the red path $P$ from $c_i$ to $b_i$. No red path on this vertex set can have one end in $B$ and one in $A$. If it did, we could append a reserved neighbor in $S$ at the $B$ end and close through $v$, retaining all $q$ vertices of $B$.

Thus each red neighbor $z$ of $b_i$ in $P$ must have a $B$ successor in $P$. Otherwise follow $P$ from $c_i$ to $z$, go to $b_i$ and go backwards to the successor of $z$. There are $q-1$ possible such predecessors of $B$ vertices. Among $x_i,y_i$ only $x_i$ is red to $b_i$, since the edge to $y_i$ would skip one $A$ vertex. Outside $C$ at most $k-1=d$ neighbors of $b_i$ are red, since otherwise $C$ itself supplies the pendant copy. Hence
$$
 d+q\le d_R(b_i)\le(q-1)+1+d=d+q.
$$
All possible neighbors in $P$ are present. Equivalently $b_i$ is red to every predecessor of a $B$ vertex on $C$ except $y_i$. Reversing the orientation shows that $c_i$ is red to every successor of a $B$ vertex except $x_i$.

Suppose there are three size-two gaps $i,h,j$ in that cyclic order. Rotate $P$ via $b_i y_j$, giving the path from $c_i$ forward to $y_j$, then across to $b_i$ and backwards to $c_j$. The successor of $x_h$ is still $y_h$. Since $c_j x_h$ is red by the reversed rule, a second rotation yields a path from $c_i$ to $y_h$, forbidden above.

Thus there are exactly two size-two gaps, $s=0$, and no empty gaps. Write the cyclic order as
$$
 b_1 x_1 y_1 c_1\ \cdots\ b_2 x_2 y_2 c_2\ \cdots\ b_1.
$$
Since $q\ge3$, at least one size-one gap occurs. Interchange indices if necessary so the arc from $c_1$ to $b_2$ contains one. It starts $c_1 z u$, with $z\in A,\ u\in B$. The forced red edges include $b_2 y_1$ and $c_2 z$. Form the red path
$$
 u\ \cdots\ b_2,\ y_1,\ c_1,\ z,\ c_2\ \cdots\ b_1,\ x_1,
$$
following the indicated arcs forwards. A displayed arc may be a single vertex if $u=b_2$ or $c_2=b_1$. The path lists every vertex of $C$ except $x_2,y_2$ exactly once. Prepend a red neighbor of $u$ in $S$ and close through $v$. This retains all $q$ vertices of $B$, the final contradiction. This proves the large-degree case and completes the theorem.
