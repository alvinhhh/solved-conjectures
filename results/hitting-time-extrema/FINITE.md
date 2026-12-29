# Finite bounds and the graph at the cutoff

Let $G$ be a finite connected simple graph with $n$ vertices and $m\ge12\,000\,000$ edges. Write $H(x,y)$ for the expected first hitting time of $y$ from $x$ under simple random walk, and $\varphi=\max_{x,y} H(x,y)$. Put
$$
 k=m-n+1,\qquad b=\lfloor\log_2(2m+1)\rfloor+1,\qquad L=7+128b.
$$

**Below the density threshold.** If $k\ge1$ and $16m<21n$, the minimum is $2m+1$. The only minimizers are stars with $k$ disjoint extra edges among their leaves. In every such graph the worst ordered pairs are exactly those going from a matched endpoint to an unmatched leaf.

**At the threshold.** If $16m=21n$, every graph satisfies
$$
 \varphi\ \ge\ \frac{104}{105}(2m-2)-L. \tag{1}
$$
If also $\varphi<2m+1$, then $G$ is obtained from a connected simple $7$-regular graph $F$ on $N=n/8=2m/21$ vertices by replacing each edge with a three-edge path. Every cyclic nonbacktracking walk of positive length $h$ in $F$ satisfies
$$
 \frac5{13}\left(\frac{\varphi}{6^h}-58\right)
 \ \le\ \frac{105}{104}(\varphi+L)-(2m-2). \tag{2}
$$
The walk may repeat edges or vertices. The last edge followed by the first must also avoid immediate reversal. In particular (2) applies to every simple cycle.

## The finite argument

Since $16m<21n$ means $16(k-1)<5n$, the [incidence count](SHARP.md) forces a leaf whenever $\varphi\le2m+1$ on the strict side. The [leaf argument](MINIMUM.md) gives the asserted shape, and the first-step equations give the pair values. A star with these extra edges exists at every such size. At equality of densities, strict improvement excludes a leaf. Equality in the incidence count forces degree seven at every branch and exactly two degree-two vertices in each run, as in [the equality argument](BOUNDARY.md). At first a run could return to its own branch, or two could have the same endpoints.

Fix an internal target $s$. Write $f_i=\varphi-H(i,s)$. For the oriented edge $i\to j$, let $d_{ij}$ count consecutive internal vertices going backwards from $i$ away from $j$, including $i$ when it is internal. This takes values $0,1,2$ and
$$
 q_{ij}=\frac5{8+5d_{ij}}
$$
satisfies the [directed edge recursion](ESCAPE.md). At a branch the six other incoming terms are each $5/18$. At an internal vertex the two incoming terms are $5/8$ and $5/13$, summing to $105/104$. Define
$$
 P_{ij}=\frac{f_i-f_j}{q_{ij}}+f_j+L,\qquad A_{ij}=P_{ij}+26+16d_{ij}.
$$
The transfer estimate at $t=8b$ gives $P_{ij}\ge0$ because $7(7/8)^t(2m+1)\le7$ and $16t=L-7$. The first-step identity summed over all vertices gives
$$
 \sum_{i\sim s}q_{is}P_{is}=\frac{105}{104}(\varphi+L)-(2m-2). \tag{3}
$$
This gives (1) under strict improvement. If $\varphi\ge2m+1$, (1) is immediate.

For consecutive oriented edges $z\to i\to j$ with $z\ne j$, let $R=\sum_{w\sim i,\,w\ne j}q_{wi}$. The recursion gives $q_{ij}=R/(1+R)$. Since $\sum_{w\sim i} f_w\le\deg(i)(1+f_i)$, including at the target, expanding the definition gives
$$
 q_{zi}P_{zi}\le\sum_{w\sim i,\,w\ne j}q_{wi}P_{wi}
 \le R P_{ij}+\deg(i).
$$
At a degree-two vertex $R=q_{zi}\ge1/8$ and $d_{ij}=d_{zi}+1$, so $A_{zi}\le A_{ij}$. At a branch $q_{zi}=5/18$, $R=5/3$ and $(d_{zi},d_{ij})=(2,0)$, giving $A_{zi}\le6A_{ij}$. On leaving $s$ we have $A_{sj}\ge\varphi$, since $q_{sj}\le1$ and $f_s=\varphi\ge f_j$.

Thus a nonbacktracking return to $s$ through $h$ branch visits forces its final incoming $P$ to be at least $\varphi/6^h-58$. Using nonnegativity and $q_{is}\ge5/13$ in (3) gives (2). The bound $L+58\le m/2000$ follows from $1\,200\,000b\le2^b$ for $b\ge25$, by induction, with smaller $b$ handled by the size hypothesis. For $h\le2$, the right side of (2) minus its left side is increasing in $\varphi$ and is negative even at $2m+1$. This excludes any returning run and any two parallel runs, since such returns exist at their internal vertices through one or two branches. The degree sum gives $2m=2n+5N$. Contracting the runs now gives the simple graph $F$ and its two stated counts. Starting at the first internal vertex of an oriented edge lifts any cyclic nonbacktracking walk of $F$ to the required return.

## Scope

The finite results are formalized in WalkThreshold, WalkRegular and WalkBoundary, with the construction of the kernel in WalkSkeleton, WalkRepresentation and WalkPorts. The main conclusions are threshold_value, threshold_minimum, MatchedStar.pair_values, boundary_lower and boundary_cycles in the namespace WalkExtrema.Graph.

Combining (1) and (2) with the separate [upper bound](LOGGIRTH.md) gives girth at least $\log_6 N-4\log_6\log N-O(1)$ for minimizing kernels. This consequence uses a written asymptotic construction. Strict improvement alone does not supply that upper bound.
