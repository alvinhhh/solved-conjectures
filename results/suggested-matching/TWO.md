# The sharp value with two suggestions per vertex

[Question and model](README.md) · [Degree three](THREE.md) · [Exact inequalities](verify.py)

**Theorem.** For a fixed maximum-cardinality 2-matching $H$, accepting its feasible arrivals, the best worst-case ratio over all rules selecting $H$ is

$$2g=\frac{2(1-e^{-3})}{3}=0.63347528775475\ldots.$$

The selector may use unlimited computation. For the guarantee, among maximizers successively minimize the numbers of isolated vertices, three-vertex path components and triangle components. The upper bound uses simple graphs with a unique maximum 2-matching, so randomizing the selection cannot help. It also applies when feasible suggestions may be rejected.

## 1. Exchange arguments

Write $P_j$ for a path on $j$ vertices and $C_j$ for a cycle on $j$ vertices. A parallel pair forms $C_2$. Call a label outside $H$ extra. Count components on the whole vertex set, and let $a_i$ count copies of $P_i$ for $1\le i\le4$. Let $s$ be the sum of $j-4$ over paths of order $j\ge5$, plus the sum of $j$ over nontriangle cycles.

**Every ordinary matching $M$ in the type graph misses at least $a_1+a_3$ vertices.** Among suggestions tied under all three criteria take a temporary $H'$ maximizing overlap with $M$. The numbers $a_1,a_3$ are unchanged. No extra edge relative to $H'$ connects vertices both having degree below two, since it could be added.

Take a vertex that is isolated or a leaf of a $P_3$ in $H'$. If its matching edge lies in $H'$, the partner is a $P_3$ center. Otherwise the partner $v$ has degree two. Suppose $v$ is not a $P_3$ center.

* If $v$ is on a cycle, delete either edge of the cycle at $v$ and add the matching edge. This opens the cycle and attaches it to the isolate or path.
* If $v$ is internal to a path on at least four vertices, one arm from $v$ has at least two vertices beyond $v$. Cut off that arm at $v$ and add the matching edge. Both parts of the cut path had at least two vertices.

Attaching an isolate reduces the number of isolates. Attaching a $P_3$ creates a path on at least five vertices. The detached arm, if present, can replace at most the single $P_3$ lost. No triangle is created. The removed label cannot be in $M$, since $v$ already uses the added edge in $M$. Thus the selection criteria improve or the overlap increases, both impossible. The $a_1+2a_3$ specified vertices have just $a_3$ possible partners in $M$, which proves the bound. Only this argument uses $H'$.

Return to $H$. Let $L$ be its set of vertices of degree at most one, isolates included.

**There is no extra edge from $L$ to a triangle.** Otherwise remove a triangle edge at the contact and add the extra edge. The resulting path has at least four vertices. Either an isolate or $P_3$ is eliminated, or the number of triangles falls with the earlier counts unchanged.

**If both outer labels of a $P_4$ are absent, at most one of its two central vertices can be matched into $L$.** Otherwise the two matching edges to distinct vertices of $L$ must be extra. Deleting the middle edge and adding both would increase the suggestion's cardinality. The argument also covers unselected parallel labels.

## 2. Two estimates for the offline deficiency

Write $N$ for the number of vertices and $D=N-2\,\mathbb E[\mathrm{OPT}]$. The case $m=1$ is immediate. For $m\ge2$ put $q_i=(1-i/m)^m$ for $i=1,2$. The first exchange argument gives $D\ge a_1+a_3$. Counting unmatched vertices in $L$ gives the second estimate

$$D\ge a_1+a_3+2q_1a_2+q_2a_4-s.$$

Indeed the only possible matches internal to $L$ are present $P_2$ labels, since any extra edge there could be added. Isolates need one partner each outside $L$. Each missing $P_2$ requires two, each $P_3$ contributes two leaves and one possible partner, and each $P_4$ contributes two leaves and at most two possible partners. The last number falls to one when both outer labels are absent. Each longer path can supply a surplus of at most $j-4$ partners. Nontriangle cycles can supply at most their orders. Triangles supply none. These are counts of slots in a realized matching. Taking expectations uses only the individual absence probabilities.

Take $\beta=1/16$ except when $a_4>0$ and $m\le5$, when we take $\beta=1/8$. In that case there can be a $C_2$ alongside the $P_4$, but no longer path or larger cycle. Interpolation gives

$$D\ge a_1+a_3+\beta(2q_1 a_2+q_2 a_4-s). \tag{1}$$

## 3. Greedy reward on the selected components

Set $p=1-e^{-1}$, $h=(1-e^{-2})/2$ and $g=(1-e^{-3})/3$. By [the Poisson comparison](THREE.md#3-sufficient-events-for-acceptance), independent rate-one Poisson processes up to time one suffice for a lower bound. On each component, only first arrivals matter. Transforming an exponential time $t$ to $1-e^{-t}$ gives independent uniform clocks on $[0,1]$, processed up to $p$.

A $P_2$ gives $p$, a $P_3$ or $C_2$ gives $2h$, and a triangle gives $3g$. A target label with one or two neighboring labels is taken if its clock is first among its closed neighborhood and at most $p$. This gives $h$ or $g$ respectively.

For a longer path or cycle, consider each direction from a target $e$ with two successive labels $f,d$ in that direction. Another sufficient event has clocks $z<y<x\le p$ at $d,f,e$ respectively. Require the other neighbor of $e$, if present, to follow $x$, and the further neighbor of $d$, if present, to follow $z$. Then $d$ blocks $f$ and $e$ is taken. For a fixed $e$ the two directions give disjoint events, both disjoint from the first-clock event.

With both outside neighbors present the bonus is at least

$$B=\int_0^p(1-x)\int_0^x\int_0^y(1-z)\,dz\,dy\,dx=p^3/6-p^4/6+p^5/30.$$

On a four-cycle the outside neighbors coincide, replacing $(1-x)(1-z)$ by the larger $1-x$. With only the neighbor beyond $e$ missing, drop $1-x$ to obtain $B_0=p^3/6-p^4/24$. With only the one beyond $d$ missing, drop $1-z$ to obtain $B_1=p^3/6-p^4/8$.

Write $\delta=2g-p$. The resulting lower bounds are as follows.

* On $P_4$ each end has a bonus of $p^3/6$ because both outside neighbors are absent. This gives $2h+g+p^3/3=4g-\delta$.
* On $P_j$ for $j\ge5$ the $2(j-3)$ directed choices include two of each boundary kind. Thus the bound is $2h+(j-3)g+2B_0+2B_1+2(j-5)B\ge jg+(j-4)g/16$. At $j=5$ the excess over $5g$ exceeds $0.0296$. Each increase in $j$ raises the excess by $2B>0.0376$, also larger than $g/16$.
* On $C_j$ for $j\ge4$ the bound is $j(g+2B)\ge jg(1+1/16)$. A $C_2$ gives $2h\ge2g(1+1/8)$.

Both $P_2$ and $P_4$ may lose $\delta$ relative to $g$ times their order. But $0<\delta<0.001355$ and $2\beta gq_1\ge g/32>\delta$. If a $P_4$ occurs, then $\beta g q_2>\delta$ as well. For $m\ge6$ the product is at least $g(2/3)^6/16>0.00173$. For $3\le m\le5$ it is at least $g/216>0.00146$. These use the monotonicity of $(1-i/m)^m$ for $m\ge i$. The [scalar checks](verify.py) use consecutive alternating partial sums for $e^{-1}$.

Adding the component bounds, using $2h\ge2g$ on each $P_3$ and the exceptional-case observation before (1), gives

$$\mathbb E[\mathrm{ALG}]\ge g[N-a_1-a_3-\beta(2q_1 a_2+q_2 a_4-s)]\ge g(N-D)=2g\,\mathbb E[\mathrm{OPT}].$$

## 4. A unique maximum and a nearly perfect realized optimum

Take $k$ successive blocks, each consisting of $k$ vertex-disjoint triangles with vertices labeled $a,b,c$ in each triangle. Add all edges from the $a$ vertices of each block to the $b,c$ vertices of the next block. There are no other edges. This is a simple graph with $N=3k^2$ vertices and $m=3k^2+2k^2(k-1)$ unit labels.

The triangles alone give a spanning 2-factor, so every maximum 2-matching saturates every vertex. In the first block $b,c$ have only their two internal edges. This forces their whole triangle, leaving $a$ no capacity for external edges. The same argument applies block by block. The suggestion is unique. A policy restricted to it can get at most one reward per triangle with any internal arrival, so

$$\mathbb E[\mathrm{ALG}]\le k^2[1-(1-3/m)^m].$$

For the offline bound first use independent rate-one Poisson arrivals through time one. Each edge is present independently with probability $p$. Inside each triangle form a plan using just its three internal labels and an independent coin.

* If $bc$ is present, normally use it and offer $a$ to the next block. If in addition $ab$ or $ac$ is present, with conditional probability $(p-1/2)/(p[1-(1-p)^2])$ use one such edge instead and request a partner from the preceding block for whichever of $b,c$ remains. The coin bias is in $[0,1]$ by the [exact check](verify.py).
* If $bc$ is absent but $ab$ or $ac$ is present, take one of those present edges and make the same single request.
* Otherwise offer $a$ and request partners for both $b,c$.

The offers and requests are exactly the vertices left free. The number of offers minus the number of requests is $+1$ with probability $p-(p-1/2)=1/2$ and $-1$ otherwise. Thus their means coincide. The expected absolute difference between total offers in one block and total requests in the next is $O(\sqrt k)$ by independence, bounded variance and Cauchy–Schwarz.

Conditional on the internal plans, all crossing labels remain independent Bernoulli trials of parameter $p$. At each boundary fix both vertex orders from the plans alone. Process the smaller side in its fixed order. Expose only edges from the current vertex to currently free candidates and take the first present one. With $j$ vertices of the smaller side still to process including this one, at least $j$ candidates remain. All these edges are fresh conditional on the earlier exposures. The failure probability is therefore at most $(1-p)^j$. The expected number of failures per boundary is at most $(1-p)/p$. Each failure leaves two extra unmatched vertices beyond the imbalance. Incoming and outgoing matches at a block use disjoint vertices. Including the requests at the first block and offers at the last, the expected number of unmatched vertices is $O(k^{3/2})$.

Couple the Poisson and fixed horizons by using a common infinite sequence of uniform labels. Appending or deleting the last draw changes the optimum by at most one. The expected absolute difference in draw counts is at most $\sqrt m=O(k^{3/2})$. Thus the fixed-horizon expected optimum is at least $3k^2/2-O(k^{3/2})$. Dividing and letting $k$ grow gives the upper limit $2g$, as claimed.

## 5. An example with unfavorable ties

Attach $r$ leaves at $a$ in a triangle $abc$. The triangle alone is a maximum 2-matching, since $a$ has capacity two and only $bc$ avoids $a$. With $m=r+3$ draws this suggestion gives limiting reward $1-e^{-3}$. Offline can take one leaf edge when present and take $bc$ when present. Only $bc$ can supply a second match, and the probability of no leaf edge tends to zero. The limiting ratio is $(1-e^{-3})/(1+p)<0.583$. The same limit holds for $r$ disjoint copies of this example with $r$ leaves each, so the matching number may grow too.
