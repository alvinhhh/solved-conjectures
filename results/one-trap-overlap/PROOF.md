# Four regions suffice to improve the one-trap partition guarantee

Salim Rostami asks in [§7 of *The Booby Trap Game on Trees and Beyond*](https://arxiv.org/pdf/2612.38048v1#page=35) whether a polynomial-time algorithm using overlaps can guarantee a larger fraction of the one-trap value. The answer is yes.

**Theorem.** On any finite connected network with length rewards, a polynomial-time algorithm produces an attack guaranteeing at least $125/134$ of the unrestricted one-trap value $V$. The attack uses at most **four** connected regions. Each point belongs to at most **two** of them. The algorithm also gives a defense certifying the ratio. The same conclusions hold on finite connected graphs with nonnegative vertex rewards, and on finite connected metric networks with finite nonnegative Borel rewards in Rostami's mass and quantile query model.

Rostami's Theorem 2 gives the sharp worst-case fraction $8/(10-\sqrt2)$ for the best attack supported on one connected partition. The improvement follows from
\[
\frac{125}{134}>\frac{8}{10-\sqrt2},\qquad 178^2>2\cdot125^2.
\]
The comparison concerns the worst-case fraction of $V$. The new algorithm need not beat the best partition on every instance. The optimal approximation factor and the question for two traps are outside this result.

**Idea.** A split close to equal halves already suffices. The difficult situation has three large bundles of roughly equal reward, so a partition can waste much of one bundle. If a single point in each bundle can block large attacks, put some extra trap probability there. Otherwise, one bundle can be divided into two substantial pieces that can each connect to the outside. This division gives four regions of multiplicity at most two, allowing a single trap to destroy at most half of four equal contributions.

We first prove the theorem for weighted graphs. A region is a nonempty vertex set inducing a connected subgraph. Write $\nu(S)$ for its reward. With a trap in the region the payoff is zero, and otherwise it is $\nu(S)$. If the attacker guarantees $m$ against every trap and a probability measure $\mu$ satisfies
\[
  \nu(S)(1-\mu(S))\le k m \qquad\text{for every region } S,
  \qquad k=134/125,
\]
averaging gives $m\le V\le km$. The same argument works on a network, where a region is a nonempty path-connected set of points. A total reward of zero is settled by attacking the whole space and trapping any point. For positive total reward the ratio is invariant under scaling. All terminating decimals below are exact.

We repeatedly use this calculation. On $j$ positive-reward regions with rewards $L_i$, use probabilities $1/(ZL_i)$ for $Z=\sum_i 1/L_i$. Each surviving region contributes $1/Z$. Thus regions of multiplicity at most $\ell$ guarantee at least $(j-\ell)/Z$.

## 1. Producing the split and the three connections

### At a centroid

A centroid is a point $x$ such that no component after deleting $x$ carries more than half the reward. Here only, normalize total mass to **one**. If all mass is at the centroid, trap it and attack the whole graph. Otherwise let $A$ be a heaviest component, with $0<a=\nu(A)\le1/2$. The two-region attack on $A$ and its complement guarantees $a(1-a)$. The complement is connected since every other component attaches to $x$.

The defense of Lidbetter and Lin used in Rostami (5) has density $p=4a/(1+4a^2)$ relative to $\nu$ and an atom $1-p$ at $x$. Here $0\le p\le1$. A region of mass $s$ missing $x$ earns at most $a(1-pa)$ since $s\le a$ and $2pa\le1$. A region containing $x$ earns $ps(1-s)\le p/4$. Both bounds equal $a/(1+4a^2)$.

* If $a\ge6/25$, this defense and the two-region attack suffice. The function $(1-a)(1+4a^2)$ has derivative $(1-2a)(6a-1)$ and its value at $6/25$ is $14611/15625>125/134$.
* If $a\le6/25$ and another component $B$ has mass $b\ge10a/11$, use $A,B$ and the connected remainder of mass $c\ge1-2a>0$. Against the same defense the required ratio follows from
\[
 a(1/a+1/b+1/c)\le 21/10+a/(1-2a)\le 2k(1+4a^2).
\]
For the last inequality, multiply the gap by $1250(1-2a)$ and set $y=a-1/12$. The result is
\[
 55-1360a+10720a^2-21440a^3
 = (100/27-20y)+(5360-21440y)y^2>0
\]
since $y\le47/300$.
* In the remaining case, use the two-region attack with density $2a$ everywhere for the defense, an additional density $2a$ on $A$, and the nonnegative remainder $1-2a-2a^2$ at $x$. For a region in $A$ the payoff is $s(1-4as)\le a(1-4a^2)\le ka(1-a)$. Indeed $8a^2<1$ and $k(1-a)-1+4a^2=4(a-67/500)^2+11/62500$. A region missing both $A$ and $x$ has $s\le ra$ with $r=10/11$. Its payoff is $s(1-2as)\le ra(1-2ra^2)\le ka(1-a)$. The first quadratic is increasing up to $ra$, and $k(1-a)-r+2r^2a^2$ is decreasing up to $6/25$, where it equals $316/378125$. Finally a region through $x$ earns at most $2as(1-s+a)\le a(1+a)^2/2\le ka(1-a)$, by the last comparison at $a=6/25$ and monotonicity.

This treatment uses at most three regions. Rostami already obtains the stronger centroid fraction $26/27$ with a partition whose size can grow. We use the shorter support to keep the four-region bound uniform.

### Without a centroid

Normalize total mass to **three** from here on. We give a component-search proof of the three-bundle structure in Rostami's Lemma EC.1 that also supplies the connecting sets used below.

For each vertex $q$, let $H(q)$ be the unique component of the graph minus $q$ with mass above $3/2$, and let $A(q)$ be its complement. Then $q\in A(q)$, the set $A(q)$ is connected, $\nu(A(q))<3/2$, and every edge leaving $A(q)$ leaves at $q$.

Choose $s$ maximizing $\nu(A(s))$, breaking ties by maximum cardinality. For every $a\in H(s)$, the set $A(s)$ is contained in $H(a)$. Indeed, it is connected and avoids $a$. If disjoint from $H(a)$, it would be contained strictly in $A(a)$, which also contains $a$. This contradicts the choice even if all the added vertices have zero reward. Choose $t\in H(s)$ maximizing $\nu(A(t))$ there, again breaking ties by maximum cardinality. Thus $A(s)$ and $A(t)$ are disjoint.

Start with $L=A(s)$. Maintain connected sets $L$ and $R=V(G)\setminus L$ with $A(s)\subseteq L$, $A(t)\subseteq R$ and $\nu(L)\le3/2$. If $\nu(L)=3/2$, stop and play the split. It guarantees $3/4$, optimal by the uniform defense $\nu/3$. Otherwise $R$ is heavier than $A(t)$, and the connected graph on $H(t)$ contains $L$ and some vertex outside $L$. Hence there is an edge from $L$ to $R\setminus A(t)$.

Choose a connected $B$ with $A(t)\subseteq B\subseteq R$, maximizing $|B|$ subject to an edge from $L$ to some $a\in R\setminus B$. Put $K=R\setminus B$. Every edge from $B$ to $K$ ends at $a$, since a different neighbor could be added to $B$ while keeping the contact at $a$. Such an edge exists by connectivity of $R$. Every edge from $L$ to $K$ also ends at $a$, since a second contact would allow adding $a$ to $B$. Every vertex of $K$ can reach $a$ within $K$ by following a path in $R$ toward $B$. Thus $K$ is connected and has no exit except at $a$.

As $a\in H(s)$, the component $H(a)$ contains $A(s)$ and therefore all of $L$. It misses $K$, since one cannot enter $K$ from outside while avoiding $a$. Since $L$ weighs less than $3/2$, the heavy component also meets $B$, hence contains all of $B$. We obtain
\[
 H(a)=L\cup B,\qquad K=A(a).
\]

If $\nu(L\cup K)\le3/2$, replace $L$ by $L\cup K$ and repeat. This is a legal expansion, with new complement $B$, and adds at least one vertex. Otherwise stop. At this step $B$ has mass below $3/2$ and both $L$ and $B$ have connected complements. Put $d=\max\{\nu(L),\nu(B)\}$. We have
\[
 3-2d\le\nu(K)\le\nu(A(t))\le\nu(A(s))\le d,
\]
using $a\in H(s)$ and the two maxima. Hence $d=1+z$ with $0\le z<1/2$. Choose the split whose smaller side has mass $d$. Its inverse-reward guarantee and our target defense bound are
\[
 g=d(2-z)/3,\qquad U=kg .
\]

The three disjoint bundles $A_i=A(s),A(t),K$ have distinct roots $x_i=s,t,a$, respectively, and masses $h_i$ satisfying
\[
 \tau=1-2z\le h_i\le d.
\]
A connected set meeting a bundle and its exterior must visit its root. For the pairs $(s,a),(t,a),(s,t)$ start with $L\cup\{a\}$, $B\cup\{a\}$ and $H(a)$, respectively. These sets are connected, and their triple intersection is empty. Remove $A(s)\setminus\{s\}$ and $A(t)\setminus\{t\}$ from each. Connectivity is preserved, since each removed interior attaches only at its root. The resulting sets $P_{ij}$ connect their indicated roots, avoid the third bundle, and meet each incident bundle only at its root. Their triple intersection is still empty.

For a fixed candidate contact $a$ adjacent to $L$ in $R\setminus A(t)$, the largest possible $B$ is the component of $R\setminus\{a\}$ containing $t$. Trying all such contacts implements the maximum above. No search over arbitrary connected sets is necessary.

## 2. A defense away from equal thirds

For $z\ge1/8$ the uniform defense gives $3/4\le U$. Suppose $3/500\le z\le1/8$. Set

\[
 b=\frac{1-(134/375)(2-z)}{1+z},\qquad w=\frac13-b,\qquad
 e=\max\{0,(1/10-z)/200\},\qquad \theta=\frac{e}{2zw}.
\]

We have $0<b<1/3$ and $0\le\theta\le1$, as checked below. Mix the following two probability measures, giving the second weight $\theta$.

1. From the uniform defense move density $w$ on each $A_i$ to its root, leaving the rest unchanged.
2. Use density $b$ everywhere and an atom of mass $w$ at each root.

Densities are with respect to reward. This interpolates between moving mass proportional to the bundle sizes and assigning equal atoms to the three roots.

If $s\le d$, the payoff is at most $s(1-bs)\le d(1-bd)=U$. For $s>d$, $S$ contains the root of every bundle it meets. In the first defense its mass is at least $s/3$. If it contains two or more roots, the mixture also gives mass at least
\[
 bs+2w[(1-\theta)\tau+\theta]=bs+2w\tau+2e .
\]
Thus the payoff is at most $(1-2w\tau-2e)^2/(4b)$. If $S$ contains just one root, it has $s\le m=3-2\tau=1+4z$. The mixture has mass at least $s/3-\theta w(s-1)\ge s/3-2e$, giving payoff at most $m(1-m/3+2e)$ since $m\le3/2$. If it contains no root then $s\le3-3\tau=6z<d$.

Here are rational certificates for the inequalities used above. Clearly $w=3(2-z)/(125(1+z))>0$ and $b>0$. For $z\le1/10$,
$3000d(2zw-e)=-129z^2+603z/2-3/2>0$ by concavity and the two endpoints. Above that interval $e=0$.
The gap $3000[U-m(1-m/3+2e)]$ is $15048z^2-2910z+141$ below $1/10$ and $14928z^2-2928z+144$ above it. Both quadratics have negative discriminant. Finally put $F=9000000d^2[4bU-(1-2w\tau-2e)^2]$.
For $z\le1/10$, writing $y=z-1/20$, expansion gives
\[
 F=(-4663300y^2-2669736y+8175321/10)y^2+(162729/50)y+1514619/8000.
\]
Both the bracket and the sum of the last two terms are positive for $|y|\le1/20$. For $z\ge1/10$, with $y=z-1/10$,
\[
 F=(-4679680y^2-3399680y+3873984/5)y^2+(6650176/25)y+254128/125>0
\]
since $0\le y\le1/40$. This proves both bounds.

## 3. A rooted alternative near equal thirds

For the rest suppose $0\le z\le3/500$. Thus $.988\le h_i\le1.006$. All finite decimals below are exact. Consider a single connected weighted bundle $A$ with root $x$ and this mass range. The following two outcomes suffice.

* **Gate.** There is a vertex $v$ such that each connected subset of $A$ avoiding $v$ has mass at most $.97$. Furthermore, a connected region containing $x$ and missing $v$ misses at least $.649$ mass of $A$. We may take $.65$ on graphs.
* **Split.** A component $C$ of $A-y$ has mass greater than $.97$ and avoids $x$ (possibly $x=y$). There is a partition $C=R\sqcup T$ such that both $R\cup\{y\}$ and $T\cup\{y\}$ are connected and the two parts each have mass at least $.16$.

To prove this alternative on graphs, first test $x$. If no component of $A-x$ has mass greater than $.97$, it is a gate. Otherwise among all pairs $(y,C)$ where $C$ is a component of $A-y$ not containing $x$, of mass greater than $.97$, minimize the **number of vertices** of $C$. Such a pair exists by the test with $y=x$. The remainder $A\setminus C$ is connected and contains both $x$ and $y$.

For $a\in C$, let $D_a$ consist of $a$ and all vertices separated from $y$ by deletion of $a$ in $A$. Every component of $A-a$ other than the one containing $y$ lies in $C\setminus\{a\}$ and avoids $x$. It has mass at most $.97$ by minimality. If $D_a$ has mass at least $.65$, the component containing $y$ has mass at most $1.006-.65$. This gives a gate at $a$, since $x$ is on the $y$ side and no excursion outside the bundle bypasses $a$.

It remains to split $C$ when all these $D_a$ have mass less than $.65$. Start with $R$ empty, $T=C$, keeping both sides connected to $y$. While $R$ has mass less than $.16$, consider all vertices $a\in T$ adjacent to $R\cup\{y\}$. At least one exists, since $C\cup\{y\}$ is connected. Let $E_a$ consist of $a$ and the vertices of $T$ cut off from $y$ by deleting $a$ **within $T\cup\{y\}$**. Choose a candidate minimizing $|E_a|$.

No vertex $b\in E_a\setminus\{a\}$ is adjacent to $R\cup\{y\}$. Otherwise $b$ is a candidate and $E_b$ is properly contained in $E_a$. Indeed, all vertices outside $E_a$ in $T$ can still reach $y$ without $b$, and so can $a$ by a simple $a$–$y$ path in $T\cup\{y\}$, whose suffix avoids $a$ and hence $b$. Thus $E_a\subseteq D_a$, since its cut-off components cannot leave via $R$, via $y$, or via the outside of $C$. Transfer $E_a$ to $R$. Every transferred component touches $a$, so the connectivity invariants hold. At least one vertex moves in each iteration. On crossing $.16$, the mass of $R$ is less than $.16+.65=.81$, leaving more than $.16$ for $T$. This proves the alternative using just component searches.

## 4. The attack from one split

Suppose the split outcome holds on $A_1$, after relabeling. Write $P=A_1\setminus C$, a connected set containing $x_1$ and $y$. Exchange $R$ and $T$ if necessary to make $R$ the lighter part. Then $.16\le\nu(R)\le1.006/2=.503$. Both connectivity conditions are unchanged. Use the four regions
\[
 C,\qquad R\cup P\cup P_{12}\cup A_2,\qquad
 T\cup P\cup P_{13}\cup A_3,\qquad A_2\cup P_{23}\cup A_3 .
\]
They are connected by the split and the connections from §1. Each point of $C$ belongs to $C$ and exactly one of the next two regions. Each point of $P$ belongs only to the middle two. The bundles $A_2,A_3$ are each used twice, and the remaining points are on at most two of the connecting sets. Thus the load bound includes all roots, even those of zero reward.

Write $r=\nu(R)$. The four rewards $L_i$ are bounded below respectively by
\[
 .97,\qquad .988+r,\qquad .988+.97-r,\qquad 1.976
\]
with $.16\le r\le .81$. Hence
\[
 Z=\sum_i 1/L_i\le1/.97+1/1.148+1/1.798+1/1.976 <125/42 .
\]
Indeed the middle two lower bounds have fixed sum and their product is smallest at an endpoint of the interval for $r$. The inverse-reward attack therefore guarantees $2/Z\ge84/125$.

For the defense use density $2/7$ everywhere, with an atom of $1/21$ at each root. This has total mass one. For $s\le d$ the payoff is at most
\[
 (503/500)(1-(2/7)(503/500))=627241/875000 .
\]
If $s>d$, the region must meet a root, since $6z<d$. If it meets exactly one, $s\le1+4z\le128/125$, so its payoff is at most
\[
 (128/125)(20/21-(2/7)(128/125))=221696/328125 .
\]
Both quadratics are increasing up to the stated caps. With at least two roots the payoff is at most $(19/21)^2/(4\cdot 2/7)=361/504$. All three upper bounds are less than $k(84/125)$.

## 5. The defense from three gates

Otherwise all three bundles have gates $v_i$. Use density $11/40$ everywhere and put mass $17/375$ at each root and $13/1000$ at each gate. Coincident atoms add. These masses sum to one including the continuous or weighted part. The following bounds on the payoff are all at most $268/375\le U$. Each finite cap in the table is at or below the maximum point of the corresponding quadratic, except for rows where the unrestricted maximum is used.

Situation | Cap on $s$ | Payoff bound as a function of $s$
---|---|---
Contained in $A_i$, missing its gate | $.97$ | $s(1-11s/40)$
Contained in $A_i$, hitting its gate | $1.006$ | $s(1-13/1000-11s/40)$
No root, not in one bundle | $.036$ | $s$
Exactly one root, not in one bundle | $1.024$ | $s(1-17/375-11s/40)$
Two roots, both their gates missed | $.714$ | $s$
Two roots, one of their gates missed | $1.363$ | $s(1-34/375-13/1000-11s/40)$
Two roots, both their gates hit | unrestricted | $s(1-34/375-26/1000-11s/40)$
Three roots | unrestricted | $s(1-51/375-11s/40)$

To check the caps, outside the first two rows every unvisited root costs its entire bundle of mass at least $.988$. For each visited root with an unvisited gate, at least $.649$ more mass is missed in that bundle. The missing pieces for different indices are disjoint. For two roots and two missed gates the bound is $3-.988-2(.649)=.714$. The last two payoffs are bounded by $a^2/(4b)$ for a quadratic $s(a-bs)$. Thus the split of §1 is sufficient in the gate case.

## 6. Passing to networks

Let $Q$ be a finite connected metric graph, with loops and multiple arcs allowed, and let $\nu$ be a nonnegative Borel reward of total mass three. Use Rostami's incidence construction from §EC.7 with a finer grid. First subdivide loops so every open arc has distinct endpoints. On each open arc insert quantiles at the positive multiples of $.001$ strictly below its mass, keeping each repeated location only once. This takes at most 2,999 quantile queries in total, in addition to the loop preprocessing. At a quantile of level $t$ the mass strictly to its left is at most $t$, and that up to and including it is at least $t$. Using the last level at the left endpoint and the first at the right bounds the mass of each intervening **open** cell by $.001$, also valid for the initial and final cells.

Use one graph vertex for each singleton point in the subdivision and one for each open cell, assigning each its actual reward. Edges encode incidences between cells and endpoints. A connected vertex set lifts to the connected union of its elements, preserving mass. Conversely the elements met by a connected region induce a connected graph, even if the region traverses only part of a cell. Indeed a separation into two nonempty classes with no incidence between them gives a relative separation, by taking small neighborhoods inside cells and small stars at vertices.

**Centroids.** A network centroid makes its element a graph centroid, since each component avoiding that element lies in a single piece avoiding the centroid. A graph centroid representing a point is a network centroid by the converse correspondence. If a graph centroid represents a cell, deleting that cell leaves exactly two components, one at either end. There must be at least two since their total mass exceeds $3/2$, and the cell vertex has degree two. Collapse their masses $L,R\le3/2$ to the two endpoints of the closed cell and keep the actual measure on its open interior. Endpoint rewards are already included in $L,R$. Choose a median of this measure, using the corresponding endpoint if $L$ or $R$ equals $3/2$, otherwise the open-cell quantile at level $3/2-L$. Each strict side has mass at most $3/2$, so even an endpoint median is a network centroid. Insert the median if needed. Apply the centroid argument of §1 to the actual pieces after deleting the point, rescaling to total mass one.

**Roots.** In the remaining case use the sweep of §1 on the incidence graph. The split lifts directly. Only $z<1/8$ requires the bundles. We show all three roots are point vertices. Every bundle has an external neighbor. If $A(s)$ has only one such neighbor $q$, it is a component after deleting $q$ and is too light to be $H(q)$. Hence $A(q)$ strictly contains $A(s)$, contrary to the choice of $s$. The same applies to $A(t)$, because a unique external neighbor $q$ must lie in $H(s)$. Indeed $A(t)$ is a proper subset of the connected set $H(s)$ since it has smaller mass. Thus $q$ was eligible in the second maximization. These arguments use both cardinality tie-breaks when $q$ has zero reward. The root $a$ of $K$ already has neighbors in both $L$ and $B$.

Each root therefore has at least two external neighbors. A cell root could have no internal neighbor, so its connected bundle would consist of that cell alone. But $h_i\ge1-2z>3/4$ and cells weigh at most $.001$. This proves the assertion. The lifted bundles consequently have the same attachment property against every connected network region. The estimates in §§2 and 4 use the actual intersection masses, including for partially occupied cells. Lifting the four regions as unions of whole elements preserves the pointwise load bound, including all endpoints.

**Gates.** A point gate has both properties of §3 directly by the incidence correspondence. Suppose a graph gate instead represents an open cell. Its deletion must disconnect its bundle, since the remaining mass is at least $.988-.001>.97$. Its degree is at most two, so there are exactly two components, one containing the root. Choose as the actual gate the endpoint in the **other** component. A connected subset of the bundle avoiding that endpoint either stays inside the other component, of mass at most $.97$, or can use only the root component and the cell, together of mass at most $1.006-.65+.001=.357$. A region containing the root and missing the chosen endpoint misses the entire other component, of mass at least $.65-.001=.649$. No exterior detour can enter that component by another route. This gives exactly the bounds used in §5 without a discretization error.

## 7. Cost

For a graph with $n$ vertices and $m$ edges, finding the heavy components and the two maxima needs $O(n(n+m))$ operations. Each expansion of §1 tries at most $n$ contacts by component search and adds a vertex when it continues. In each of three bundles, the search of §3 tries all deletions and then makes at most $n$ transfers, each testing at most $n$ deletions. The overall bound is $O(n^2(n+m))$ operations.

The incidence graph has size linear in the network description plus the fixed quantile budget. The algorithm needs point and interval masses and the subdivision quantiles, plus at most one median query. For general measures the bound counts operations and queries in Rostami's model, excluding their internal cost and the cost of sampling from a specified measure. For rational lengths or vertex rewards, the construction uses numbers of polynomial bit length, since it uses subset sums, comparisons and a fixed number of products and quotients of the resulting masses. The attack is specified by at most four regions and their probabilities. The defense is given by multiples of the reward measure on specified sets and by point masses.
