# A logarithmic error at the transition

For every sufficiently large even $N$, the minimum of the largest directed mean hitting time over connected simple graphs on $8N$ vertices with $21N/2$ edges satisfies
$$
 \boxed{\displaystyle \varphi_*(8N,21N/2)=\frac{104}{5}N+O(\log N).}
$$
Every minimizing graph is a three-edge subdivision of a simple $7$-regular graph whose girth is at least
$$
 \log_6 N-\log_6\log N-O(1).
$$
The same structural conclusion holds for any sequence attaining the displayed upper estimate. Throughout, $\log$ without a subscript is natural.

The [finite lower bound and cycle inequality](FINITE.md) reduce the problem to the upper estimate. We sharpen the [previous construction](LOGGIRTH.md) by bounding the sum of endpoint probabilities over a whole interval of lengths. Two different estimates are needed, according as the walk stays in the subgraph formed by earlier walks or uses a new edge.

## Choosing the graph

Use the uniform distribution on labeled simple $7$-regular graphs $F$ of order $N$ and girth greater than
$$
 g=2\left\lfloor\tfrac12\log_6(N/10^5)\right\rfloor,\qquad a=g/2.
$$
Thus $6^g=\Theta(N)$. The switching and expansion arguments of [LOGGIRTH](LOGGIRTH.md) still apply with these constants. Indeed a ball of radius $g$ contains at most $1+7(6^g-1)/5$ vertices. Fewer than $40\cdot6^g$ oriented edges meet the two forbidden balls around the first edge. This leaves a distant edge in the proof of nonemptiness. In the expansion estimate the second internal edge had at least $4(N-s)\ge2N$ choices before the distance restriction, so the multiplicative penalty is at most $(1-20/10^5)^{-1}$. Both squared-ratio bounds $1/12$ and $3/5$ still hold since the uncorrected bounds are $(1.5/5.5)^2$ and $(3/4)^2$. Hence with probability tending to one every vertex set of size $s\le N/2$ has at least $s/10$ edges leaving it.

We also retain the conditional edge bound. If a set $J$ of $O(\log^2 N)$ edges has been required present, every other specified edge has conditional probability at most $14/N$ whenever the conditioning event has positive probability. In fact the switching that deletes this edge has at least $7N-40\cdot6^g-2|J|\ge7N/2$ choices and at most $49$ inverse choices.

## Exposing walks

Write $B_j(x,y)$ for the endpoint probability at $y$ of a nonbacktracking walk of length $j$ from $x$. The first step is uniform among seven neighbors and each subsequent step uniform among the six that avoid immediate reversal. Fix a sufficiently large absolute constant $C$ and let $T=\lceil C\log N\rceil$ and $r=\lceil\log N\rceil$. We prove that with probability tending to one,
$$
 \max_{x,y}\sum_{j=g}^T B_j(x,y)=O(\log N/N). \tag{1}
$$

Fix $x,y$. Conditional on the graph, take $r$ independent walks from $x$, each with length independently uniform on the integers $g,\ldots,T$. Expose them one at a time, marking $x,y$ at the outset and each vertex as it is visited. At every stage the graph law given the exact history, including any prefix, is uniform conditional on containing the exposed edges. Indeed the probability of the observed choices is constant on that class. Let $K=rT+2=O(\log^2 N)$. A collision is a step along an edge not yet exposed that leads to an already marked vertex. Its conditional probability is at most $14K/N$. Thus the probability of at least $2r$ collisions throughout is at most
$$
 \binom{rT}{2r}(14K/N)^{2r}=o(N^{-r}). \tag{2}
$$
One may condition on the chosen lengths for this bound. In the estimates for the next walk we condition only on past walks and leave the next length random.

### Paths entirely in the previously exposed subgraph

Let $J$ be the graph formed by the previous walks. Assume fewer than $2r$ collisions have occurred. Unless $J$ has no edges, its nonisolated part is connected, has cycle rank less than $2r$, and has at most $r+1$ vertices of degree one. Indeed each new edge increasing cycle rank is a collision, and an internal visit on a nonbacktracking walk requires two different incident edges. In particular
$$
 \sum_z(\deg_J(z)-2)_+=O(r).
$$
The endpoints of nonbacktracking walks of length $a$ in $J$ from any fixed vertex form a set of size $O(r)$, each reached in a unique way. Their paths form a rooted tree up to depth $a$ since two different paths of length at most $a$ to the same vertex would give a cycle of length at most $2a=g$. The leaf count of this tree is at most two plus the displayed degree excess. The assertion also holds for an isolated starting vertex.

Let $A$ be the adjacency matrix of $J$ on the marked vertices. For large $N$,
$$
 \|A\|\le K^{1/g}\,2\sqrt6\le 11/2.
$$
To see this, take the trace of $A^g$. Every closed walk of length $g$ reduces to the empty walk by canceling immediate reversals, by the girth condition. Thus it lifts closed to the tree of nonbacktracking paths in $F$ from its starting vertex. On that tree the weight $6^{-d/2}$ at distance $d$ has neighbor sum at most $2\sqrt6$ times itself, including at the root. Iteration bounds the number of returns at time $g$ by $(2\sqrt6)^g$. The trace bound follows because $g$ is even.

For a walk of length $g+\ell$ in $J$ from $x$ to $y$, both end segments of length $a$ are determined by their inner endpoints. Those endpoints lie in sets of size $O(r)$ as above. The number of choices of the intervening walk is therefore at most $O(r)\|A\|^\ell$, by applying Cauchy–Schwarz to their two indicator vectors. Summing the probabilities over lengths gives at most
$$
 \sum_{\ell=0}^{T-g}\frac{O(r)(11/2)^\ell}{7\cdot6^{g+\ell-1}}=O(r/N).
$$
Averaging over lengths, the probability of reaching $y$ entirely in $J$ is $O(1/N)$.

### Paths using at least one fresh edge

For this estimate fix the length $j\le T$. For $1\le t\le j$ let $J_t$ be all edges exposed immediately **before** step $t$, including those of the current prefix. Consider a successful walk whose last first traversal of an edge occurs at step $t$, from $z$ to $w$ along $e$. Its remaining $\ell=j-t$ steps use only $J_t$ and possibly $e$ again. The vertex $w$ was marked before step $t$. Otherwise it has no old incident edge, cannot reverse immediately and is different from $y$.

First suppose the suffix avoids $e$. For each $w$ let $c_{t,\ell}(w)$ be the number of nonbacktracking walks of length $\ell$ from $y$ to $w$ inside $J_t$, counting the empty walk when appropriate. Given the prefix, the probability of the specified type of success with step $t$ the last first traversal is at most
$$
 \frac{14}{N}\,6^{-\ell}
 \sum_w c_{t,\ell}(w)(7-\deg_{J_t}(w)). \tag{3}
$$
Indeed the edge $zw$ must be new and present. Its probability is at most $14/N$ and zero if $w$ is saturated. Given that step, each reversed suffix has probability $6^{-\ell}$. We have discarded the probability cost of choosing $w$ on step $t$.

The factor after $14/N$ in (3) is seven times the probability that a separate nonbacktracking walk from $y$ first leaves the edge set of $J_t$ at step $\ell+1$. This holds also for $\ell=0$, by the first-step denominator seven. For any realization of the forward walk and graph, use **one** reverse walk in that graph for all $t$. Its first exit times from the increasing edge sets $J_t$ are nondecreasing in $t$, while $j-t+1$ is strictly decreasing. These exit events are disjoint. The probabilities just computed depend only on the exposed edges and the fixed degree, so we can sum their bounds along the realized prefixes and then take expectations. The total contribution is at most $98/N$.

If the suffix uses $e$ again, then before its first reuse the walk must reach $w$ again or reach $z$ by a different route. Starting from $w$, this requires at least $g$ steps by girth and nonbacktracking. Given the graph and the traversal of $e$, at any such time the probability of being at one of $w,z$ is at most $2\cdot6^{-a}$, by conditioning just before the last $a$ steps and using path uniqueness there. Combining this with the collision bound at step $t$ and summing over $t$ and possible return times gives at most $28T^2 K6^{-a}/N=o(1/N)$. This proves the fresh-edge estimate uniformly in the length and the earlier walks.

### The moment bound

Let $U=(T-g+1)^{-1}\sum_{j=g}^TB_j(x,y)$. By conditional independence, $\mathbb E[U^r]$ is the probability that every walk ends at $y$. Discard histories with at least $2r$ collisions at cost (2). With fewer than $2r$ collisions so far the conditional probability of success at the next walk is at most $C_1/N$ for an absolute constant $C_1$. Iterating with the collision restriction and adding (2) gives
$$
 \mathbb E[U^r]\le(C_1/N)^r+o(N^{-r}).
$$
Markov's inequality at $e^4(C_1+1)/N$ and a union bound over the $N^2$ pairs yield (1).

## Returning to ordinary walk

Choose a graph with expansion and (1). As in [LOGGIRTH](LOGGIRTH.md), for the lazy walk $P=(I+A_F/7)/2$, the operator norm of $P^t-\Pi$ is at most $\rho^t$ with $\rho=1-1/19600$ and $\Pi$ the uniform projection. Truncating its centered Green function at $T$ costs $O(1/N)$ per entry by choosing $C$ sufficiently large.

Lift the lazy walk from $x$ to the infinite $7$-regular tree. Conditional on radius $j$ the projected endpoint law is $B_j(x,\cdot)$. The expected total number of visits to any radius $j\ge1$ is at most $14/5$. At each visit the chance to step outward and never return to that radius is $(6/14)(1-1/6)=5/14$. Consequently the entire contribution of radii at least $g$ up to time $T$ is at most $(14/5)\sum_{j=g}^T B_j(x,y)=O(\log N/N)$, by (1).

For $x=y$ and for adjacent $x,y$, smaller radii contribute only the tree root and the specified tree neighbor, respectively. Their infinite lazy visit counts are $12/5$ and $2/5$ and their time tails after $T$ cost $O(1/N)$ as in [LOGGIRTH](LOGGIRTH.md). Centering costs $O(\log N/N)$ per entry. Using nonnegativity of the uncentered terms for other pairs and the identity $J(x,y)=N(Z_{yy}-Z_{xy})/2$, the ordinary hitting times on $F$ satisfy
$$
 J(x,y)\le6N/5+O(\log N),\qquad
 J(x,y)=N+O(\log N)\quad(x\sim y).
$$
The [exact subdivision formulas](SUBDIVISION.md) now give the desired upper bound. Conversely, for any graph meeting that bound we eventually have $\varphi<21N+1$. Substitution in [the finite cycle inequality](FINITE.md) gives $\varphi\,6^{-h}=O(\log N)$ for every kernel cycle of length $h$. Since $\varphi$ has order $N$, this proves the stated girth bound.
