# A polylogarithmic error and the girth of minimizing kernels

We strengthen the [boundary theorem](BOUNDARY.md). As there, $\varphi_*(n,m)$ minimizes the largest directed mean hitting time over connected simple graphs of order $n$ and size $m$. A kernel is obtained by suppressing degree-two vertices. All logs without subscripts are natural.

**Theorem.** For every sufficiently large even $N$, put $n=8N$, $m=21N/2$. Then
$$
 \frac{104}{5}N-O(\log N)
 \ \le\ \varphi_*(n,m)
 \ \le\ \frac{104}{5}N+O((\log N)^4).
$$
Every minimizer is a three-edge subdivision of a simple $7$-regular kernel of girth at least
$$
 \log_6 N-4\log_6\log N-O(1).
$$
The same girth bound holds for any sequence at these orders and sizes with $\varphi(G)\le(104/5)N+O((\log N)^4)$.

The lower bound and the subdivision structure follow from BOUNDARY. For the upper bound we work directly in the uniform model with a girth constraint. The argument below uses elementary edge switchings, in the spirit of the short-cycle counts of [McKay, Wormald and Wysocka](https://users.monash.edu/~nwormald/papers/girth.pdf) and the expander constructions of [Paredes](https://arxiv.org/abs/2002.07211). We prove the estimates we need, including expansion after imposing the constraint.

## A uniform model at the prescribed order

Put
$$
 g=2\left\lfloor\tfrac12\log_6(N/\log N)\right\rfloor.
$$
Thus $g$ is even and $N/(36\log N)<6^g\le N/\log N$. We take $F$ uniformly among labeled simple $7$-regular graphs on $N$ vertices with girth greater than $g$. All balls of radius $g$ contain $O(6^g)=o(N)$ vertices, just by counting walks without immediate reversals.

Here is the switching used throughout. Take two oriented edges $(u,v),(x,y)$ with the distance between their endpoint sets greater than $g$, delete both and add $ux,vy$. For a graph of girth greater than $g$ this preserves simplicity, degrees and the girth constraint. A new short cycle using just one added edge would give a short old path between the endpoint sets. One using both would either give such a path or would use alternate old paths from $u$ to $v$ and from $x$ to $y$, each of length at least $g$.

The class is nonempty. Start with any simple $7$-regular graph, for instance the circulant with offsets $\pm1,\pm2,\pm3,N/2$. If its shortest cycle has length $h\le g$, switch one edge of that cycle with a distant edge, which exists since only $o(N)$ edges meet the forbidden balls. The same argument shows that every newly made cycle has length greater than $h$, since in the alternate-path case it has length at least $2(h-1)+2=2h$. The vector counting cycles of lengths $3,\ldots,g$ decreases lexicographically, so this finite procedure terminates.

## Edge expansion

With probability tending to one, every set of $s\le N/2$ vertices has at least $s/10$ edges to its complement. For $1\le s\le g$ this follows from the induced forest. For a fixed larger set let $p_r$ denote the probability its cut has size $r$. Switch an oriented edge inside the set with a distant oriented edge inside the complement. When $r+2\le3s$, there are at least
$$
 (7s-r)(7(N-s)-r)(1-o(1))
$$
choices, uniformly, since $7(N-s)-r\ge4(N-s)$ and the first edge excludes only $O(6^g)$ choices. A reverse operation is specified by two ordered crossing edges oriented out of the set, giving at most $(r+2)(r+1)$ choices. Thus
$$
 p_r \le (1+o(1))
 \left(\frac{r+2}{7s-r}\right)^2\frac{s}{N-s}\ p_{r+2}.
$$
This uses $7(N-s)-r\ge(7s-r)(N-s)/s$.

Starting from any $r\le s/10$, iterate up to the last index of the same parity at most $3s$. For steps ending at or below $1.5s$ the squared ratio, including the $1+o(1)$, is at most $1/12$ for large $N$. For subsequent steps it is at most $3/5$. Each group contains at least $2s/3$ steps since $s>g\to\infty$. Therefore the probability of any bad set of size $s$ is at most
$$
 (7s+1)\binom Ns (1/20)^{2s/3}\left(\frac{s}{N-s}\right)^{4s/3}
 \ \le\ (7s+1)\left(\frac{2e}{20^{2/3}}\right)^s.
$$
The sum over $s>g$ tends to zero.

## Few walks to any prescribed endpoint

Let $B_j(x,y)$ be the probability that a walk starting at $x$ ends at $y$ after $j$ steps when the first neighbor is uniform and subsequent choices are uniform excluding the immediately preceding vertex. We prove that with probability tending to one
$$
 \max_{x,y,\ j\ge g}B_j(x,y)=O((\log N)^3/N). \tag{1}
$$

First condition the uniform graph on containing a specified set $J$ of at most $O((\log N)^2)$ edges, with positive conditioning probability. Any prescribed edge $uv\notin J$ is present with conditional probability at most $14/N$. Indeed in graphs containing $uv$ fix its orientation, then switch it with a distant oriented edge outside $J$. There are at least $7N/2$ choices. In reverse, the two neighbors of $u,v$ to be detached determine the inverse operation, with at most $7^2$ choices. This comparison takes place entirely within the conditioned class.

Fix $x,y$ and sample $r=\lceil\log N\rceil$ conditionally independent walks given $F$, all of length $g$ from $x$. After observing the exact paths of any initial walks, together with a prefix of the next one, the conditional graph law is uniform subject to containing their traversed edges. Indeed each feasible path prefix has the same probability in every graph containing it, by regularity. Write $J$ for these exposed edges and include $x,y$ among the marked vertices along with all endpoints of $J$. There are at most $K=rg+2$ marked vertices, since all walks start at $x$.

Condition on the paths of the previous walks only. If the next walk uses only edges exposed by those walks and ends at $y$, there are at most $K$ possible such paths. Its midpoint must be marked, and between any fixed endpoints there is at most one walk without immediate reversals of length $g/2$. Indeed such a walk must be simple, and two different paths would give a cycle of length at most $g$. Each entire prescribed walk has probability $1/(7\cdot6^{g-1})$.

If the next walk ends at $y$ and uses a new edge, then at some step it uses a previously unexposed edge to a vertex marked *before* that step, updating the marks as the walk proceeds. Otherwise the last new edge would enter an unmarked vertex, where no old edge was available and immediate reversal was forbidden. It could not end there either, since $y$ was marked from the start. At each step the probability of such a newly exposed edge to a marked vertex is at most $14K/N$ by the conditional estimate and a union bound. In total the conditional probability of success for the next walk is at most
$$
 D_N=\frac{K}{7\cdot6^{g-1}}+\frac{14gK}N=O((\log N)^3/N).
$$
Iterating this estimate on the histories gives $\mathbb E[B_g(x,y)^r]\le D_N^r$. Hence $\Pr[B_g(x,y)>e^4D_N]\le e^{-4r}\le N^{-4}$. Take a union bound over $N^2$ ordered pairs. At any longer length condition on the prefix ending $g$ steps from the end. Excluding its last incoming edge from the first step of the remaining walk increases any endpoint probability by at most a factor $7/6$. This proves (1).

## Green functions

Select one graph satisfying both conclusions at each sufficiently large even order. The expansion bound implies connectivity. For the lazy transition matrix $P=(I+A/7)/2$, all eigenvalues besides the first are in $[0,\rho]$ for an absolute $\rho<1$. To see this directly, every nonnegative $u$ supported on at most half the vertices satisfies
$$
 \sum_{ab\in E}|u_a^2-u_b^2|\ge \tfrac1{10}\sum_a u_a^2
$$
by integrating cuts of the superlevel sets of $u^2$. Since $\sum_{ab\in E}(u_a+u_b)^2\le14\sum_a u_a^2$, Cauchy–Schwarz gives $\sum_{ab\in E}(u_a-u_b)^2\ge\sum_a u_a^2/1400$. For a mean-zero vector subtract a median and apply this to the positive and negative parts. Their squared energies sum to at most the original energy, and their squared norms sum to at least the original squared norm. Since $I-P$ is the graph Laplacian divided by 14, one can take $\rho=1-1/19600$.

Write $\Pi_{xy}=1/N$ and $Z=\sum_{t\ge0}(P^t-\Pi)$. Truncating at $T=\lceil C\log N\rceil$ for a sufficiently large absolute $C$ costs $O(1/N)$ per entry by the spectral estimate. The mean hitting times $J$ for the ordinary walk on $F$ are
$$
 J(x,y)=\frac N2(Z_{yy}-Z_{xy})
$$
by the first-step equations.

Lift a lazy walk from $x$ to the infinite $7$-regular tree rooted at a lift of $x$. Concretely the vertices of the tree are paths from $x$ with no immediate reversal, allowing revisiting vertices. The tree steps append an edge or remove the last one. Projection to the last vertex gives the graph walk. Conditional on tree distance $j$, the tree endpoint is uniform on that sphere by symmetry, so the probability of projecting to $y$ is $B_j(x,y)$, with $B_0(x,y)=\mathbf1_{x=y}$. Distances $j\ge g$ thus contribute at most $O((\log N)^3/N)$ at any time by (1). At smaller distances, when $x=y$ only the root contributes, and for $x\sim y$ only the specified neighbor contributes, by the girth constraint. The tree probabilities of these events have tails bounded by $\sum_{t>T}\rho^t$: for each fixed $t$ they equal the finite probabilities for all sufficiently large $N$, so are bounded by $\rho^t$ by passage to the limit. Their full sums are $12/5$ and $2/5$, twice the ordinary tree values computed in [SUBDIVISION](SUBDIVISION.md), since each visit is held a geometric mean of two steps.

The centering costs $O(T/N)$. For all other pairs the first $T+1$ uncentered summands are nonnegative. We obtain, uniformly,
$$
 Z_{yy}=\frac{12}5+O((\log N)^4/N),\quad
 Z_{xy}=\frac25+O((\log N)^4/N)\ (x\sim y),\quad
 Z_{xy}\ge-O(\log N/N).
$$
Thus $J(x,y)\le6N/5+O((\log N)^4)$ for all pairs and $J(u,v)=N+O((\log N)^4)$ for neighbors. The exact elimination formulas in SUBDIVISION give the claimed upper bound after subdivision.

## Why every minimizer has logarithmic girth

Consider a sequence satisfying the stated upper bound. By BOUNDARY we can use a $7$-regular kernel and three-edge subdivisions for large $N$. Let a kernel cycle have length $h$ and choose an internal target $y$ on the corresponding $3h$-cycle. Put $\varphi=\varphi(G)$ and $f(i)=\varphi-H(i,y)$. Use the limiting $q$ and $r=1-q$ of [ESCAPE](ESCAPE.md). On oriented edges put
$$
 D(i,j)=f(i)-r_{ij}f(j).
$$
By (2) and (3) of ESCAPE with $M$ replaced by $\varphi$ in the potential and $t=\lceil8\log(2m+1)\rceil$, we have $D(i,j)\ge-O(\log N)$ uniformly. Retaining the errors in the first-step equations gives, for $i\ne y$,
$$
 D(i,j)=r_{ij}\left(\sum_{w\sim i,\ w\ne j}D(w,i)-d_i\right).
$$
Along the cycle each step therefore transmits the previous value multiplied by $r_{ij}$, with additive loss $O(\log N)$. The total loss stays $O(\log N)$ because $r_{ij}\le7/8$. On the first edge out of $y$ we have $D(y,j)\ge\varphi/8$. Along a whole subdivided edge the product of the three factors is
$$
 \frac38\cdot\frac8{13}\cdot\frac{13}{18}=\frac16 .
$$
The product around the cycle omitting just the first factor is at least $6^{-h}$. The final incoming value is at least $\varphi\,6^{-h}/8-O(\log N)$. The other incoming value is at least $-O(\log N)$, while their sum is exactly $(105/104)\varphi-(2m-2)$ by the target identity. By the hypothesis this is at most $O((\log N)^4)$. Since $\varphi$ has order $N$, we get $6^{-h}=O((\log N)^4/N)$, as required.
