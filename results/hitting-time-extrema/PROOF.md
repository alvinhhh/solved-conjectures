# Two extremal problems for random walks

Fix the number of vertices $n$ and the number of edges $m$ of a connected simple graph. A walk chooses each next neighbor uniformly. For an ordered pair $(x,y)$, write $H(x,y)$ for its mean first visit time to $y$ from $x$, including time zero. Let $\varphi(G)$ be the largest of these means.

[Question 1.1](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2023.2182244#page=2), attributed by Zhu and Yang to Zhu and Zhang, asks which graphs maximize and minimize $\varphi$. The two parts of [Conjecture 5.5 in §6](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2023.2182244#page=8) propose formulas and equality cases at large orders. The results here determine the maximum at **every** order and size, and the minimum at **every fixed positive cycle rank** $k=m-n+1$ for sufficiently large $n$.

## Maximum

The [full upper proof](MAXIMUM.md) successively removes leaves from the far end of a path. On a path ending at a leaf, crossing the last edge in the outward direction costs $2m-1$ steps on average from its neighbor. After removing that leaf the analogous cost drops by two. The main difficulty is proving that a maximizing target must be a leaf as long as any of this path remains. An edge exchange shows that the neighbors of a maximizing target must already form a clique. A count in the last two distance layers then rules out degree at least two.

Write $m=\binom t2+r+\ell$ and $n=t+1+\ell$, with $1\le r<t$. Removing the $\ell$ edges of the path leaves a clique of order $t$ and a target $v$ joined to $r$ of its vertices. Denote the mean times to $v$ from a neighbor and a nonneighbor in the clique by $a$ and $b$. The first step gives
$$
t a=t+(r-1)a+(t-r)b,\qquad
(t-1)b=t-1+ra+(t-r-1)b.
$$
Thus $b-a=(t-1)/r$ and $b=1+(t^2-1)/r$. Adding the $\ell$ outward crossings contributes $\ell(2m-\ell)$. The equality proof characterizes the ordered pairs by **existence** of this representation, which allows both orientations of a path. On the complete graph every distinct pair gives $n-1$, with the single diagonal pair giving zero for $n=1$.

This also identifies the degree issue in [part (2)](https://www.tandfonline.com/doi/pdf/10.1080/09728600.2023.2182244#page=9). The edge count requires $r$ neighbors in the clique. The expression for the time requires $r+1$ in place of the degree symbol, which is the degree after attaching a nonempty path. Substituting the core degree in both places already fails for $t=4,r=2,\ell\ge4$. At $\ell=4$ the exact time is $177/2$ and the printed expression with that substitution gives $88$. The proposed extremal graph itself attains the corrected bound.

## Minimum

The [full lower proof](MINIMUM.md) starts with the same $2m-1$ crossing time. At positive cycle rank, some edge misses the neighbor of a chosen leaf. Starting at one of its endpoints costs at least two more steps. Equality forces all edges away from the center to be disjoint and all their endpoints to be adjacent to the center. It remains to force a leaf. With no leaf, the total degree excess over two is $2k-2$. At large orders this leaves a degree-two vertex between two degree-two neighbors. The first-step equations there contradict a worst time of at most $2m+1$.

This proves the minimum and all equality cases for $k\ge1$ and $n\ge\max(8k-7,5k+6)$. No single size threshold independent of $k$ works for the entire range of densities, as complete graphs show.

## The transition at higher density

The following steps extend the [fixed-rank result](../../lean/WalkAnswer.lean). The finite bounds in steps 2 and 6 are formalized. The asymptotic constructions and their consequences are written arguments.

1. A [recursion on directed edges](ESCAPE.md) bounds how close a graph without leaves can come to the matched star.
2. A [weight calculation](SHARP.md) proves that for $m\ge12\,000\,000$ and $k\ge1$, the same minimum and graph hold when $5n>16(k-1)$.
3. [Subdividing each edge of a regular graph into three](SUBDIVISION.md) shows why the strict inequality matters.
4. [At equality](BOUNDARY.md), the minimum for $(n,m)=(16b,21b)$ divided by $42b$ tends to $104/105$. Every sequence attaining this limit eventually consists of three-edge subdivisions of simple 7-regular graphs whose girths tend to infinity.
5. The [quantitative bound](LOGGIRTH.md) puts the minimum at $\frac{208}{5}b+O((\log b)^4)$. Every minimizing kernel has girth at least $\log_6 b-4\log_6\log b-O(1)$.
6. The [finite inequalities](FINITE.md) give an explicit lower bound and quantify the cost of a short cycle in the underlying regular graph. A [test on one graph](CERTIFICATE.md) bounds the minimum from above and controls all minimizers.
7. A [sharper counting argument](LOGERROR.md) reduces the error to $O(\log b)$ and improves the girth bound to $\log_6 b-\log_6\log b-O(1)$.

The [exact arithmetic checks](check_sharp.py) test the weight inequalities and subdivision formulas. The analytic arguments stand independently of these checks.

## Earlier results

* The [weighted theorem of Brightwell and Winkler, pp. 3–5](https://math.dartmouth.edu/~pw/papers/maxhit.pdf#page=3), already gives infinitely many fixed sizes. For a clique of order $t$ with $2\le t<n$ and $3t\ge 2n-2$, take their edge bonus $M=\max(0,3t-2n-1)$. It selects that clique order, possibly tied with a neighboring order of different size. Fixing the number of edges makes the bonus constant. We use their exchange and neighborhood arguments.
* [Fomin’s bound by the square of the number of edges](https://arxiv.org/pdf/1702.04026#page=1) includes the tree maximum. Zhu and Zhang treated [unicyclic](https://doi.org/10.1080/03081087.2019.1611732) and [bicyclic](https://doi.org/10.1007/s00373-021-02360-3) graphs. [Zhu and Yang’s Theorem 1.2](https://www.tandfonline.com/doi/full/10.1080/09728600.2023.2182244) treats $k=3$ for $n\ge15$, earlier than the uniform threshold above.
* Two studies of a **sum** of pairwise hitting times contain special cases of the core calculation. [Vecer, proof of Proposition 19, pp. 21–22](https://zenodo.org/records/24624237/files/The_Maximum_Hitting_Time_Index_of_Connected_Graphs__1_.pdf?download=1#page=21) gives $r=2$, including the extra two steps per later bridge. [Shiyuan and Shian, Part II, §2.1, p. 20](https://aixiv.online/pdf/2612.10772v1#page=20) give $r=t-1$.

A search of the papers, their citations, preprints and public problem catalogues through 29 December 2026 UTC found no earlier treatment covering the full upper range and all attaining pairs, or the stated general fixed-rank minimum. The question and conjecture were checked against the publisher’s indexed text. The proof uses the written definitions of the graphs.
