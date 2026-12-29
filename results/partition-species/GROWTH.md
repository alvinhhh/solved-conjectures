# Asymptotic number of natural classes in the partition monoid

Let $a_n$ count isomorphism classes under simultaneous relabelling of the $n$ indices. Put $r=W(2n)$, $x=e^r=2n/r$, and let $B_j$ be the Bell numbers. Write $O_*(n^{-c})$ for $O(n^{-c}(1+\log n)^C)$ for some absolute $C$, which may change from line to line.

**Theorem.** Under the identification in [§3](PROOF.md),
$$
a_n=\frac{B_{2n}}{n!}\exp(-r^2/8-r)
\left(1+r e^{-r/2}+O_*(n^{-1})\right).
$$
In particular the correction displayed inside the parentheses dominates the remainder. It comes from a singleton block attached to a marked endpoint whose incidence degree on that side is one.

The argument draws on the incidence enumerations of
[Cameron, Prellberg and Stark](https://doi.org/10.37236/1111),
their [Bell-number estimates for 2-covers and line graphs](https://arxiv.org/abs/0707.0664)
and [Klazar's partition model for set systems](https://doi.org/10.37236/1908).
The present action identifies the two vertex sets and permutes them
simultaneously. Empty copies are allowed, and normality constrains how
they can occur. At the typical vertex count $x$, the edge density
$n/x=(\log x)/2$ lies at the boundary of the corresponding undirected
asymmetry estimate in [Wright's Theorem 1](https://doi.org/10.1007/BF02392023).
We estimate the nonidentity terms for the directed problem explicitly.

## Graph conventions

Use one vertex for each whole block and one arrow $u\to v$ for each index, naming its upper and lower blocks. Loops are allowed and count twice toward total degree. Vertices have positive total degree. In the bipartite incidence graph split each vertex into a row and a column, discarding empty copies. Both copies are marked exactly when both exist. Connectedness is tested in this split graph. A vertex incident to the chosen edge set is exposed if marked or incident also to an edge outside the set. A connected set of at least two edges is bad if there is at most one exposed vertex on each side. Normal means no bad set.

Normal graphs have no repeated cells. Conversely a directed simple graph (loops allowed) with no isolated vertices recovers the diagram up to index permutation by assigning arbitrary labels to its arrows. We count unlabelled directed graphs satisfying normality.

A singleton means a vertex of total degree one. Its incident edge must be isolated in the split graph. Otherwise that edge and another at the same opposite endpoint form a bad pair. Delete every arrow joining two singletons. Each is a separate directed component, with a unique isomorphism type. If $b_n$ counts the resulting allowed classes with no singleton–singleton arrow, then $a_n=\sum_{j=0}^n b_j$. The deletion and its inverse do not affect any other connected edge set or mark.

## A uniform occupancy estimate

Use the central range $|m-x|\le\sqrt n\log n$ and put
$$
\lambda=2n/m,\qquad \alpha=m e^{-\lambda},\qquad F_m=\exp(-\alpha(1+\lambda)).
$$
Uniformly here $\alpha=1+O_*(n^{-1/2})$, $\lambda=r+O_*(n^{-1/2})$, and $F_m\sim e^{-1-r}$.

Choose $N=n+O(\log n)$ distinct cells uniformly in an $A\times B$ rectangle, where
$L=\max(|A-m|,|B-m|,|s-m|)\le 2n^{1/3}$. Test $s$ labels with
distinct rows and distinct columns in the rectangle, each label having
both copies. A test fails for total degree zero or one, counting a loop
twice. We will show that the probability of no failures is
$F_m(1+O_*((1+L+|N-n|)/n))$. In particular for $L=O(\log n)$ we have
$$
\Pr(\text{no failures})=F_m(1+O_*(n^{-1})),\qquad
\Pr(\text{at most one failure})=O((1+\log n)F_m).
\tag{1}
$$
The shifts by $O(\log n)$ can have any fixed implicit constant.

**Proof.** Write $M=AB$, $D=A+B$ and $(u)_k=u(u-1)\cdots(u-k+1)$. The $k$th unsigned inclusion–exclusion term for failed tests sums over $k=i+l+2h$, where $i$ are empty, $l$ have their unique edge to a label outside these $k$ (possibly another of the original $s$), and $h$ directed edges join pairs among the remaining $2h$. With $d=l+h$, $H=kD-k^2$, the summand is
$$
\frac{(s)_k(D-2k)^l}{i!l!h!}
\frac{\binom{M-H}{N-d}}{\binom M N}.
$$
Here the pairs are oriented and unordered as a family. All $l$ independent choices give distinct cells.

Set $u=s e^{-ND/M}$, $v=uND/M$, $w=u^2 N/M$. Divide the summand by $u^i v^l w^h/(i!l!h!)$. The logarithm of the ratio is
$$
\log\frac{(s)_k}{s^k}+l\log(1-2k/D)+\log\frac{(N)_d}{N^d}
+\sum_{t=0}^{N-d-1}\log(1-(H+t)/M)
-\sum_{t=0}^{N-1}\log(1-t/M)+NkD/M.
$$
Uniformly up to $k\le 30\log n+3$, Taylor expansion through degree three in each small argument has error $O_*(n^{-3})$ even after summing $O(n)$ terms. The result is a bounded-degree polynomial $P(i,l,h)$ with all coefficients $O_*(n^{-1})$. Indeed the two long sums at first order together with the last term give
$$
\frac{Nk^2+dH+\sum_{t=N-d}^{N-1}t}{M}.
$$
For higher powers $j=2,3$, power sums are polynomials and the coefficient bound is $O_*(n^{1-j})$ since $H$ has coefficients $O(m)$ and $M\asymp m^2$. The short sums satisfy the same required bound directly. Hence the ratio is $1+P+P^2/2+O_*(n^{-3})$.

Apply the two Bonferroni bounds at consecutive integers near $30\log n$. The absolute contribution of the uniform error is $O_*(n^{-3})e^{u+v+w}=O_*(n^{-2})$. For the polynomial part we can extend both signed sums to infinity with absolute error $O(n^{-10})$. Indeed multiplying by $e^k$ gives at most a fixed polynomial in $1+\log n$ times $\exp(e(u+v)+e^2w)$ by the exponential series and its derivatives, and the tail gains $e^{-30\log n+O(1)}$. The full signed sum is
$$
e^{-u-v+w}(1+O_*(n^{-1})),
$$
since monomials in $i,l,h$ act by Euler derivatives in $u,v,w$, multiplying the exponential by fixed polynomials. For clarity, the absolute error from the ratio expansions divided by the leading signed sum is at most
$
 O_*(n^{-3})\exp(2(u+v))=O_*(n^{-1}).
$
Indeed $ND/M=N/A+N/B$ differs from $\lambda$ by
$O_*((L+|N-n|)/n)$, and $s/m-1$ has that bound as well.
Thus $u+v=\alpha(1+\lambda)+O_*((L+|N-n|)/n)=1+r+o(1)$
and $w=O_*(n^{-1})$. This proves the claimed uniform estimate and the first part of (1). For the second, for any specified failing label expose its row and column (zero or one occupied cell), then exclude that label and the possible other endpoint from testing. The rest is a uniform rectangle to which the first bound applies. The sum of the individual failure probabilities is $O(1+\log n)$ by the $k=1$ term. This proves (1).

Throughout the following counts, prescribing $d=O(\log n)$ occupied cells and all others empty in the union of $a$ rows and $b$ columns ($a+b=O(\log n)$) of an $m$-square has probability
$$
\frac{\binom{(m-a)(m-b)}{n-d}}{\binom{m^2}n}
=(n/m^2)^d\exp(-(a+b)\lambda/2)(1+O_*(n^{-1})).
\tag{2}
$$
This follows by the same falling-factorial expansion with $H=m(a+b)-ab$. The conditional law on the remaining rectangle is uniform. Excluding every label touched by deleted rows, columns or occupied cells leaves $m-O(\log n)$ valid tests whose degrees have not changed.

## The identity contribution at fixed central size

Choose $n$ cells of the $m$-square uniformly. The probability $p_m$ of a normal graph with no isolate or singleton–singleton arrow is
$$
p_m=F_m\left(1+2n e^{-3\lambda/2}+O_*(n^{-1})\right).
\tag{3}
$$

First impose only positive degrees, no singleton–singleton arrow and isolation of every singleton edge in the split graph.

* With no singletons the probability is $F_m(1+O_*(n^{-1}))$ by (1).
* With exactly one singleton there are $2m(m-1)$ choices of its directed edge. For $j\to k$ with $j$ the singleton, the prescribed row $j$ and columns $j,k$ cost $(n/m^2)e^{-3\lambda/2}(1+O_*(n^{-1}))$ by (2). In the remaining rectangle, all labels except $j,k$ must pass, and row $k$ must be nonempty. The conditional probability of passing the tests is $F_m(1+O_*(n^{-1}))$. The portion with row $k$ empty is $O(F_m e^{-\lambda/2})$ by applying (2) with one extra row and (1) on that rectangle. Column singletons work identically. This yields $F_m(2n e^{-3\lambda/2}+O_*(n^{-1}))$.
* For exactly $t=2,3$ singletons, specify those $t$ arrows in at most $(2m^2)^t$ ways. The singleton labels supply $2t$ rows and columns altogether, the nonsingleton ends another $t$ distinct copies. A repeated copy would violate split isolation. Apply (2) and then (1) outside the chosen labels to bound the probability by $O(F_m(2n e^{-3\lambda/2})^t)$. For at least four singletons witness any four and omit the residual tests. This costs $O_* (n^{-2})$, sufficient since $F_m\asymp e^{-r}$.

It remains to bound non-normality among the first two cases. In a bad set there is an unexposed vertex, since a simple graph with at most one vertex per side has at most one edge. It is unmarked, all its edges lie in the set, and it has degree at least two because singleton edges are isolated. At most one neighbor is exposed. Hence there are adjacent unexposed vertices, a row $p$ and column $q$. Necessarily $p\ne q$ since both are unmarked. Each has at most one marked neighbor.

The probability of any row or column degree above $L=100\lceil\log n\rceil$ is at most $2m\binom mL(n/m^2)^L=O(n^{-10})$. For row $p$ of degree $d$ and column $q$ of degree $h$, both in $[2,L]$, choose their neighbors. Column $p$ and row $q$ are empty. Of the $d-1$ other neighbors of $p$, choose $d-2$ whose rows are empty. Of the $h-1$ other neighbors of $q$, choose $h-2$ whose columns are empty. Incompatible choices contribute nothing. The extra empty rows differ from $q$ by selection and from $p$ because column $p$ is empty. Similarly the extra empty columns differ from $p,q$. Thus all specified copies are distinct, even when a row and a column have the same label. We have prescribed $d+h-1$ occupied cells and the rest empty in $d+h$ row and column copies altogether. There are at most $dh\,m^{d+h}$ choices. By (2) and (1) with at most one failure allowed among the untouched labels, the probability summed over degrees is bounded by a constant times
$$
(1+\log n)F_m\sum_{d,h=2}^{L}
dh\, m(n/m)^{d+h-1} e^{-(d+h)\lambda/2}
=F_m O_*(n^{-1}).
$$
The ratio parameter $(n/m)e^{-\lambda/2}$ tends to zero and the $d=h=2$ term suffices for the order bound. This proves (3).

## Burnside contributions from moved vertices

For $b_n$ the number of vertices is at most $2n$. Group permutations by the numbers $f$ of fixed and $k$ of moved vertices, so $m=f+k$. After division by $m!$ their total weight for each $(f,k)$ is at most $1/f!$. The $f^2$ cells with both ends fixed are unrestricted for an upper bound. Every other occupied cell belongs to a full orbit of length at least two. Write $E$ for the number of occupied cells in those orbits. Since all moved vertices are incident, $E\ge k/2$.

Put $g=\max(f,\lceil x/4\rceil)$, $z=n/(g^2-n)$, which is positive for large $n$ and $O_*(n^{-1})$. Relative to $\binom{g^2}n$, the number of ways to choose the fixed cells is bounded by
$$
\binom{f^2}{n-E}/\binom{g^2}n\le z^E.
$$
There are at most $2mk$ nonfixed cells. For any positive integer $j$, summing over all selections of nonfixed orbits of total size at least $j$ gives
$$
\sum_{E\ge j} z^E
\ \le\ (z\sqrt{2m})^j
\prod_{\mathcal O}(1+(2m)^{-|\mathcal O|/2})
\ \le\ (z\sqrt{2m})^j e^k,
$$
where the sum is over selections, with multiplicity, and the product is over nonfixed orbits. Here $z\sqrt{2m}<1$. Put $\rho=2\sqrt n\,z=O_*(n^{-1/2})$, which dominates $z\sqrt{2m}$ for every $k$ at fixed $f$.
Taking $j=\max(4,\lceil k/2\rceil)$ bounds the combined $E\ge4$ contribution after extracting $\binom{g^2}n/f!$ by
$
 \rho^4\sum_{k=2}^{8}e^k+2\sum_{j\ge5}(e^2\rho)^j=O_*(n^{-2}).
$

For $E=2$ there is only one orbit. If it crosses between fixed and moved vertices, the two moved endpoints are singletons sharing one fixed row or column, contradicting isolation of singleton edges. Otherwise $k\le4$ and the orbit lies entirely on moved vertices, with $O(1)$ choices. For $E=3$ there is one orbit of length three and $k\le6$. It has $O(m)$ choices as at least one endpoint moves and $k$ is bounded. Thus the two cases together cost $O(z^2+m z^3)=O_*(n^{-2})$. There is no $E=1$ case.

Consequently for each $f$ the nonidentity contribution summed over $k$ is at most
$$
\frac{1}{f!}\binom{g^2}n O_*(n^{-2}).
\tag{4}
$$
The identity has the same upper bound with the error factor omitted, and for central $f=m$ its exact value is $\binom{m^2}n p_m/m!$.

## Summing over the number of blocks

Let $D_m=m^{2n}/m!$ and $S=\sum_{m\ge 1}D_m=e B_{2n}$ by counting functions by their nonempty fibers. Use the probability weights $D_m/S$ of [Stam's urn model](https://doi.org/10.1016/0097-3165(83)90009-2). The noncentral mass is $O(\exp(-c\log^4 n))$ for some absolute $c>0$, also if the central endpoints are shifted by one. Indeed for $x/2\le t\le 2x$ the function $h(t)=2n\log t-t\log t+t$ has $h'(x)=0$ and $-h''(t)\ge c_0 r^2/n$. On integers in this range $\log D_m=h(m)+O(\log n)$ by Stirling, so comparison with the nearest integer to $x$ gives this bound. Farther out the successive ratios $(1+1/m)^{2n}/(m+1)$ decrease, giving geometric tails since they are $>2$ at $x/2$ and $<1/2$ at $2x$ up to rounding. For $f<\lceil x/4\rceil$ the enlargement in (4) still contributes negligibly. Summing $1/f!$ costs at most $e$ and
$$
\log(\lceil x/4\rceil^{2n}/S)
\le -2n(\log 4-1)+o(n).
$$
These bounds are negligible even relative to $\exp(-r^2/8-r)/n$.

For central $m$,
$$
\binom{m^2}n=\frac{m^{2n}}{n!}\exp(-\lambda^2/8)(1+O_*(n^{-1}))
$$
by expanding the falling factorial. In (4) the central variable is $f$, regardless of the total $m=f+k$. The binomial coefficient then retains the factor $\exp(-r^2/8)(1+o(1))$. The relative cost of (4) is $O_*(n^{-2})e^r=O_*(n^{-1})$.

To retain the correction in (3), we need the mean variation of the exponent
$$
Q_m=-\lambda^2/8-\alpha(1+\lambda),\qquad Q_x=-r^2/8-1-r.
$$
On the central range let $\delta=(m-x)/x=O_*(n^{-1/2})$. Then
$$
D_{m+1}/D_m=\exp(\lambda-\log m+O_*(n^{-1}))
=1-(r+1)\delta+O_*(n^{-1}).
$$
Its conditional expectation on that range is $1+O(\exp(-c'\log^4 n))$ by shifting the sum by one. Hence the conditional mean of $\delta$ is $O_*(n^{-1})$. Taylor expansion using $\lambda=r/(1+\delta)$ and $\alpha=(1+\delta)\exp(r-\lambda)$ gives
$$
e^{Q_m-Q_x}=1+c_r\delta+O_*(n^{-1})
$$
with $c_r$ polynomially bounded in $r$. Also $2n e^{-3\lambda/2}=r e^{-r/2}+O_*(n^{-1})$ uniformly. Averaging (3) therefore gives
$$
b_n=\frac{S}{n!}e^{Q_x}
\left(1+r e^{-r/2}+O_*(n^{-1})\right).
$$

Finally $B_{2n-2}/B_{2n}=\mathbb E[m^{-2}]=O(x^{-2})$ for $n>1$ by the same concentration estimate. Since $W(2n)-W(2n-2)=O(1/n)$, the displayed asymptotic gives $b_{n-1}/b_n=O((\log n)^2/n)$. From any sufficiently large fixed index onward these ratios are below $1/2$, so $\sum_{j<n}b_j=O(b_{n-1})$. Restoring the deleted components proves the claim.

The error term leaves open the individual coefficients at order
$n^{-1}$ multiplied by powers of $\log n$.
