# A 0.636 guarantee with three suggestions per vertex

[Question and model](README.md) · [Local certificate](verify.py) · [Lean lemmas](../../lean/SuggestedMatching.lean)

**Theorem.** Let $H$ be a maximum-cardinality 3-matching of the expanded type graph, chosen to minimize $\sum_v d_H(v)^2$ among all such maxima. Break any remaining ties before the first draw. With $m$ independent uniform draws on $m\ge1$ labels, accepting every feasible arrival of a label in $H$ and no other arrival gives

$$\mathbb E[\mathrm{ALG}]\ \ge\ 0.636\,\mathbb E[\mathrm{OPT}].$$

The optimization uses each label at most once. Both the online output and the realized optimum are ordinary unweighted matchings.

## 1. Choosing the suggestion

Here is a reduction to [maximum-weight ordinary matching in general graphs](https://web.eecs.umich.edu/~pettie/matching/Galil-Micali-Gabow-EVlogV-Matching.pdf#page=1). Give every vertex three slots. For each labeled edge make two incidence vertices, one per endpoint, joined by an edge of weight $2M$. Connect each incidence vertex to slot $j\in\{1,2,3\}$ of its endpoint with weight $M+Q-(2j-1)$, where $Q=9|V|+1$ and $M=2Q$.

In an optimum, each pair of incidence vertices is matched internally or uses two slots. If it used at most one slot and had no internal edge, replacing that choice by the internal edge would strictly improve the weight. A selected label is a pair using two slots. For a fixed choice of these labels the best $d$ slots at a vertex add $dQ-d^2$ above the baseline from the $M$ terms. The total is

$$2Mm+2Q|H|-\sum_v d_H(v)^2.$$

Every 3-matching has such a representation. Since the sum of squares is at most $9|V|$, the priorities are exactly the ones stated in the theorem. The graph and weights have polynomial size in the expanded input.

**Why the choice matters.** Take two labels $ca$, one $cb$, one $ab$ and four private leaf edges at $c$. The four triangle labels are a maximum 3-matching since only $ab$ avoids $c$. Their squared degrees sum to 22. The edge $ab$ and three leaf edges also give four labels, with squared degrees summing to 14. Suggesting only the triangle earns one if any triangle label arrives. Offline can use a leaf edge and $ab$ whenever present. Hence for the triangle choice the ratio is at most

$$\frac{1-2^{-8}}{1-2^{-8}+1-(7/8)^8}=\frac{1114112}{1848273}<0.603.$$

Taking many disjoint copies with the same choice gives limiting upper bound $(1-e^{-4})/(2-e^{-4}-e^{-1})$, still below 0.636. Thus the failure of arbitrary tie-breaking persists for growing matching numbers.

## 2. Alternating walks and the realized optimum

All degrees in this proof refer to $H$. Call a label outside $H$ extra. Start $T$ with every vertex of degree at most one. From $T$ follow extra labels into $U$, then from $U$ follow suggested labels back into $T$. Repeat to closure. Let $R$ contain all remaining vertices.

Every vertex in $T$ has degree less than three, and every vertex in $U$ has degree three. Indeed, no extra edge joins two unsaturated vertices, since it could be added. If a saturated vertex is ever reached at an even step, take a shortest such alternating walk. Its earlier even vertices are unsaturated and all odd vertices are saturated. There is no repeated vertex at the same parity, since the intervening steps could be deleted. The last vertex can have appeared earlier at odd parity. The labels are still distinct. Extra labels have distinct unsaturated starts, the earlier suggested labels have distinct unsaturated ends, and the final suggested label joins two saturated vertices.

Exchange suggested and extra labels along this walk. Each intermediate visit cancels, even at a repeated final vertex. Cardinality is unchanged, the starting degree $a\le1$ rises by one and the ending degree falls from three to two. The change in squared-degree sum is $2a-4<0$, a contradiction. This also proves $T$ and $U$ disjoint.

Use the same letter for a class and its count when summing. Classify the vertices of positive suggested degree as follows, counting parallel labels separately.

| Class | Set | Degree | Possible neighbors in $H$ |
|---|---|---|---|
| $A$ | $R$ | 2 | $A,B,D,E$ |
| $B$ | $R$ | 3 | $A,B,D,E$ |
| $C$ | $U$ | 3 | $D,F,G$ |
| $D$ | $T$ | 2 | one $C$ and one of $A,B,D,E$ |
| $E$ | $T$ | 1 | $A,B,D,E$ |
| $F$ | $T$ | 1 | $C$ |
| $G$ | $T$ | 2 | two $C$ incidences |

Every degree-two vertex of $T$ was reached along a suggested edge from $U$. Every suggested edge from $U$ ends in $T$, and every extra edge from $T$ ends in $U$. These facts give the table, including the possibility that both incidences of a $G$ vertex go to the same $C$ vertex.

Let $p_m=1-(1-1/m)^m$ and let $t$ count triangle components of $H$ with three $A$ vertices. In any realized matching, remove edges touching $U$, charging at most $2C$ endpoints. In the residual matching count at most $A+B$ endpoints in $R$. Among vertices of $T$, including the isolates, only $D$ and $E$ can now contribute. Each needs its one label avoiding $U$ to have arrived.

A triangle counted in $t$ loses at least one of its three $R$ endpoints in this residual count unless some vertex is matched outside the triangle. Such an edge must be extra, and its other endpoint must be saturated. Since edges touching $U$ were removed, that endpoint is in $B$. A single $B$ vertex can help only one triangle. Taking expectations therefore gives

$$2\,\mathbb E[\mathrm{OPT}]\ \le\ A+B+2C+p_m(D+E)-\max(0,t-B). \tag{1}$$

## 3. Sufficient events for acceptance

Put $c=0.318$ and $\delta=0.00379$. We will show

$$\mathbb E[\mathrm{ALG}]\ \ge\ c[A+B+2C+p_m(D+E)]+\delta(B+C-t). \tag{2}$$

Indeed, these two estimates imply the theorem because $\delta(B+C-t)+c\max(0,t-B)\ge0$.

For $m\ge12$ use independent unit-rate Poisson processes through time one on the labels. This gives a lower bound on the expected greedy reward by the comparison of [Feng, Li and Wu, Lemma 3.2](https://arxiv.org/pdf/2612.40856v1#page=6). For a fixed suggestion the expected increment on the next draw is the expected number of currently feasible suggested labels divided by $m$. That number never increases along a history. Hence the expected reward is concave in the draw count, and a Poisson count of mean $m$ can only reduce the expectation by Jensen's inequality. For the right side of (2) use $p_m\le p_{12}$. This follows from monotonicity of $(1-1/m)^m$. For $m<12$ use the fixed horizon directly.

Remove two exceptional kinds of whole components of $H$. A triangle of three $A$ vertices gives at least $1-e^{-3}\ge3c-\delta$. A triangle with classes $A,B,B$ and two labels on the $BB$ pair gives at least $1-e^{-4}\ge3c+2\delta$. These estimates also hold at fixed horizon since $(1-j/m)^m\le e^{-j}$ for $j\le m$. Each such component uses its entire degree at each of its vertices. No local contribution from it will be counted again.

For a suggested label $e$, let $N(e)$ consist of all suggested labels meeting it, including $e$. Put $k=|N(e)|$. If $e$ is first in $N(e)$ and arrives by the horizon then it is taken. This gives credit

$$P(k)=(1-e^{-k})/k\quad\text{or, at fixed horizon,}\quad P_m(k)=[1-(1-k/m)^m]/k.$$

There is another way to get $e$. Choose a suggested label $f$ meeting $e$ at just one endpoint $v$ and a suggested label $d$ meeting the other endpoint of $f$ and disjoint from $e$. Require all of the following first appearances by the horizon.

1. The first label in $N(e)\cup N(d)$ is $d$.
2. The first label in $N(e)$ is $f$.
3. The first label in $N(e)\setminus\{f\}$ is $e$.

Then $d$ is taken and blocks $f$. The only neighbor of $e$ to precede it is $f$, so $e$ is taken too. For a given $e$, these events exclude the first credit and are pairwise disjoint. Indeed $f$ is unique, and two different blockers for that $f$ meet at the same endpoint and cannot each be first in their respective neighborhoods.

Write $\ell=1+|N(d)\setminus N(e)|$. An upper bound on $\ell$ gives a lower bound on event probability. In the Poisson calculation transform each independent exponential first time $s$ to the uniform clock $1-e^{-s}$, with cutoff $p=1-e^{-1}$. The bonus for this choice is

$$L(k,\ell)=\int_0^p(1-x)^{k-2}\int_0^x\int_0^y(1-z)^{\ell-2}\,dz\,dy\,dx.$$

The clocks of $d,f,e$ are $z,y,x$. Besides these three, the $k-2$ labels in $N(e)$ must follow $e$ and the $\ell-2$ other labels in $N(d)\setminus N(e)$ must follow $d$.

At fixed horizon let $u=\min(m,k+\ell-1)$ bound the union size. Start masses $(a,b,s,r)=(1,0,0,0)$ in the states waiting for $d$, waiting for $f$, waiting for $e$, and done. Iterate $m$ times with simultaneous updates

$$(a,b,s,r)\gets\frac1m\big((m-u)a,\ (m-k)b+a,\ (m-k+1)s+b,\ mr+s\big).$$

Use $r$ as the bonus. The number of harmless labels in the first stage is at least $m-u$, and the next two stages have exactly $m-k$ and $m-k+1$ harmless labels. One label moves the process forward at each stage. Missing probability mass corresponds to failed histories or to the conservative upper bound on $u$.

## 4. Splitting the credits

Give each bonus to the endpoint $v$ common to $e$ and $f$. Split each first credit equally for equal endpoint classes. For distinct classes the alphabetically earlier class gets the following quantity per label, in units of $1/10000$. The digit in a column heading is the multiplicity of that pair of vertices. The other endpoint gets the rest of the first credit.

| AB1 | AB2 | AD1 | AE1 | BD1 | BE1 | CD1 | CF1 | CG1 | CG2 | DE1 |
|---|---|---|---|---|---|---|---|---|---|---|
| 1498 | 1591 | 1427 | 1591 | 889 | 1074 | 1994 | 2693 | 1983 | 3046 | 1069 |

We need only the suggested edges at a root $v$ and information about its at most three distinct neighbors $w_i$. Let $d_i$ be their degrees, $a_i$ their multiplicities from $v$, and $h_{ij}=h_{ji}$ the multiplicities between them. Set $h_{ii}=0$. For a target $e$ from $v$ to $w_i$, we have $k=d_H(v)+d_i-a_i$. A label $f$ from $v$ to $w_j$ with $j\ne i$ has two kinds of possible blockers.

* A blocker from $w_j$ to a vertex outside the star contributes to $a_i a_j(d_j-a_j-\sum_r h_{jr})$ ordered triples in total for this $i,j$. The number of labels meeting it is at most $d_j+3-1$. The $a_j+h_{ij}$ labels from $w_j$ to $v$ or $w_i$ already belong to $N(e)$. Thus we can use $\ell\le d_j+3-a_j-h_{ij}$.
* A blocker from $w_j$ to a third neighbor $w_r$ contributes to $a_i a_j h_{jr}$ ordered triples for this $i,j,r$. Its neighborhood has size $d_j+d_r-h_{jr}$. The overlap with $N(e)$ consists of exactly the four groups from $w_j,w_r$ to $v,w_i$. Consequently $\ell=1+d_j+d_r-h_{jr}-a_j-a_r-h_{ij}-h_{ir}$.

[The verifier](verify.py) enumerates the positive root degree, the possible neighbor classes in sorted order with repetitions, every positive multiplicity vector summing to the root degree, and all inter-neighbor multiplicities that fit those degrees. It enforces the class table on the listed incidences, including at most one $C$ and at most one non-$C$ incidence for a partial $D$ vertex. These are necessary conditions. Including stars that may fail to extend to a whole graph does no harm. At fixed horizon the number of labels incident to any listed neighbor is $\sum_i d_i-\sum_{i<j}h_{ij}$. The verifier skips a star if this exceeds $m$. In the two exceptional components the $A$ roots are omitted. The two $B$ roots of the second exception also pass the test, but their credits are discarded when applying its whole-component estimate.

For each ordinary root, the total credit is at least the corresponding entry below, with $\widehat p=p_{12}$ for the Poisson calculation and $\widehat p=p_m$ otherwise.

| $A$ | $B$ | $C$ | $D$ | $E$ | $F$ | $G$ |
|---|---|---|---|---|---|---|
| $c$ | $c+\delta$ | $2c+\delta$ | $c\widehat p$ | $c\widehat p$ | $0$ | $0$ |

The calculation uses exact rational arithmetic. For the integral, the alternating series for $e^{-1}$ gives $p>0.63212055$. The integrand is nonnegative. Use this rational lower cutoff in both Poisson formulas and expand both binomials. The term indexed by $i,j$ in the integral then has the factor $p_0^{i+j+3}/[(j+1)(j+2)(i+j+3)]$ at the lower cutoff $p_0$.

There are 110 ordinary rows in the Poisson computation, representing 93 distinct stars up to permutations within equal classes. Their minimum slack exceeds $0.000116$. At horizons 1 through 11 the corresponding row counts are $1,5,16,37,65,90,104,109,110,110,110$ and the minimum slack is at least $1/5000$. The exceptional triangles were checked separately in §3. Summing all required credits and including each exceptional component once proves (2). This completes the proof.
