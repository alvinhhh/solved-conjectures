# The optimal overlap cutoff for testing power counts

For a permutation pattern $\pi$ of length $K$, let $0<m<K$ be an admissible overlap.
In other words, the first and last $m$ letters have the same relative
order. Write $r=K-m$. Let $N(j)$ count permutations of length
$K+(j-1)r$ in which windows starting at $1,1+r,\ldots,1+(j-1)r$
all have the prescribed pattern. Other occurrences are allowed.

Define a test at $J\ge2$ to mean that for **every** $K>m$ and every such
pattern, the implication
$$
 N(J)=N(2)^{J-1}\quad\Longrightarrow\quad
 N(j)=N(2)^{j-1}\quad\text{for every }j\ge1
$$
holds. The base $k=N(2)$ is part of the test. It is positive, as the
merging argument below shows. This is equivalent to using the two
conditions $N(2)=k$ and $N(J)=k^{J-1}$ for arbitrary positive integers $k$.
For example, at overlap two the pattern $13524$ has $N(2)=6$ and
$N(3)=81$. The square at three alone would give the wrong base.

The [earlier power test](https://github.com/palvimaki/permutation-power-classes/blob/frontier-lean-v1.0.0/paper.tex#L120-L136)
gives $J=\max(3,m+1)$ and [asks for the best overlap-dependent bound](https://github.com/palvimaki/permutation-power-classes/blob/frontier-lean-v1.0.0/paper.tex#L252-L261).

**Theorem.** A test at $J$ works if and only if $J\ge J(m)$, where
$$
J(m)=
\begin{cases}
4 & m=8,9,\\
5 & m=12,\\
\max(3,\lceil m/3\rceil)&\text{otherwise}.
\end{cases}
$$

## 1. A shortest walk detects the first failure

We use the two-window restriction argument of the
[power-sequence paper](https://github.com/palvimaki/permutation-power-classes/blob/frontier-lean-v1.0.0/paper.tex)
and the transport of occupied gaps in
[He, §§2–3](https://doi.org/10.5281/zenodo.24668488).
We give the argument to fix which walks count and how they correspond to actual windows.

Each window is a chain of positions in ascending rank.
Admissibility says that two adjacent windows agree on their intersection. A new window meets
the union of all preceding windows exactly in its intersection with its
immediate predecessor. Total orders agreeing on a common subset can be
merged by interleaving the lists between successive common elements, including the two end gaps.
Thus the chains define a poset, and $N(j)$ counts its linear extensions.
A linear extension of any consecutive substack extends to the whole stack by
adding windows at either end.

For $j\ge2$, restriction of a linear extension to the $j-1$ adjacent pairs of windows
maps onto all $N(2)^{j-1}$ choices, since successive two-window orders
agree on their common window and can be merged. This map is injective
exactly when every incomparable pair occurs in the union of two adjacent
windows. Indeed, two different extensions reverse some incomparable pair. If every such
pair is covered, this reversal changes at least one restriction.
Conversely, any incomparable pair can be made adjacent by first taking the
union of its strict lower sets, then the two elements in either order, and
finally the remaining elements. Swapping an uncovered pair preserves all
two-window restrictions.

Each position belongs to a consecutive interval of windows. Thus a failure
of injectivity is witnessed in a consecutive substack of at least three
windows by an incomparable pair $x,y$, one occurring only in the first
window and one only in the last. To get this substack, begin at the last
window containing the earlier position and end at the first containing
the later one. Conversely, such a pair in a substack remains incomparable
in the full stack by extendibility and cannot share a two-window union.
In particular, failure persists at all larger lengths.

Write $P=\{p_1<\cdots<p_m\}$ and $Q=\{q_1<\cdots<q_m\}$
for the prefix and suffix ranks. Use $p_0=q_0=0$ and
$p_{m+1}=q_{m+1}=K+1$. A cut after the first $z$ ranks contains
exactly $i$ prefix ranks if $z\in I_P(i)=[p_i,p_{i+1}-1]$,
and similarly for $Q$. All intervals here are integer intervals. Put
$$
 A=\{i:q_{i+1}>q_i+1\},\qquad B=\{i:p_{i+1}>p_i+1\}.
$$
On $0,\ldots,m$, draw an arc $i\to h$ if
$I_P(i)\cap I_Q(h)\ne\varnothing$.

**Gap test.** The first $j$ with $N(j)>N(2)^{j-1}$ is $t+2$,
where $t$ is the shortest **positive** walk length from $A$ to $B$.
If no such walk exists the sequence is a power sequence.

Indeed, in a substack with $t$ intermediate windows, an adjacent
incomparable pair as above in a linear extension gives a cut just before
the pair. The numbers of shared positions before the cut on the successive
seams form the walk. Conversely, choose a witnessing cut for each arc
in its intermediate window. In the first window cut immediately before
any rank strictly between the two suffix ranks indexed by the initial
gap, and similarly in the last window using the final prefix gap.
The chosen initial segments agree on adjacent intersections, hence on
all intersections. Their union is a down-set, after which the two chosen
positions are both available since they occur only in the end windows.
They are incomparable, proving the test.

## 2. A bound from the physical positions

Let $f$ move a rank forward by one window stride. More precisely, if
$u$ is a zero-based position in the pattern with $0\le u<m$, set
$f(\pi_u)=\pi_{u+r}$. Admissibility says that $f$ is the increasing
bijection $p_i\mapsto q_i$ between the prefix and suffix ranks. It has
no fixed point since the two positions are distinct. We will need the
actual distance $r$ between these positions.

Suppose the shortest positive walk has length $t\ge2$. We prove that
$$
 m\ge3t+4\qquad\text{or}\qquad m\ge4t.
$$

Write our shortest positive walk as $a=g_0,g_1,\dots,g_t=c$.
Internal vertices are neither starting nor terminal vertices, since the
remaining walk or the preceding walk would be shorter. Thus the two
cut intervals at each internal vertex are singletons. At vertex $0$ this
would force $p_1=q_1=1$, and at $m$ it would force $p_m=q_m=K$.
Both would give fixed points of $f$. Hence all internal vertices lie
strictly between $0$ and $m$, and the two singletons there are distinct. The two interval partitions are ordered, so
if successive source vertices strictly decrease, their destinations
weakly decrease, and likewise for increase. There are no repeated
consecutive vertices, since removing a loop leaves a shorter positive
walk. The walk is therefore strictly monotone. Replacing every rank $x$ by
$K+1-x$ replaces a cut $z$ by $K-z$ and a gap $i$ by $m-i$. This
preserves all walk lengths, so we can assume the walk is decreasing.
Among the shortest decreasing walks choose one with largest first cut.

Let $z_i$ witness step $i$ from $g_{i-1}$ to $g_i$, for
$1\le i\le t$. For $1\le i<t$,
$$
 q_{g_i}=z_i,\quad p_{g_i}=z_{i+1},\qquad
 f(z_{i+1})=z_i,\quad f(z_{i+1}+1)=z_i+1.                 \tag{1}
$$
In particular $z_1>\cdots>z_t$. A list of $h$ successive
$f$-arrows spans $hr$ physical positions, so
$$
                         m\ge(h-1)r+1.                     \tag{2}
$$
Indeed the total displacement is $hr\le K-1=m+r-1$.

### Endpoint constraints

There are no one-step walks from a start to a terminal. Consequently
$$
       p_{a+1}\le q_a,\qquad q_c\ge p_{c+1}.                \tag{3}
$$
Indeed $p_a\le z_1=q_{g_1}<q_a$. If $p_{a+1}>q_a$,
then $a$ is also terminal and $q_a$ witnesses $a\to a$.
Similarly $q_{c+1}>z_t=p_{g_{t-1}}\ge p_{c+1}$.
If $q_c<p_{c+1}$, then $c$ is also a start and $p_{c+1}-1$
witnesses $c\to c$. In particular $1\le c<a<m$.
The extra prefix gap at $c$ and extra suffix gap at $a$ imply
$$
 p_i\ge i+1\quad(c<i),\qquad q_i\le i+r-1\quad(i\le a).
$$
Thus $c+2\le p_{c+1}\le q_c\le c+r-1$, giving $r\ge3$.

### A unit drop between cuts

If $z_i=z_{i+1}+1$ anywhere, (1) gives $f(z_{i+1})=z_{i+1}+1$.
This propagates to $f(z_j)=z_j+1$ for all $1\le j\le t$.
Indeed this identity at $j+1$ implies it at $j$ by (1), and the
reverse implication follows by injectivity of $f$ in (1).
In particular $p_a=z_1$ and $q_a=z_1+1$, since $z_1$ is a
prefix rank in $I_P(a)$. By (3), $p_{a+1}=z_1+1$, a genuine rank.
Also $q_{c+1}=z_t+1$, since it is the first suffix rank above $z_t$,
and $p_{c+1}=z_t$. By (3), $q_c=z_t$.
Thus the arrows are
$$
 p_c\longmapsto z_t\longmapsto \cdots\longmapsto z_1
 \longmapsto z_1+1\longmapsto q_{a+1}.
$$
These $t+2$ arrows give $m\ge(t+1)r+1\ge3t+4$ by (2).

### A unit drop at an endpoint of the walk

Now all consecutive cut drops are at least two. Thus consecutive
internal walk vertices differ by at least two by the singleton property
of their suffix intervals.

If $a=g_1+1$, then $p_a=z_2+1,\ q_a=z_1+1$ by (1) and
$p_{a+1}=z_1+1$ by (3). Also $q_a-p_a=z_1-z_2\ge2$, so
$a+r-1\ge q_a\ge p_a+2\ge a+3$, giving $r\ge4$.
We claim $q_{c+1}=z_t+1$. Otherwise $q_{c+1}>z_t+1$,
and the $t-1$ cuts
$$
                  z_2+1,\ z_3+1,\ldots,z_t+1
$$
are a shorter walk from $a$ to $c$. Its first prefix count is
$a$ because $p_a=z_2+1$. Each intermediate seam has count
$g_i+1$, since $q_{g_i+1}=z_i+1,\ p_{g_i+1}=z_{i+1}+1$ for
$2\le i<t$. Its final suffix count is $c$ by assumption. This also
works when $t=2$. The claim supplies the lower arrow of the chain
$$
 p_{c+1}\longmapsto z_t+1\longmapsto\cdots\longmapsto z_1+1
 \longmapsto q_{a+1}.
$$
With $t+1$ arrows, (2) gives $m\ge tr+1\ge4t+1$.

For the other endpoint suppose $g_{t-1}=c+1$. Then
$p_{c+1}=z_t,\ q_{c+1}=z_{t-1}$ and $q_c=z_t$ by (3).
Now $q_{c+1}-p_{c+1}\ge2$ gives $r\ge4$ in the same way.
If $p_a<z_1$, the cuts $z_1-1,\ldots,z_{t-1}-1$ give a
shorter walk from $a$ to $c$, with internal counts $g_i-1$
for $1\le i<t-1$. Indeed $q_{g_i}=z_i,\ p_{g_i}=z_{i+1}$,
and the last cut is $q_{c+1}-1$.
Therefore $p_a=z_1$, and the chain runs from $p_c$ through
$z_t,\ldots,z_1$ to $q_a$. Again $m\ge4t+1$.

### All walk drops at least two

Here $a-c\ge2t$. We need $c\ge t$ and $m-a\ge t$.

First, some chain has at least $t$ arrows. If $z_1+1$ is a prefix rank
or $z_t+1$ a suffix rank, the upper chain in (1) extends at one end.
Otherwise increase each cut by one. The initial prefix count and final
suffix count are unchanged, and all internal seam counts increase by
one. This is another decreasing shortest walk with a larger first cut,
a contradiction. Thus $m\ge(t-1)r+1$ by (2).

Choose any rank $X$ strictly between $q_a$ and $q_{a+1}$.
It is absent from the suffix, so its zero-based physical position
is less than $r$. At least $t-1$ forward shifts are possible since
$K\ge tr+1$. As $X>q_a\ge p_{a+1}$, the first arrow has index
strictly above $a+1$ and ends above $q_{a+1}>X$. Subsequent
arrows continue to increase by strict monotonicity. These $t-1$
distinct arrow indices in $a+2,\ldots,m$ give $m-a\ge t$.

Similarly a rank $Y$ strictly between $p_c$ and $p_{c+1}$
is absent from the prefix, so its position is at least $m$.
It admits at least $t-1$ backward shifts. Since $Y<p_{c+1}\le q_c$,
the first inverse arrow has index below $c$ and lands below $p_c<Y$.
Continuing gives $t-1$ distinct indices in $1,\ldots,c-1$,
hence $c\ge t$. Summing yields $m\ge4t$.

### Consequence

If $m\ge3t+4$, then $t+2\le\lceil m/3\rceil$. If $m\ge4t$
the same holds for $t\ge4$. For $t=2$ the only remaining overlaps
are 8 and 9, and for $t=3$ only 12. A first walk with $t=1$ gives failure at three.
Thus any departure from the power sequence occurs by $J(m)$ and
persists thereafter. This proves sufficiency for every $J\ge J(m)$.

## 3. Examples attaining every bound

For $1\le m\le7$ take the pattern
$$
  (2,3,\ldots,m+1,\ 1,\ m+2,\ldots,2m+1).
$$
The two overlapping parts are increasing. Both omit 1, so $0\in A\cap B$
and the empty cut gives a one-step walk. The first failure is at three.

For the three exceptional overlaps, use the following patterns, in
position order. The last column gives the actual counts through the
first failure.

| $m$ | Pattern | Counts |
|---:|:---|:---|
| 8 | 2, 4, 6, 1, 11, 5, 7, 9, 3, 13, 8, 10, 12 | 1, 4, 16, 80 |
| 9 | 5, 1, 3, 10, 7, 2, 6, 12, 9, 4, 8, 13, 11 | 1, 2, 4, 12 |
| 12 | 3, 5, 1, 10, 14, 6, 7, 2, 13, 16, 8, 9, 4, 15, 17, 11, 12 | 1, 3, 9, 27, 108 |

One can check admissibility by sorting the first $m$ and last $m$ positions by
their entries and comparing the lists of relative positions. To check the
walk lengths directly, start with $R_0=A$. To obtain $R_{h+1}$ enumerate
$z=0,\ldots,K$. Whenever $|P\cap[1,z]|\in R_h$, include $|Q\cap[1,z]|$.
These are all the cuts. The first positive $h$ with $R_h\cap B\ne\varnothing$
is the last step displayed in each row.

| $m$ | $A$ | $B$ | $R_1$ | $R_2$ | $R_3$ |
|---:|:---|:---|:---|:---|:---|
| 8 | 0,1,2,6 | 2,6,7,8 | 0,1,3,4 | 0,1,2 | |
| 9 | 0,1,2,6 | 3,6,8,9 | 0,1,4,5 | 0,2,3 | |
| 12 | 0,1,2,6,9 | 3,9,11,12 | 0,1,4,6,7,8 | 0,2,4,5,6 | 0,1,2,3,4 |

The counts can also be computed directly by [choosing successive minima](verify.py)
in the union of the window orders. Only the walk lengths are needed here.

For all remaining $m$, let $t=\lceil m/3\rceil-2\ge2$, so
$3t+4\le m\le3t+6$. Take $K=m+3$ and set $a=t+3$ if $m=3t+6$,
or $a=t+2$ otherwise. Form three lists
$$
\begin{aligned}
 X&=(1,\ldots,a-1,\ a+1),\\
 Y&=(a,\ a+2,\ldots,a+t+2,\ a+t+4),\\
 Z&=(a+t+3,\ a+t+5,\ldots,K).
\end{aligned}
$$
Their lengths in the order $Y,Z,X$ are $t+3,m-a-t,a$. They are
nonincreasing in that order and differ by at most one. Read the lists
round-robin in order $Y,Z,X$, skipping exhausted lists. All the ranks
from $1$ through $K$ occur exactly once. Moving three places forward
takes each nonfinal entry to the next entry of its list. The nonfinal
entries in increasing order are the nonfinal parts of $X,Y,Z$ in that
order. Their successors are the same lists with the first entries removed,
again in increasing order. This proves admissibility.

When all three lengths equal $L=t+3$, this is the earlier three-track
family of [Li](https://github.com/VictorLiwentao/math/blob/633514a89a9a77b262f9207021eb0757c4806d97/packing-cutoff/packing-cutoff.tex)
with $w=L,d=L-2$, also used in the
[tagged paper](https://github.com/palvimaki/permutation-power-classes/blob/frontier-lean-v1.0.0/paper.tex#L206-L261).
We cycle each triple from $X,Y,Z$ to $Y,Z,X$.
For the other residues the displayed lists shorten one or two tracks
and adjust the boundary ranks.

The ranks missing from the suffix are the three starting ranks, and
those missing from the prefix are the terminal ranks. Thus
$A=\{0,a-2,a+t\}$ and $B=\{a,a+t+2,m\}$.
For $i<a$ the only prefix cut is $i$ and the destination never
exceeds $i$. For $a<i\le a+t$ the only prefix cut is $i+1$,
which has exactly $i-1$ suffix ranks. Thus the only way from $A$
to $B$ is to start at $a+t$ and descend one step at a time until
first reaching $a$. The first failure is exactly at $t+2=J(m)$.
At every overlap our example therefore passes all tests $2\le J<J(m)$
without being a power sequence. This proves necessity.
