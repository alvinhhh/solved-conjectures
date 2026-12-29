# Fibres of natural conjugacy from partial Brauer to partition monoids

Write $M_n$ for the largest number of internal natural conjugacy classes
of $PB_n$ contained in one natural conjugacy class of $P_n$. All logarithms
are natural. Put $\phi=(1+\sqrt5)/2$, $a=\log\phi$, $b=\log4$. Then
$$
 \boxed{\displaystyle
 \log M_n=ab\,\frac{n}{\log n}
       +ab\,\frac{n\log\log n}{(\log n)^2}
       +O\!\left(\frac{n}{(\log n)^2}\right).}
$$
A discrete approximation below has error $O(n/(\log n)^3)$ in the
logarithm. The last section gives a one-variable estimate with relative
error $O(1/\log n)$ for $M_n$ itself.

## 1. Internal conjugacy and the map on classes

The distinction between the two monoids matters even in degree three.
We use the conventions of [Araújo et al., arXiv:2301.04252v3, pp. 36–38](https://arxiv.org/pdf/2301.04252v3#page=37).
The text immediately before Definition 5.12 claims equality of partial
Brauer conjugacy and the restriction of partition conjugacy. The example
below disproves that claim and the existence assertion of Theorem 5.13
as stated in this version. It leaves the uniqueness of its proposed
representatives intact. For the orbit clauses we always mean the indicated
submonoid. We make no assertion about the wording of the journal edition.

Products stack the left factor above the right. Write $u\sim v$ if
$ug=gv,\;vh=hu,\;hug=v,\;gvh=u$ for some $g,h$ in the monoid.
Equivalently $e=gh$ satisfies $eu=ue=u$ and $v=hug$. Indeed these
conditions give the four equations by substitution, and the equations
give the two stabilizations. Witnesses compose in forward and reverse
order respectively. Inclusion preserves witnesses.

Call a diagram reduced if each horizontal pair (hook) faces two
transversal ends, or one transversal end and one singleton. Call it
plain if only the first option occurs. Labels are common to the two rows.
We use the following facts, giving the local reductions for completeness.

**Internal reduction.** Every $PB_n$ class contains a unique simultaneous
relabeling orbit of reduced diagrams. For existence take $g,h$ vertical
off the displayed labels, with unspecified entries there singletons.

* For coincident upper and lower hooks $ij$, give $g$ the upper hook
  and $h$ the lower hook. For an upper hook facing two singletons give
  just $g$ the upper hook. In either case $gh$ reproduces both outer
  rows locally in the two stabilizations, and $hug$ isolates both labels.
  Reflect and interchange witnesses for the lower version.
* For an upper $ij$ and lower $jk$ with three different labels, give
  $g$ upper $ij$ and $k\to k'$, and $h$ lower $j'k'$ and $k\to i'$.
  Then $gh$ has those hooks and $k\to i'$. In $(gh)u$ the exposed $k$
  reaches the original upper $k$ via $i,j,k$, and in $u(gh)$ the
  original lower $i$ reaches the exposed lower $i'$ via $i,j,k$.
  The hooks are reproduced. In $hug$ both hooks disappear, the old
  upper $k$ and lower $i$ become the two entries at $k$, and $i,j$
  are isolated. This transports any incident strings or further hooks,
  including a string joining those entries to each other.

Hook count decreases and the terminal condition is precisely reduction.

For uniqueness, if $eu=ue=u$ with $u$ reduced and $e\in PB_n$, outer
hooks of $e$ must be hooks of $u$. An upper hook of $e$ would in $ue$
join two through strings of $u$ or terminate one at a singleton. Both
lose rank. Dually no lower hook is possible, so $e$ is a partial
bijection. If $u,v$ are reduced, apply this to $gh,hg$ respectively.
Persistence of outer hooks makes $g,h$ partial bijections too.
For $S$ the labels in nonsingleton blocks of $u$, $gh$ fixes $S$
pointwise. In $eu=u$ every upper through label is fixed individually. The upper
hooks are permuted as a family since distinct output hooks map to
distinct input hooks. Likewise $ue=u$ fixes the lower through labels
and permutes the lower hooks. Each hook contains a label fixed by the
opposite through condition. Disjointness then fixes its other endpoint. Thus $g$ is defined on
$S$ and $h$ inverts it on $g(S)$. The nonsingleton blocks of $hug$
are exactly those of $u$ relabeled by $g|_S$, which extends to a
permutation. Inverse permutations supply the converse.

**The obstruction at three labels.** Take $u$ with upper hook $\{1,2\}$,
string $\{3,1'\}$ and lower singletons $\{2'\},\{3'\}$. This is reduced.
In any internal conjugacy from $u$, the product $gh$ stabilizes $u$
on both sides. The preceding argument fixes $3$ and $1$ by the string
and then $2$ by the hook, so $gh=1$. In a finite monoid a right inverse
is also a left inverse, so $g,h$ are inverse units. Units here must
have three through strings, since rank cannot increase in a product.
Thus the entire internal class consists of relabelings. The upper and
lower ends of the string determine the relabeling, giving $3\cdot 2=6$
possibilities. No relabeling is plain. The reflected diagram gives a second missed class. The two are
distinct because relabeling preserves which row has a hook.
In degree at most two a hook facing just one through end is impossible,
as both positions in its own row are used. Thus degree three is minimal.

**Ambient erasure.** Suppose $u$ has upper hook $ij$, a bottom through
end at $i'$ and singleton $j'$. Take $g$ vertical elsewhere with one
block $\{i,j,i'\}$ and singleton $j'$, and $h$ the partial identity
omitting $j$. Then $gh=g$. In $gu$ the upper hook is reproduced and the
middle path stops at $j$. In $ug$ the lower through end passes unchanged
because the other input is a singleton. Thus $gu=ug=u$. Now $hug=hu$
splits the upper hook into singletons, leaving $j$ blank on both rows.
Reflection gives the other case. This witness uses a block of size
three. It explains exactly where the larger monoid enters.

**No further identifications.** If $u$ is plain and $e\in P_n$ stabilizes
it on both sides, every pair identified in an upper row block of $e$
is identified in the upper row of $eu=u$, and dually below. Such a pair
would be a hook of $u$ facing two through ends. In the other product
those two strings would be joined, which is impossible. Hence every
block of $e$ meets each row at most once. Applying this to $gh,hg$ for
two plain representatives forces the same condition on $g,h$ by outer
row persistence. They lie in $PB_n$, and internal uniqueness applies.

Consequently the image is indexed exactly by plain orbits. This argument
needs no classification of the other $P_n$ classes.

**Ordinary Brauer diagrams.** If all blocks have size two, perform
the three-label contraction above with the same hook on the two freed
positions in the lower row of $g$ and the upper row of $h$. The hook
closes in $gh$, and appears in both outer rows of $hug$. Thus we
replace two adjacent hooks by an aligned hook pair. Set this pair
aside. Repeating on the remaining labels eventually leaves only hooks
facing two through ends and the aligned pairs, exactly Definition 5.15.
Each operation leaves all previously set-aside columns untouched.
For uniqueness, view the two ordinary representatives in $PB_n$.
Replace their aligned pairs by blank columns there. The resulting
reduced forms are relabelings by internal uniqueness. The blank columns
are exactly the ones freed from aligned pairs. Permute them to identify
the pairings as well. Conversely any relabeling uses units in the ordinary
Brauer monoid. This proves the classification of Theorem 5.16 without
using the failed existence assertion for $PB_n$.

The [rank series](PORTS.md) counts both kinds of orbits.

## 2. Exact fibre formula

Make each transversal a vertex with two ports distinguished by row.
Two ports in a column pair opposite colours at cost one. A hook facing
two ports pairs equal colours at cost two. A free port faces a singleton
at cost one, or a hook at cost two whose second column has a singleton
on the port's row. The latter choice is a bit of value one. Reduction
forces that extra column to be private to this port. All other columns
are double singletons. Allocating disjoint columns for these instructions
and joining the ports of each transversal reconstructs the diagram up
to simultaneous relabeling. Thus ambient erasure forgets the bits and
adds one blank column per erased bit.

Connected components are paths and cycles, allowing an isolated vertex,
a loop and a double edge. Traversing a path from a free port, record the
entering colour at each vertex. Its exit has the opposite colour. For
$r$ letters and $s$ switches the plain cost is $k=r+1+s$. A reversal
reverses and complements the word and exchanges the two ends. These
are the only two traversals, including for one letter. In particular
one letter has **distinguishable** ends. A plain path is symmetric exactly
when its word equals its reversed complement. Cycles have no bits.

Let $F_0=0,F_1=1$ be the Fibonacci numbers. At cost $k\ge2$ the numbers
of asymmetric and symmetric unoriented path types are
$$
 A_k=F_{k-1}-\mathbf1_{2\mid k}F_{k/2-1},\qquad
 S_k=2\mathbf1_{2\mid k}F_{k/2-1},
$$
where the subtracted or doubled term is taken only for even $k$.
Indeed the oriented inventory is $2L(x)$ for $L=x^2/(1-x-x^2)$,
since each next step costs one or two. A fixed word has even length,
a forced central switch and arbitrary first half, so its cost is twice
the plain half-word cost. The fixed inventory is $2L(x^2)$.
Nonfixed words occur in pairs. In particular $A_k\asymp\phi^k$
and $S_k=O(\phi^{k/2})$.

For $m$ copies of one type, define
$$
 H_{q,m}(z)=[w^m]\frac{1}{(1-w)(1-wz)^{q-2}(1-wz^2)},
 \qquad q=4\ \text{(asymmetric)},\quad q=3\ \text{(symmetric)}.
$$
There are $q$ single-copy states of weights $0,1,\ldots,1,2$.
Isomorphic components may permute freely, and their own automorphisms
act independently. Hence the states on $m$ copies form a multiset.
In particular $H_{q,m}(1)=\binom{m+q-1}{q-1}$.

For an ambient image with path multiplicities $m_i$, plain costs $k_i$,
state counts $q_i$ and total cycle cost $c$, the fibre size is
$$
 \boxed{\displaystyle
 [z^{n-c-\sum_i k_i m_i}]\frac{\prod_i H_{q_i,m_i}(z)}{1-z}.}       \tag{1}
$$
Unused budget is padding with no choice of labels. Classes outside the
image have empty fibre. For an exact finite maximum set $c=0$ and
maximize (1) over the $A_k+S_k$ types for $2\le k\le n$, with
$\sum k_i m_i\le n$. Replacing cycles by blanks weakly increases the
count. The empty product gives one. Within each $(k,q)$ one may enumerate
integer partitions of the total multiplicity into at most the available
number of types. Taking a coefficientwise maximum before multiplying
would in general mix different ambient classes.

For example, at $n=3$ only one path can fit, and only the one-letter
path has room for a mark. Hence $M_3=3$. The two choices of a single
mark give the opposite-row obstructions, both mapping to the unmarked
class. At $n=4$ the two symmetric paths of cost four have words $01$
and $10$. Their ends can be exchanged within each path, but the two
paths cannot be identified by a row-preserving relabeling.

## 3. A discrete estimate and the two leading terms

Let $D(n)$ be the greatest number of **distinct asymmetric** path types
purchasable at prices $k+1$. For $C_j=\sum_{k\le j}(k+1)A_k$, choose
$K$ with $C_{K-1}\le n<C_K$. Then
$$
 D(n)=\sum_{k<K}A_k+\left\lfloor\frac{n-C_{K-1}}{K+1}\right\rfloor,
 \qquad
 \boxed{\displaystyle bD(n)-\log2\le\log M_n
                 \le bD(n)+O(n/K^3).}                            \tag{2}
$$
The greedy formula follows by equal value per type. For the lower bound
take those types once each. At least $D(n)$ spare columns remain, so
at least half the $4^{D(n)}$ assignments of the $2D(n)$ bits fit, by
complementation. Charging both bits in full would waste a column per
type at the scale of the next term.

For the upper bound define, for $t>0$,
$$
 f_{k,q,m}(t)=\log H_{q,m}(e^{-t})-tkm,\qquad
 G_n(t)=nt+\sum_i \max_{m\ge0} f_{k_i,q_i,m}(t).                   \tag{3}
$$
Here $i$ runs over all path types. The sum is locally finite, since
$H_{q,m}(e^{-t})\le q^m$ and $m=0$ gives zero. The polynomial growth
in $m$ at $z=1$ ensures a finite maximum. Weighting each feasible
assignment of total cost $s$ by $e^{t(n-s)}\ge1$ yields
$\log M_n\le G_n(t)$ without a padding factor.

Take $t=b/(K+1)$. Types with $k\le0.9(K+1)$ contribute at most
$O(\phi^{0.9K}\log K)$ in the sum. Indeed at a maximizing $m>0$,
$$
 e^{tk}\le \frac{H_{q,m}(e^{-t})}{H_{q,m-1}(e^{-t})}
          \le 1+\frac{q-1}{m},\qquad m\le\frac{3}{tk}.             \tag{4}
$$
For the upper ratio bound, write a state multiset by its occupancy
vector, mark one of the $m$ entries and delete it. From a vector of
size $m-1$ the sum of reinsertion factors is at most
$\sum_j(r_j+1)=m+q-1$ since each state weight is at most one.

For $k>0.9(K+1)$ symmetric types have zero maximum since $3<4^{0.9}$.
For $m\ge2$,
$$
 H_{4,m}(1)=\binom{m+3}{3}\le4(5/2)^{m-1}\le(\sqrt{10})^m,
 \qquad \sqrt{10}<4^{0.9}.
$$
Only asymmetric single copies can contribute there. Their maximum
including zero is
$$
 [2\log(1+e^{-t})-kt]_+
       =[b-(k+1)t]_+ +O(t^2).
$$
Both sides vanish for $k\ge K+1$. Summing the error costs
$O(\phi^K/K^2)$. Restoring the inexpensive levels in the linear sum
thus gives
$$
 G_n(t)=nt+\sum_{k<K}A_k(b-(k+1)t)
          +O(\phi^K/K^2)=bD(n)+O(1+\phi^K/K^2).
$$
As $n\asymp K\phi^K$, this proves (2). Moreover
$\sum_{k<K}(K-k)A_k=O(\phi^K)$ by geometric summation, whence
$$
 D(n)=n/(K+1)+O(n/K^2),\qquad
 K=(\log n-\log\log n)/a+O(1).
$$
Expansion proves the displayed asymptotic at the start. Formula (2)
retains the cost-level rounding effects that this expansion suppresses.

## 4. A relative estimate by minimizing a scalar function

The following refinement is optional for the logarithmic result. Let
$t$ minimize (3), put $X=b/t$ and $p=(1+e^t)^{-1}$. Then
$$
 \boxed{\displaystyle
 M_n=\frac{\exp G_n(t)}
 {(1-e^{-t})\sqrt{4\pi p(1-p)\,n/X}}
 \left(1+O(1/X)\right),\qquad
 X=\frac{\log n-\log\log n}{a}+O(1).}                              \tag{5}
$$
This minimization uses integer multiplicities inside each summand.
By (4) it is finite at every trial $t>0$, with only $k\le X$ needed.

**Choice at the minimum.** Each $f$ is convex as a log sum of
exponentials. The maximum in (3) is locally over finitely many choices,
by (4). For $n>0$ the function tends to infinity at both ends of
$(0,\infty)$, using even one type with arbitrarily many possible
multiplicities at the left end. A minimum exists. By (2) and its proof
$\min G_n=O(n/\log n)$, so $t\to0$.

For any finitely supported vector of multiplicities choose the state
multisets independently between types. Within type $i$ give each
multiset probability proportional to $e^{-t s_i}$, where $s_i$ is its
plain cost $k_i m_i$ plus its number of extra columns. Write $S=\sum s_i$.
The derivative of a fixed summand is $-\mathbb E s_i$.
The one-sided derivatives at the minimum therefore imply that the
smallest and largest total means among maximizing choices bracket $n$.
Change one tied type at a time from its least to its greatest mean.
Equation (4) bounds each jump by $(k+2)3/(tk)=O(X)$.
Some maximizing vector thus has $0\le n-\mathbb E S=O(X)$.

For every maximizing vector, types of cost $k\le0.9X$ contribute in
total $O(X\phi^{0.9X})$ to the mean and $O(X^2\phi^{0.9X})$ to the
variance, by independence and (4). Above this range only asymmetric
single copies can occur, by the previous estimates. All such types with
$k<2\log(1+e^{-t})/t=X-1+O(1/X)$ in this range occur, and none beyond
the threshold do. If $N$ is the number of these selected high-cost
types, $N\asymp\phi^X$ and
$\sum_{\rm selected}(X-k)=O(\phi^X)$ by geometric summation.
Their cost is a constant plus a binomial variable $B$ with parameters
$2N,p$. For the chosen vector this gives
$$
 n=XN+O(N),\qquad N=(n/X)(1+O(1/X)),\qquad n\asymp X\phi^X.
$$
The asserted expansion of $X$ follows.

**Lower estimate.** For a fixed vector put
$V=nt+\sum_i f_{k_i,q_i,m_i}(t)$. Its exact count with padding is
$$
 e^V\sum_{j\ge0}e^{-tj}\Pr(S=n-j).                                \tag{6}
$$
For the chosen maximizing vector $V=G_n(t)$. Write $S=B+Y$, with $Y$
independent of $B$ and including all deterministic costs. By the variance
bound and Chebyshev,
$\Pr(|Y-\mathbb EY|>\sqrt N/X)=O(X^4\phi^{-0.1X})$.
For $0\le j\le 2(\log X)/t$ on the complementary event,
$n-j-Y$ differs from $2Np$ by at most $2\sqrt N/X$ for large $X$.
Uniformly in this interval Stirling's formula gives
$$
 \Pr(B=n-j-Y\mid Y)=
 (4\pi Np(1-p))^{-1/2}(1+O(1/X)).
$$
Indeed $p$ stays bounded away from zero and one, and the quadratic
term in the log mass is $O(X^{-2})$. The indicated range of $j$ captures
a fraction $1-O(X^{-2})$ of the geometric sum. This proves the lower
side of (5).

**Uniform upper estimate.** Ignore vectors with $V<G_n(t)-\log n$,
whose counts are at most $e^{G_n(t)}/n$ by the exponential bound.
For every other vector the sum of the nonnegative deficits
$\max_m f_{k_i,q_i,m}(t)-f_{k_i,q_i,m_i}(t)$ is at most $\log n$.
If its largest possible cost $\sum (k_i+2)m_i$ is below $n-(\log n)/t$,
every contributing $j$ in (6) has $e^{-tj}<1/n$, so the count is again
at most $e^{G_n(t)}/n$.

For all remaining vectors count as $N'$ the asymmetric single copies
with $k>0.9X$. We claim $N'\ge n/X\,(1-O(1/X))$.

* For $k\le0.9X$ and $m\le X^2$ the total possible cost is
  $O(X^3\phi^{0.9X})$. For $m>X^2$,
  $\log\binom{m+3}{3}\le tkm/2$ for large $X$, uniformly since $k\ge2$.
  The deficit then pays at least $tkm/2$, so these types together cost
  $O(X\log n)$ at most.
* Above $0.9X$, every occupied type other than those counted by $N'$
  has deficit at least $m(tk-\log\sqrt{10})\ge c_0tkm$ for an absolute
  $c_0>0$, by the bounds for repeated and symmetric types. Their total
  possible cost is again $O(X\log n)$.
* Each counted copy costs at most $X+2+(k-X)_+$ and has deficit at
  least $t(k-X)_+$. Total excess above the allowance $X+2$ per copy
  is at most $(\log n)/t$.

Combining these estimates with the lower bound on largest possible cost
proves the claim. The tilted sum $S$ contains an independent binomial
summand with parameters $2N',p$. Convolution with any probability law
cannot increase the largest point mass, which for this binomial is
$(4\pi N'p(1-p))^{-1/2}(1+O(1/N'))$ by Stirling's formula at the mode.
Inserting this bound in (6) and summing the geometric series gives
the upper side of (5). No uniqueness of the minimizing parameter or
the maximizing ambient class is required.
