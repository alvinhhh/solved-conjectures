# Recognizing tight abelian Cayley embeddings from the visible graph

## The problem

Let $G$ be a connected simple $k$-regular graph on $n\ge2$ vertices. We ask
when $G$ occurs as the induced graph on a proper subset $X$ of a finite
abelian group $\Gamma$ in the Cayley graph with connection set
$S=-S\subseteq\Gamma\setminus\{0\}$. Put $d=|S|$, $N=|\Gamma|$.
The extra requirement is

$$
 (N-n)d=n(d-k).
$$

This is the definition of tightness in §6 of
[Fokam Souop and Bitjoka](https://arxiv.org/pdf/2611.38617v1#page=18)
and the equitable-partition question in their
[§8, Problem 5](https://arxiv.org/pdf/2611.38617v1#page=21).
We treat each degree separately. For a prescribed numerical floor
taken over several degrees, the final paragraph of §1 gives the extra
comparison.

**Recognition theorem.** Only degrees $k<d\le\min(n,2k)$ with
$d\mid nk$ are possible. The following tests on $G$ characterize
existence at any such degree.

* For $d=2k$, the graph must be bipartite with a decomposition into
  $k$ perfect matchings. Regard the matchings as bijections
  $m_i:L\to R$ between the parts. For some choice of the decomposition
  and distinguished matching $m_0$, the permutations $m_0^{-1}m_i$ of
  $L$ must commute pairwise. Equivalently $G$ is an abelian Haar graph.
  In **every** tight realization at this degree the omitted vertices
  form one coset of a subgroup of index three, regardless of parity.
* For $k<d<2k$, the test in §3 below must succeed for some labeling of
  the directed edges of $G$. The test reconstructs all omitted vertices
  and all their incidences from the labels. There is no search over
  groups, additional vertices or identifications of missing directions.
  For fixed labels a successful completion is unique up to a labeled
  isomorphism fixing $G$ pointwise.

Both are finite certificates using only choices on the input graph.
The degrees that pass give exactly the orders $N=2n-nk/d$ in the
tight problem. The test does not assert polynomial time for **finding**
the input labels. The [completion count](COMPLETIONS.md) explains what
changes at the upper endpoint.

## 1. Disjoint missing directions

Write $W=\Gamma\setminus X$. Each vertex of $X$ has $d-k$ neighbors
in $W$. Counting the edges from $X$ to $W$ proves that tightness is
equivalent to independence of $W$, as in Lemma 6.1 of the source.
In this case every vertex of $W$ has $d$ distinct neighbors in $X$,
so $d\le n$. Also $d>k$ and $d\mid nk$ by the equality and $N>n$.
The host is connected because $G$ is connected and $d\ge k>0$.

For $x\in X$ put

$$
 C_x=\{s\in S:x+s\in X\},\qquad M_x=S\setminus C_x .
$$

For every edge $xy$ of $G$,

$$
 M_x\cap M_y=\varnothing. \tag{1}
$$

Indeed a common missing direction $t$ would translate the edge to
$(x+t)(y+t)$ inside $W$. Consequently $2(d-k)\le d$, or $d\le2k$.
Also $|C_x\cap C_y|=2k-d$ on every edge.

More generally each direction is missing on an independent set.
For any nonempty induced subgraph $F$,
$|V(F)|(d-k)\le d\,\alpha(F)$. In particular a cycle of length $2r+1$
forces $(r+1)d\le(2r+1)k$ by the same count on the cycle.

In fact each label $s$ is missing on exactly the translate $W-s$,
which lies in $X$ because $W$ is independent. Thus it labels exactly
$n-|W|=nk/d$ visible arcs. In particular every label is used. Its
opposite can be read from the reversed arcs.

We use one elementary fact twice. An abelian permutation group acting
transitively on a set acts regularly. An element fixing a point also
fixes every translate of that point, hence is the identity permutation.
Thus evaluation at a base point identifies the group with the set, with
each permutation in the group acting as a translation.

**Numerical floor.** For $k<d\le n$ and $d\mid nk$, set
$t=n(d-k)/d$ and $N=n+t$. The remaining counting conditions of
[Proposition 2.6](https://arxiv.org/html/2611.38617v1#S2.SS3)
hold since $t\ge d-k$, $t^2-(d+1)t+n(d-k)=t(t-1)\ge0$,
$Nd=2nd-nk$ is even and $d\le N-1$. At a fixed degree the displayed
equality realizes the counting lower bound. If a minimum $N_0$ over a
specified range of degrees is intended, retain precisely the passing
degrees in that range for which $2n-nk/d=N_0$. There is at most one
such degree because $nk>0$. For example, $C_6$ has a tight realization
at $(N,d)=(9,4)$ by §2, whereas the numerical minimum over $d\ge3$
is 8, witnessed by $(8,3)$. At order 7 the crossing inequality already
fails for every $d\ge3$.

A ten-cycle separates the two existence tests. Take the cutoff $d\ge3$
to consider proper candidates. The two matchings on copies of
$\mathbb Z/5$ with shifts zero and one give $C_{10}$, so §2 gives
a tight host with $(N,d)=(15,4)$. The numerical minimum is 14.
Indeed $N\ge20-20/d$ rules out every smaller order, while $N=14$
and $d=3$ meet the counting conditions with $t=4$, $td=12>10$,
$t^2-4t+10=10$ and $Nd=42$. Tightness at order 14 would require
$d=20/6$, which is impossible.

## 2. Equality at the upper endpoint

If $d=2k$, (1) says $C_y=S\setminus C_x$ on every edge. Propagating
from one vertex along paths gives a bipartition $L,R$ on which $C_x$
is constantly $A,B$ respectively, with $B=S\setminus A$. The sets are
different because $k>0$. Every $a\in A$ labels an edge from $L$ to $R$,
so its reverse has direction $-a\in B$. Hence $B=-A$.

For each $a\in A$ the translation by $a$ takes $L$ into $R$, $R$ into
$W$, and $W$ into $L$. For the last assertion $w+a$ must be visible
and must miss $-a\in B$. The three inclusions are equalities since the
translation is a permutation. Therefore each generator rotates the three
classes forward or backward. As $S$ generates $\Gamma$, every translation
acts on the classes by a rotation. The induced homomorphism to
$\mathbb Z/3$ is onto, and the three classes are the three cosets of
its kernel. This extends the structural conclusion of Theorem 6.4 of the
source to even orders without a character argument.

The maps $m_a(x)=x+a$ are perfect matchings from $L$ to $R$, one
for each $a\in A$. Normalizing by one of them gives translations by
$a-a_0$ on $L$, which commute.

Conversely suppose the matching test passes. The group $H$ generated
by $p_i=m_0^{-1}m_i$ on $L$ is abelian and transitive. Indeed a length-two
walk in $G$ between vertices of $L$ acts by $p_j^{-1}p_i$, and such walks
generate reachability on $L$. Identify $L$ with $H$ by evaluation, and
$R$ with $H$ using $m_0$. Then the edges are precisely those from
$(h,0)$ to $(h+p_i,1)$. This is the abelian Haar description. In
$H\times\mathbb Z/3$ take the distinct generators $(p_i,1)$ and their
negatives. The first two layers induce exactly these edges, while the
third layer is independent. This gives the required tight embedding.
The argument includes $k=1$.

## 3. Reconstructing the boundary below the endpoint

A certificate chooses an alphabet $D$ of size $d$, an involution
$s\mapsto\bar s$ on it (fixed points allowed), and labels on the
directed edges of $G$ so that reverse
edges have opposite labels and labels at each tail are distinct.
Write $f_s(x)=y$ if the arc $x\to y$ has label $s$. An undefined value is
a **stub** $(x,s)$. Form an undirected graph on all stubs by the rule

$$
 (x,s)\sim(y,t)
 \quad\text{if some }z\text{ satisfies }f_t(z)=x,\ f_s(z)=y.
 \tag{2}
$$

Only distinct stubs need be joined. This rule uses two visible sides of
a square. Take the connected components of the stub graph.

1. Require each component to contain exactly one stub of each label
   and to have distinct tails.
2. On the disjoint union of the input vertices and the components,
   define $T_s(x)=f_s(x)$ for a defined value and $T_s(x)=[(x,s)]$
   otherwise. For a component $P$ set $T_s(P)$ equal to the tail of
   its unique stub labeled $\bar s$.
3. Require $T_sT_t(x)=T_tT_s(x)$ for every input vertex $x$ and
   every $s,t\in D$.

**Necessity and uniqueness.** In a realization regard $D$ as the set
of distinct group directions. A stub $(x,s)$ points to $x+s\in W$.
Joined stubs point to the same vertex because $z+t+s=z+s+t$.
For the converse take any stubs $(x,s),(y,r)$ pointing to the same
$w$. Each of the sets of $t\in S$ for which $x-t\in X$, respectively
$y-t\in X$, has size $k$. Since $2k>d$ they intersect. For such a $t$,
$u=w-t$ belongs to $X$ by independence of $W$. The stub $(u,t)$
is joined or equal to $(x,s)$ by (2) at $z=x-t$, since $z+s=u$.
The same holds for $(y,r)$ at $y-t$. Thus each fiber has diameter
at most two in the stub graph and is a single component. Every $w$
is represented, with exactly the stubs $(w-s,s)$ for $s\in S$.
The three tests now follow from actual translations. This also proves
uniqueness of the completed labeled graph. Once a base vertex is fixed,
evaluation identifies the recovered translations with the group.

**Sufficiency.** The rules give $T_{\bar s}=T_s^{-1}$ on the entire
set. At a component $P$, put $x=T_s(P)$, an input vertex. Commutation
of $T_{\bar s}$ and $T_t$ at $x$ gives
$T_{\bar s}T_t(x)=T_t(P)$. Applying $T_s$ gives commutation of $T_s$
and $T_t$ at $P$ too. Hence the generated permutation group is abelian.
It acts transitively by connectedness of $G$ and the incidence of each
component with an input vertex. Evaluation identifies it with the
completed vertex set. The $T_s$ are nonidentity and distinct, as seen
at any input vertex using simplicity, the arc labels and condition 1.
They give an inverse-closed connection set of size $d$. The input graph
is induced and the added vertices are independent. There are
$n(d-k)/d>0$ added vertices by the stub count, as required.

Given the certificate, the stub graph can be built by examining at most $k^2$
ordered pairs at each input vertex, and it has $n(d-k)$ vertices.
Check component sizes before constructing the translation tables.
Connected components, table construction and all pairwise commutation
checks take $O(nd^2)$ time and space in total with indexed arrays.
The endpoint matching test has the same bound. This leaves only a finite
search over labels of the given edges, with no ambient labeling choices.

## 4. Relation to previous work

The independent complement and the odd-order conclusion at $d=2k$
are Lemma 6.1 and Theorem 6.4 of the source. Remark 6.7 singles out
even orders. Zixuan He obtained a modulo-three description for the
particular tight Desargues obstruction at order 30
([record](https://doi.org/10.5281/zenodo.24765786)).
The [TrureTuring treatment](https://the-omega-institute.github.io/trureturing-mdbook/Problems/fokam-souop-bitjoka-2026-desargues-tight-candidate.html)
also treats that particular case. The argument here applies to every
connected regular input and uses no parity restriction.

Tests with prescribed edge labels have precedents in the
[signed-cycle quotient method](https://arxiv.org/html/2609.01486v3#S9),
the [prescribed-order criterion](https://doi.org/10.5281/zenodo.25027389)
and [Jung's prescribed-class criterion](https://doi.org/10.5281/zenodo.25078706).
In §3 it is the equality in the crossing count, together with $d<2k$,
that makes the omitted vertices recoverable from visible squares.

The converse following [Theorem 6.4](https://arxiv.org/pdf/2611.38617v1#page=19)
also constructs the odd-order realizations. We use “Haar graph” in the
sense of [Dobson and Robson, Definition 1.3](https://arxiv.org/pdf/2411.07652#page=3).
The matching test describes that familiar graph class. The necessity
argument above explains why the three cosets persist for even hosts.

An earlier forced-completion result of [Fokam Souop and Bitjoka,
Theorem 3.1](https://arxiv.org/html/2612.18350v1#S3) recovers the
deleted fibre in a blow-up of a vertex-deleted regular graph. There
the remaining graph has two degrees. Here the visible graph is regular
and the squares determine which missing incidences meet.
