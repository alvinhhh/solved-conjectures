# Primary neighbourhoods and their number

Let $X$ be nonempty, $e^2=e$ on $X$, $R=Xe$ and $S=C(e)$. We use right actions. Write $X_r=\{x:xe=r\}$ and $k_r=|X_r\setminus\{r\}|$. A primary neighbourhood is
$$
                   N(a)=\{b\in S:\exists u,v\in S,\ uv=a,\ vu=b\}.
$$
Write $a\sim_p b$ for $b\in N(a)$, and $\sim_p^*$ for the transitive closure. These distinguish two questions posed by the term “classes” in [Problem 6.5](https://arxiv.org/pdf/1503.00915v2#page=32).

## Why distinguish them?

Already for $e=1$ on four points the chain $3\mapsto2\mapsto1\mapsto0\mapsto0$ is one swap from the map obtained by changing $3\mapsto2$ to $3\mapsto0$. Take $u$ to be the chain and $v$ the identity except for $3v=0$. The modified map is one swap from the constant zero-valued map, by taking that modified map as $u$ and $v$ to fix $0,1$ and send $2,3$ to $0$. But any primary neighbour of a constant has constant square, since $(uv)^2=u(vu)v$. The original chain has nonconstant square.

There can also be **equal** neighbourhoods for maps of different isomorphism types. On three points with $e=1$, every constant map and every three-point chain ending in a fixed point has the same neighbourhood, consisting of those nine maps. The chain $2\mapsto1\mapsto0\mapsto0$ is one step from a constant by the preceding construction on three points. If $a^2$ is constant, any neighbour $b=vu$ of $a=uv$ has $b^3=va^2u$ constant. On three points this leaves only constants and chains. To see that all nine occur for each starting map, use the following invariance.

For units $p,q\in S$, a pair $a=uv$, $b=vu$ gives
$$
          p^{-1}ap=(p^{-1}uq)(q^{-1}vp),\qquad
          q^{-1}bq=(q^{-1}vp)(p^{-1}uq).
$$
Thus one may independently relabel either endpoint by a unit. In particular each unit orbit is internally related, by reflexivity, and each neighbourhood is a union of whole unit orbits.

## A formula from finite fibre sizes

Take $X$ finite. The following finite lists depend only on the multiset of capacities $k_r$. The test works on representatives and enumerates maps on the indicated cores. In the worst case a core may be the whole set.

1. For each root $r$ choose $d_r\in[0,k_r]$ and take a core $M$ with these $d_r$ nonroots over $r$ and with all the roots. Mark its root projection. Choose any map $f:M\to M$ commuting with this projection.
2. For each $r$ choose nonnegative numbers $n_{r,t}$, $t\in M$, with sum $k_r-d_r$ and with $n_{r,t}=0$ unless $te=rf$. Require each **nonroot** of $M$ to be hit by $f$ or to occur as $t$ with some $n_{r,t}>0$.
3. Keep one representative per isomorphism of these data. This means bijections preserving roots with their capacities, the projection, the map, and all the counts.

To realize the data, map the unused points over $r$ to $t$ with the given multiplicities. This commutes with $e$ and its image together with the roots is exactly $M$. Conversely the core $R\cup Xa$, its restriction and the outside predecessor counts recover the data of $a$. Every isomorphism extends to a unit conjugating the two maps, by bijecting the outside sets with corresponding root and target. Every conjugating unit induces such an isomorphism. Thus the list indexes precisely the unit orbits.

Let $T$ be its length. For entries $i,j$ compute $B_{ij}\in\{0,1\}$ by [the two-core test](PRIMARY.md), which uses just these data. Then the number of different neighbourhoods is
$$
             \boxed{\left|\left\{\sum_{j=1}^T 2^{j-1} B_{ij}
                                     :1\le i\le T\right\}\right|.}
$$
Indeed the row specifies exactly the union of unit orbits in the neighbourhood. The number of connected components of this symmetric matrix counts $\sim_p^*$ instead, and agrees with [the trace formula](TRACE.md).

The number of elements in row $i$'s neighbourhood is $\sum_j B_{ij} w_j$ where the weight of an entry is
$$
 w=\frac{\big(\prod_l m_l!\big)\big(\prod_{r\in R} k_r!\big)}
          {|\operatorname{Aut}(M,f,n)|\prod_{r,t} n_{r,t}!},
                   \qquad m_l=|\{r:k_r=l\}|.
$$
The numerator counts all units. In the denominator the automorphisms are those of the data in step 3. Each has precisely the indicated product of factorials of extensions. The formula follows by orbit-stabilizer. No efficiency bound is claimed for the finite enumeration.

## Arbitrary infinite sets

**Theorem.** For every idempotent $e$ on an infinite set of size $\kappa$ there are $2^\kappa$ distinct primary neighbourhoods and $2^\kappa$ classes of $\sim_p^*$. Both bounds are attained already by choosing the representatives within one $\sim_c$ class.

There are at most $\kappa^\kappa=2^\kappa$ maps. Equal neighbourhoods imply primary relatedness, since $a\in N(a)$. Every primary chain yields a shift equivalence. Thus it is enough to produce $2^\kappa$ pairwise shift-inequivalent maps in one $\sim_c$ class.

We use [the separation construction on a pointed set](https://github.com/alvinhhh/solved-conjectures/blob/main/results/infinite-transformation-classes/SHIFT.md), first family with cycle length one. On a set of any infinite size $\lambda$ with fixed point $r$ it gives $2^\lambda$ mutually shift-inequivalent maps, even allowing unrestricted witnesses. Each has rank $\lambda$ at every positive power, and every point eventually reaches $r$. The maps have a common ray $x_i\mapsto x_{i-1}$, $i\ge1$, $x_0=r$.

If $|R|=\kappa$, use this family on $R$ and extend each map $\alpha$ by $xa=(xe)\alpha$. Restriction to roots takes a shift comparison to one on $R$, proving separation. The maps have a fixed point in common in $R$, so constant maps to that point give Otto conjugacy. For two or more roots $S$ has no zero, giving $\sim_c$ as well.

Now take $|R|<\kappa$. Either one fibre has size $\kappa$, or the infinite fibre sizes are cofinal below $\kappa$. Indeed a bound strictly below $\kappa$ on their sizes would bound the union strictly below $\kappa$, using cardinal multiplication. In the first case select that one fibre. Otherwise select one fibre of each distinct infinite size $\lambda_i$ that occurs. Write $\lambda_i=\kappa$ for the single fibre in the first case. In both cases the selected sizes are pairwise distinct and $\sum_i\lambda_i=\kappa$.

Choose an independent member of the pointed family on each selected fibre, using its root as $r$. Collapse each other fibre to its root. All maps commute with $e$ and fix the roots. A shift comparison $g,h$ of lag $m$ induces inverse permutations on the roots. For a matched pair of fibres, the restrictions of $g,h$ go back and forth, and the identities
$$
                         a^{2m}=g b^m h,\qquad b^{2m}=h a^m g
$$
restrict to these fibres. Thus the two constant positive-power ranks must agree. They are one on unselected fibres and $\lambda_i$ on selected fibres. Every selected fibre is therefore matched to itself. Its label is recovered by shift separation on that fibre. The number of choices is $\prod_i2^{\lambda_i}=2^\kappa$.

Again the fixed roots give $\sim_c$ for $|R|\ge2$. For a single root delete it to obtain partial maps. Every other point has positive finite distance to the root. Map a point of distance $i$ to $x_i$ on the target ray. This is a total map of the remaining set preserving edges and sending sinks to sinks. It works in either direction, so the partial maps are $\sim_c$ by [the support criterion](ROOTS.md).
