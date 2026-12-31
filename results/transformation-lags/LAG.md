# Prescribed lag and the smallest intermediate carriers

Write maps on the right. Let $a:X\to X$, $b:Y\to Y$ be transformations of nonempty sets. We also allow the pointed case, where maps preserve a distinguished point. A partial map is represented by adjoining one new fixed point for all undefined values.

A **lag-$m$ pair**, for $m\ge1$, consists of $g:X\to Y$, $h:Y\to X$ satisfying
$$
 ag=gb,\qquad bh=ha,\qquad gh=a^m,\qquad hg=b^m.
$$
This is the fixed-lag version of [Araújo et al., (1.9)](https://arxiv.org/pdf/2301.04252v3#page=4). A **ladder** of $m$ steps consists of maps $a_i:X_i\to X_i$, with endpoints $(X,a),(Y,b)$, and forward and backward maps $u_i:X_{i-1}\to X_i$, $v_i:X_i\to X_{i-1}$ with
$$
                   u_i v_i=a_{i-1},\qquad v_i u_i=a_i
                       \quad (1\le i\le m).
$$
Its two composites are $g=u_1\cdots u_m$, $h=v_m\cdots v_1$. These are a lag-$m$ pair. Indeed each arrow intertwines the two adjacent maps and each round trip equals the corresponding map. Inductively, if two successive pieces have lags $r,s$ and composites $g_1,h_1$ and $g_2,h_2$, then $g_1g_2h_2h_1=g_1a_r^sh_1=a^{s+r}$ and similarly for the other round trip. The same calculation applies to any subladder.

## Exact interpolation

**Theorem.** Fix the pair $g,h$. For $0\le i\le m$ define
$$
 Z_i=\{(xa^i,xg):x\in X\}\ \cup\
                   \{(yh,yb^{m-i}):y\in Y\}\ \subseteq X\times Y .
$$
There is a ladder realizing these composites with carriers $Z_i$ up to isomorphism. In every ladder realizing them, the $i$th carrier has at least $|Z_i|$ points. For each intermediate carrier **any** prescribed size at least $|Z_i|$ is possible, with the choices simultaneous. In the pointed case these sizes include the distinguished point.

This is a minimum-size statement. For infinite cardinals, equality of sizes need not imply isomorphism of the intermediate maps. For example, take two steps between countably infinite identity maps, with identity composites. In the middle add a new point. Use inclusion and its retraction for the first step, then exchange them for the second. The new middle map retracts the added point onto an old one, while the canonical middle map is the identity.

**Construction.** The first carrier $Z_0$ is the graph of $g$, because $hg=b^m$. The last $Z_m$ is the reversed graph of $h$, because $gh=a^m$. Identify them with $X,Y$ by projection. Give $Z_i$ the map $(s,t)\mapsto(sa,tb)$. To go forward apply $a$ on the first coordinate only. To go backward apply $b$ on the second coordinate only. Specifically a forward arrow carries the first set defining $Z_{i-1}$ into the first set for $Z_i$ with the same $x$, and the second set into the second with $y$ replaced by $yb$, since $ha=bh$. The backward assertion uses $gb=ag$. Each round trip is the displayed diagonal map. The composites recover $g,h$ because the forward maps keep the second coordinate and the backward maps keep the first. All operations preserve the marked pair in the pointed case.

**Minimality.** In another realizing ladder send an element $z\in X_i$ to
$$
       \big(zv_i\cdots v_1,\ zu_{i+1}\cdots u_m\big)
                     \in X\times Y .
$$
Empty products act as identities. The elements $xu_1\cdots u_i$ and $yv_m\cdots v_{i+1}$ map respectively to the two forms of pair defining $Z_i$, by the subladder calculation. The image therefore contains $Z_i$.

**Enlargement.** For each prescribed carrier take an inclusion $s_i$ of $Z_i$ and a retraction $r_i$ back to $Z_i$ with $s_i r_i=1$. Use identity identifications at the endpoints. Replace each arrow $u:Z_i\to Z_j$ by $r_i u s_j$. This preserves all composites between endpoints and turns each internal round trip $a_i$ into $r_i a_i s_i$, independently of direction. Mark the image of the distinguished point when applicable. This proves the theorem.

## Consequences

1. For two maps on the same infinite set of size $\kappa$, every $Z_i$ has size at most $\kappa+\kappa=\kappa$. The same holds after adjoining a point. Consequently in both the full and the partial transformation monoid, **a lag-$m$ pair exists exactly when $m$ primary steps suffice**. Shorter paths may be padded by reflexive steps. Thus $\sim_w=\sim_p^*$ in these monoids and the least positive lag is the least positive path length. The [quotient and predecessor test](PROOF.md) gives an intrinsic test for every fixed lag.
2. For finite sets of the same size $n$, a ladder on that size exists if and only if some lag-$m$ pair satisfies $|Z_i|\le n$ for all $i$. For partial transformations on $n$ points the bound in the pointed representation is $n+1$. These are criteria on endpoint pairs, with no search over intermediate maps.
3. The same proof applies to algebraic vector spaces and linear arrows if $Z_i$ is replaced by the **sum of the two image subspaces** and sizes by dimensions. The forward and backward formulas are linear, every competing image contains that sum and inclusions split. Thus for equal infinite dimension the lag and length again agree. In finite dimension the test for a prescribed pair is the rank of the linear map
$$
                 (x,y)\longmapsto (xa^i+yh,\ xg+yb^{m-i})
$$
   at each stage. This concerns prescribed composites. For existence of a single primary step for matrices, the classical classification is due to [Flanders](https://doi.org/10.1090/S0002-9939-1951-0044493-X).

### A fixed pair that needs extra points

Let $m=2$, and let both sets be $\{0,\ldots,6\}$. All four maps send $0,1,2$ to $0$. Specify the rest by
$$
\begin{array}{c|cccc}
 t &3&4&5&6\\ \hline
 (ta,tg)&(0,1)&(0,2)&(1,0)&(1,1)\\
 (th,tb)&(1,2)&(2,0)&(2,1)&(2,2).
\end{array}
$$
All products of two maps are constant zero, so the four lag equations hold. But $Z_1=\{0,1,2\}^2$ has size nine. No ladder with seven intermediate points realizes **these** composites. In fact the endpoints do have a two-step ladder on seven points using different composites. For either endpoint map $f$ take $u=f$ and let $v$ fix $0,1,2$ and send the other four points to zero. Then $uv=f$ and $vu$ is constant zero.
