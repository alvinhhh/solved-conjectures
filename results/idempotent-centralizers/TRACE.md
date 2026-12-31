# Trace conjugacy and cycle counts over the roots

Let $e^2=e$ be a full transformation of a nonempty set $X$. Put $S=C(e)$, $R=Xe$, $\rho=|R|$, and write $k_r=|e^{-1}(r)\setminus\{r\}|$ for the nonroot capacity of the fibre at $r$. We work in ZFC and compose on the right.

## The stable action

Trace is considered on the **group-bound elements** of $S$, as in [*Four Notions*, Theorem 4.5](https://arxiv.org/pdf/1503.00915v2#page=14). On a finite set these are all elements. For an infinite set we give the exact condition for membership.

An element $a$ is group-bound if and only if for some $m\ge1$ its restriction $\alpha$ to $U=Xa^m$ is a permutation of $U$. Then all later images equal $U$. Indeed, if $a^m$ belongs to a subgroup with identity $p$, the relations $a^mp=a^m$ and $p=a^m(a^m)^{-1}$ in that subgroup imply $Xp=U$. The restriction of $a^m$ to $U$ is a permutation, so $\alpha$ is one too. Conversely $U$ is $e$-invariant and $\alpha^{-1}$ commutes with $e|_U$. Set
$$
                           xp=(xa^m)\alpha^{-m}.
$$
This is a retraction in $S$ onto $U$ commuting with $a$. All $p\gamma$ for permutations $\gamma$ of $U$ preserving $e$ form a group in $S$, with identity $p$, and $p\alpha^m=a^m$. Thus $p=a^\omega$, the subgroup identity.

**Criterion.** The complete trace invariant is $(U,e|_U,\alpha)$ up to isomorphism. It also classifies shift equivalence and the transitive closure of primary conjugacy on this domain.

Write $V,\beta,q$ for the corresponding data of $b$. By Theorem 4.5(4), trace asks for $g,h\in S$ with $ag=gb$, $bh=ha$, $gh=p$ and $hg=q$. Intertwining carries $U$ into $V$ and $V$ into $U$, by taking a common sufficiently large power. The restrictions of the witnesses are then inverse isomorphisms. Conversely an isomorphism $\phi:U\to V$ gives $g=p\phi$ and $h=q\phi^{-1}$. In the lag equations the two products instead restrict to permutations, again forcing both restrictions to be isomorphisms. Conversely choose a common positive stabilization exponent $l$ and use $g=p\phi,\ h=q\phi^{-1}\alpha^l$ to obtain lag $l$. Apply the [shift theorem](PROOF.md) for the primary closure.

The stable criterion is also a consequence of the earlier group-part reduction and the known natural-conjugacy theory for $C(e)$, including [Theorem 4.23 in the June 2024 version](https://arxiv.org/pdf/2301.04252v2#page=25). The issue for counting is which systems embed, and how to count each one only once.

## Components and realization

Every nonempty $e$-invariant subset $U$ with a permutation $\alpha$ commuting with $e|_U$ occurs. Retract $X$ onto $U$ by keeping $U$ fixed, sending other points over its roots to those roots, and sending every unused fibre to one root of $U$. The retraction followed by $\alpha$ has this stable action.

An isomorphism of stable systems matches root orbits. A permutation commuting with $e$ has inverse commuting with $e$, so it carries the nonroot parts of successive fibres bijectively onto one another. The possibilities for a component are precisely as follows.

* On a cycle of $m\ge1$ roots, record $m$, the common nonroot cardinal $\lambda$ and the cycle type of the first-return permutation on that many nonroots. The cycle type records all finite cycle counts and the number of two-sided infinite cycles.
* On a two-sided infinite orbit of roots record only the common nonroot cardinal $\lambda$.

Indeed, after one fibre bijection is chosen, it propagates uniquely along the orbit. The sole consistency condition on return is conjugacy of the first-return permutations. In the two-sided infinite case one propagates both ways without any return constraint. These descriptions realize all listed types by taking copies of a set along the orbit and putting the prescribed return map on the last arrow of each finite orbit.

A type uses one slot of demand $\lambda$ per root of its orbit. Let $d_\lambda$ count all slots of demand $\lambda$ across the proposed multiset of components. Write
$$
                     Q(l)=|\{r\in R:k_r\ge l\}|.
$$
A **nonempty** multiset occurs if and only if
$$
              \sum_{\lambda\ge l} d_\lambda\le Q(l)
                         \quad\text{for every cardinal }l\ge0.         \tag{1}
$$
It suffices to consider demands at most $|X|$, since larger ones cannot occur.

Necessity follows by assigning each slot to its actual root. For sufficiency group the slots by the value $\nu=Q(\lambda)$. There are only finitely many values because increasing demands give nonincreasing cardinals, which cannot drop strictly infinitely often. Process groups from smallest $\nu$ to largest. At the least demand occurring in a group, (1) bounds the size of that group and all earlier ones together by $\nu$. For finite $\nu$ all eligible sets within the group are identical by nesting, and all earlier assignments lie in that same set. Thus there is room. For infinite $\nu$ all earlier groups together have size strictly below $\nu$. Well-order the current group in its initial cardinal order. Each slot has $\nu$ choices, with fewer than $\nu$ used at every step, even for singular $\nu$. This assigns all slots. Choose the indicated sets of nonroots and realize each component there.

## A finite formula

For finite $X$ put $K=\max k_r$ and let $p(j)$ be the partition number with $p(0)=1$. Form
$$
          F=\prod_{j=0}^K\prod_{m=1}^{\rho}(1-z_j^m)^{-p(j)}.
$$
The answer is
$$
      -1+\sum_{\substack{d_0,\ldots,d_K\ge0\\
                    \sum_{j\ge l}d_j\le Q(l)\ (0\le l\le K)}}
                [z_0^{d_0}\cdots z_K^{d_K}]F.                         \tag{2}
$$
Each of the $p(j)$ first-return types contributes a multiset factor for a cycle using $m$ slots of demand $j$. The cutoffs are exactly (1), and subtraction removes the empty multiset. The formula counts the systems independently of their number of embeddings.

## An infinite formula

For an infinite cardinal $\lambda$ put
$$
             \Theta(\lambda)=|\{\text{cardinals }d:0\le d\le\lambda\}|,
             \qquad P(\lambda)=\Theta(\lambda)^{\aleph_0}.
$$
A permutation of $\lambda$ points has exactly $P(\lambda)$ possible conjugacy types. For the upper bound list the counts of cycles. For the lower bound prescribe arbitrary counts at the even finite lengths and add $\lambda$ fixed points.

For infinite $\tau$ and positive cardinal $\nu$, let
$$
 M(\tau,\nu)=
 \begin{cases}
 \tau^\nu&\nu\le\tau,\\
 \Theta(\nu)^\tau&\tau\le\nu.
 \end{cases}
$$
This counts multisets of size at most $\nu$ over $\tau$ symbols. If $\nu\le\tau$ use lists of length $\nu$ with a blank symbol for the upper bound and the graphs of functions $\nu\to\tau$, viewed inside an alphabet of size $|\nu\times\tau|=\tau$, for the lower bound. If $\tau\le\nu$, every assignment of cardinal multiplicities at most $\nu$ fits. The expressions agree when $\tau=\nu$.

If $X$ is infinite with **finitely many roots**, the answer is $P(|X|)$. Some fibre has capacity $|X|$, giving the lower bound on a single fixed root. For the upper bound every component type belongs to an alphabet of size at most $P(|X|)$ and only finitely many components occur.

For **infinitely many roots** let $V$ be the finite set of positive values of $Q$ on infinite cardinals. For $\nu\in V$ put
$$
                     \tau_\nu=\sum_{\lambda\text{ infinite},\ Q(\lambda)=\nu}P(\lambda).
$$
Use the cardinal sum, including when no largest capacity exists. The answer is
$$
                 \boxed{\max\big(\{P(\rho)\}\cup
                           \{M(\tau_\nu,\nu):\nu\in V\}\big).}           \tag{3}
$$

The types with finite $\lambda$ form a countable alphabet. Each multiplicity is a cardinal at most $\rho$, giving the upper bound $P(\rho)$. All root-only permutations occur, so this term is attained. For a given $\nu$, the alphabet of types at infinite $\lambda$ with $Q(\lambda)=\nu$ has size $\tau_\nu$. At each $\lambda$ there are $P(\lambda)$ first-return types already for one fixed root, and countably many choices of finite length plus one infinite-root type do not increase this cardinal. By (1) at the least $\lambda$ of the group, at most $\nu$ components of this group can occur. Thus its contribution is at most $M(\tau_\nu,\nu)$. Conversely any nonempty multiset of at most $\nu$ symbols of this group **using only fixed roots** is feasible. Each symbol needs just one root, and at any threshold with positive demand the eligible set has size at least $\nu$. The restricted alphabet still has size $\tau_\nu$, and omitting one empty choice does not change the infinite count. There are finitely many groups, so the maximum of these bounds is exact.

## Sharp extremes for a fixed infinite set

For $|X|=\kappa$ infinite, as $e$ varies the smallest and largest possible counts are
$$
                           P(\kappa),\qquad M(P(\kappa),\kappa).
$$
The upper bound follows because there are at most $\kappa$ components and the entire type alphabet has size at most $P(\kappa)$. It is attained with $\kappa$ roots each of capacity $\kappa$, by the single fixed-root alphabet of that capacity and its multisets. A rank-one idempotent attains the lower bound.

To see the universal lower bound, use root-only permutations if $\rho=\kappa$ and a single fixed root if some $k_r=\kappa$. Otherwise the capacities have unattained supremum $\kappa$. The last interval of infinite demands on which $Q$ is positive and constant is cofinal below $\kappa$. Its value $\nu$ is infinite since finitely many eligible roots would have a maximum capacity. Its alphabet has size $\tau_\nu\ge\Theta(\kappa)$, since the demands in the interval account for the final segment below $\kappa$ and $P(\lambda_0)$ at its first member $\lambda_0$ covers the initial segment. Adding the single cardinal $\kappa$ cannot increase this infinite bound. Countable multisets over this alphabet give at least $\tau_\nu^{\aleph_0}\ge P(\kappa)$ choices. This proves the lower bound without any regularity or continuum hypothesis.
