# Stable images, trace and ranks of powers

We work in $S=\operatorname{End}(A)$ for a nonempty independence algebra $A$, with the [conventions and basis facts](PROOF.md) used in the image theorem. This treats the trace part of [Problem 6.6](https://arxiv.org/pdf/1503.00915v2#page=32) on its original domain of definition. It also gives tests for the finite-rank monoids of [Problems 7.11–7.12](https://arxiv.org/pdf/2301.04252v3#page=51).

## When a subgroup power exists

Let $U_i=Aa^i$ for $i\ge0$, with $a^0=1$. The element $a$ is group-bound, meaning that some positive power belongs to a subgroup of $S$, if and only if for some $m\ge1$ the restriction $\alpha=a|_{U_m}$ is an automorphism of $U_m$. When this holds, $U_i=U_m$ for all $i\ge m$. Call $(U_m,\alpha)$ the stable system of $a$ and write $U=U_m$.

Indeed, if $a^m$ has subgroup identity $e$, its image equals $Ae$ since $a^m e=a^m$ and $e=d a^m$ for the inverse $d$ of $a^m$ in that subgroup. On $Ae$ it acts invertibly by the group equations. The operation $a$ preserves $U_m$, so its restriction has invertible $m$th power and is invertible.

Conversely, given $\alpha$ as above, the map
$$
                         xe=(xa^m)\alpha^{-m}
$$
is a retraction onto $U$ and commutes with $a$. All maps $e\phi$ for automorphisms $\phi$ of $U$ form a group with identity $e$, and $e\alpha^m=a^m$. Thus $e=a^\omega$, the subgroup identity, whether or not $e$ is itself a positive power of $a$.

If $A$ has finite rank then the descending $U_i$ eventually have constant finite rank, so they stabilize by basis extension. At that stage $a$ is surjective on the stable subalgebra, hence an automorphism by the finite-rank basis argument. The same applies if even one positive power has finite-rank image. For infinite rank the automorphism condition matters. On a countably infinite pure set the surjection $n\mapsto\lfloor n/2\rfloor$ has stable image the whole set and is not injective.

## Three relations from one system

**Theorem.** For group-bound $a,b$ of any rank the following are equivalent.

1. The stable systems of $a,b$ are isomorphic.
2. $a\sim_{tr} b$.
3. $a\sim_w b$ (shift equivalence).
4. $a\sim_p^* b$ (a finite sequence of primary swaps).

The primary chain may be taken in the whole monoid. No condition on its intermediate elements is needed.

Write $V,\beta$ for the stable data of $b$, and $f=b^\omega$. Use the [trace equations (1.11)](https://arxiv.org/pdf/2301.04252v3#page=5), equivalently [*Four Notions*, Theorem 4.5](https://arxiv.org/pdf/1503.00915v2#page=14), after orienting the witnesses from $a$ to $b$ and back:
$$
                  ag=gb,\quad bh=ha,\quad gh=e,\quad hg=f .
$$
Given an isomorphism $\phi:U\to V$ with $\alpha\phi=\phi\beta$, set $g=e\phi,\ h=f\phi^{-1}$. These maps have the required products and intertwine. Conversely, either these equations or the shift equations with $gh=a^k,\ hg=b^k$ imply $Ug\subseteq V,\ Vh\subseteq U$, by applying the intertwining equations to sufficiently high powers. The composites on $U,V$ are identities or automorphisms, so the restrictions are bijective homomorphisms. Thus the stable systems are isomorphic.

Each primary swap gives the [shift equations](QUOTIENT.md) with lag one. Shifts from $a$ to $b$ via $g,h$ at lag $k$ and from $b$ to $c$ via $r,s$ at lag $l$ compose via $gr,sh$ at lag $k+l$. For example $grsh=gb^l h=a^l gh=a^{l+k}$, and $shgr=sb^k r=c^{k+l}$. This proves the implication from primary chains to shifts, including equality by a trivial swap.

It remains to reach a primary chain from a stable isomorphism. Let $p_i$ be any retraction onto $U_i$, with $p_0=1$. Such retractions exist by keeping a basis of $U_i$ fixed and assigning every extra basis element to a point of $U_i$. This works even if its basis is empty, since $U_i$ is nonempty. Let $a_i=p_i a$. Then
$$
                a_i p_{i+1}=a_i,\qquad
                p_{i+1}a_i=p_{i+1}a=a_{i+1}.
$$
Indeed $Aa_i=U_{i+1}$, and $p_i$ fixes $U_{i+1}$. This gives a chain of swaps from $a$ to $a_m$ whose image system is precisely $(U,\alpha)$. Do the same for $b$. By the [image theorem](PROOF.md), the two endpoints are naturally conjugate. Natural conjugacy gives a single swap, since $ag=gb,\ bh=ha,\ agh=a,\ bhg=b$ give $(ag)h=a$ and $h(ag)=b$. Joining the chains proves the theorem.

## Linear conjugacy

Write $r_i(a)$ for the algebra rank of $Aa^i$. Two endomorphisms are Green $\mathcal J$-equivalent exactly when their images have the same rank. In more detail, $a\in SbS$ implies $r_1(a)\le r_1(b)$ by taking a subalgebra of $Ab$ and then its homomorphic image. Conversely, given the inequality, embed $Aa$ into $Ab$ by mapping a basis to a subset of a basis. Call this embedding $j$. Lift $aj$ through $b$ on a basis of $A$ to obtain $u$ with $ub=aj$. Extend the inverse of $j$ on its image to an endomorphism $v$ by basis extension. Then $ubv=a$. Compare [Gould, §4](https://doi.org/10.1007/BF01190702).

Consequently in a finite-rank independence algebra, linear conjugacy means exactly **isomorphic stable systems and equal rank sequences** $r_i(a)=r_i(b)$ for every $i\ge1$. Only the ranks up to stabilization need be considered. We use [equation (1.12)](https://arxiv.org/pdf/2301.04252v3#page=5), which takes this Green-and-trace test as the definition on epigroups extending [Steinberg's finite-semigroup theorem](https://arxiv.org/abs/1807.09321). An algebra of finite rank need not be finite, and we do not assert a new representation theorem for infinite semigroups.

## External permutation conjugacy

If conjugation by any permutation of the underlying set is allowed, the group-bound case has the following graph test. Use the directed graph with edges $x\to xa$. In the stable image the operation is a permutation, so its orbits are finite cycles or copies of $\mathbb Z$ with the unit shift. Decorate each orbit point by the rooted tree of points first entering the stable image there, with that point as root and with its outgoing orbit edge removed. All heights are at most $m$. Every outside point enters once by time $m$, and following its edges gives the unique path to the root in the tree.

Match the orbits by their lists of rooted tree types, allowing cyclic rotation on finite orbits and integer translation on infinite orbits, with all cardinal multiplicities preserved. This is necessary since a conjugating permutation carries every power image to the corresponding power image. It is sufficient by gluing rooted isomorphisms along the matched orbits. If desired, the tree types can be obtained recursively as multisets of child types up to the common finite height bound. This test forgets algebra operations, in contrast to [unit conjugacy](QUOTIENT.md).
