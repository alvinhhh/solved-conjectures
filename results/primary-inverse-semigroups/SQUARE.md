# Testing transitivity with first and second powers

## Power test

Let $M=S^1$. On any semigroup put
$$
 a R_i b \quad\Longleftrightarrow\quad
 \exists x\in M:\ ax=xb,\quad a^i\in xM,\quad b^i\in Mx
 \qquad(i\ge1).
$$
In an inverse semigroup this is precisely nonemptiness of $H_i(a,b)$, by the support identities. The relations are increasing with $i$ and
$$
                         R_i R_j\subseteq R_{i+j}
$$
in path order. Indeed write $ax=xb,\ bu=uc,\ a^i=xv,\ b^i=wx,\ b^j=uy,\ c^j=zu$. Then
$$
 a(xu)=(xu)c,\qquad a^{i+j}=a^j x v=xu y v,\qquad
 c^{i+j}=z u c^i=z b^i u=z w x u.
$$

In an inverse semigroup the power test of [the intertwiner theorem](PROOF.md) is equivalent to
$$
                         R_2\subseteq R_1 .
$$
Necessity is immediate. For sufficiency $R_1$ is then transitive by the calculation above and contains each primary swap. So it contains primary closure, which by the intertwiner theorem contains every $R_m$. This proof does not use the restriction test. Thus even the first of the two independent obstructions has a bounded-exponent formulation.

In particular, to test transitivity of primary conjugacy on the whole semigroup it suffices to require $R_2\subseteq R_1$ together with the fixed one-sided restriction test at $R_1$. This does not change the unbounded quantifier in the criterion for reachability between two specified elements in an arbitrary inverse semigroup.

## McAlister triples

In [the ordered action model](ACTION.md) the global test on distinct pairs can likewise be restricted to $m=2$ on the left of the implication from (1) to (2). Necessity follows from the full test. For sufficiency start with $a\,P c\,P b$ and $a\ne b$. The composition step gives a lag-two witness $x$ and hence $R_2$. If $x$ is an externally adjoined identity, $ax=xb$ would force $a=b$. Thus $x$ has genuine coordinates in the McAlister triple. The necessity calculation in that proof gives exactly the inequalities (1) at $m=2$. The restricted implication supplies (2), so $a\,P b$. Reflexive pairs need no condition. Group transport is allowed to change just as in the original criterion.

## What regularity alone already implies

For a regular semigroup with no hypotheses on principal ideals, $P\subseteq R_1\subseteq P^2$. Given $x$ for $R_1$, choose a mutual inverse $x'$, put $e=xx'$ and $f=x'x$. Then $ea=a,\ bf=b$ and
$$
                      a=x(x'a)\ P\ (x'a)x=fb\ P\ bf=b.
$$
Consequently $R_1^*=P^*$ in the sense of transitive closure, even though $R_1$ itself need not be assumed symmetric. For such an $x$ the two simultaneous conditions
$$
                     fz=x'a,\qquad ze=bx'
$$
are equivalent to $xz=a,\ zx=b$. Thus in any regular semigroup, transitivity of $P$ is equivalent to transitivity of $R_1$ together with solvability of those restrictions for some $x$ on every $R_1$ pair. If both families of principal ideals have the interpolation property of the [regular-semigroup criterion](REGULAR.md), transitivity of $R_1$ is equivalent to $R_2\subseteq R_1$, by precisely the first argument above. No assertion of that final equivalence is made under regularity alone.
