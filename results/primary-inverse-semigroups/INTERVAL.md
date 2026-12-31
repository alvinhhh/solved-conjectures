# Comparable idempotents and the first interval

Use the conventions of [the intertwiner criterion](PROOF.md). We call $a$ a contraction if $r(a)\le d(a)$. For a contraction $d(a^j)=d(a)$ for all $j\ge1$, because $d(a)$ acts as the identity on both sides of $a$. Its range idempotents $r(a^j)$ descend. Write $E$ for the semilattice of idempotents of $S$.

## A description inside any inverse semigroup

**Lemma.** Let $a,b$ be contractions.

* $a\,P^* b$ exactly when there exist $z\in S$ and $k\ge1$ with
  $$
       d(z)=d(b),\qquad r(a^k)\le r(z)\le d(a),\qquad az=zb.       \tag{1}
  $$
* $a\,P b$ exactly when (1) holds with $k=1$.

In fact for primary closure start with $x,m$ from (2) of the intertwiner criterion. Put $z=x d(b)$. Then $d(z)=d(b)$, $az=zb=xb$, and $d(az)=d(z)$ since $d(x)\ge d(b)\ge r(b)$. This implies $r(z)\le d(a)$. The range of $z$ contains that of $xb=ax$, hence contains $r(a^{m+1})$ since $r(a^m)\le r(x)$. Conversely (1) immediately gives the single intertwiner condition.

For a primary step $a=uv,b=vu$, take $x=u$ above. Now $z=u d(b)$ still has $r(z)\ge r(a)$, since
$$
        r(z)=u d(b)u^{-1}=r(u)d(v),\qquad
        r(a)\le r(u),\quad r(a)\le d(a)\le d(v).
$$
Conversely if $k=1$ then $z(z^{-1}a)=a$ and $(z^{-1}a)z=d(b)b=b$, proving the assertion.

Thus (1) says that $b$ can be carried onto the restriction of $a$ to an invariant idempotent $e=r(z)$, namely
$$
                    z b z^{-1}=a e,\qquad r(ae)\le e .
$$
Conversely these equations together with $d(z)=d(b)$ and $r(z)=e$ give $az=zb$.

## The interval test

Suppose $d(s)$ and $r(s)$ are comparable for every $s\in S$. This only asks for comparability within each $\mathcal D$-class of idempotents, since two idempotents are $\mathcal D$-related exactly when they are the domain and range of a common element.

**Theorem.** Primary conjugacy is transitive on $S$ if and only if it has the following property stated entirely in terms of its restrictions and arrows.

For every contraction $a$ and idempotent $e$ satisfying
$$
              r(a^k)\le e\le d(a)\ \text{ for some } k\ge1,\qquad
              a e a^{-1}\le e,
$$
there exist $z\in S$ and $f\in E$ such that
$$
         d(z)=e,\quad r(z)=f,\quad r(a)\le f\le d(a),\qquad
                         z (a e) z^{-1}=a f .                       \tag{2}
$$
In other words every such restriction can be moved into the first interval by an isomorphism of its support.

**Proof.** Necessity follows from the lemma for $a$ and the contraction $ae$, since $d(ae)=e$ and the idempotent $e$ itself witnesses (1).

To prove sufficiency we first check that a primary step starting at a contraction ends at a contraction. Write $a=uv,\ b=vu$. For $j\ge1$,
$$
       d(b^{j+1})=d(v a^j u)=u^{-1}(a^j)^{-1}d(v)a^j u
                           =u^{-1}d(a)u ,
$$
since $r(a^j)\le d(a)\le d(v)$. In particular $d(b^2)=d(b^3)$. If $d(b)<r(b)$, conjugating the strict inequality twice successively by $b^{-1}$ gives $d(b^3)<d(b^2)$, a contradiction. Comparability leaves $r(b)\le d(b)$.

Now take any primary-connected pair. Inverting both endpoints if necessary, we may assume the first is a contraction since inversion preserves a swap. By the previous paragraph both are contractions. Carry $b$ onto $ae$ using (1). Then apply (2). The composite arrow has domain $d(b)$ and range $f$, and carries $b$ onto $af$. As $r(af)\le r(a)\le f$, this gives (1) with $k=1$. Thus the pair is a primary step.

## A positive class

Suppose in addition that for each contraction $a$ and $k\ge1$, every idempotent in $[r(a^k),d(a)]$ is comparable to $r(a)$. Then **primary conjugacy is transitive**.

In fact if $e\ge r(a)$, take $z=f=e$ in (2). Otherwise $e<r(a)$. Put $f=a^{-1}e a$ and $z=a^{-1}e$. Then $d(z)=e,\ r(z)=f$ and
$$
              az=e=zae,\qquad z(ae)z^{-1}=af .
$$

Here $eae=ae$ was used. If $e\ge r(a^k)$ with $k>1$, then
$$
               f\ge a^{-1}r(a^k)a=r(a^{k-1}).
$$
Also $f\le d(a)$ and $af=ea$, so $r(af)=e\le f$, the last inequality following from $aea^{-1}\le e$ by conjugation. This replaces the restriction by an isomorphic one and decreases $k$ by one. Repetition and composition of the arrows prove (2).

In particular **every inverse semigroup with linearly ordered idempotents has transitive primary conjugacy**, with no assumption of an identity or a particular chain type. This contains the regular $\omega$-semigroups of [Liu and Wang, Theorem 3.1](https://doi.org/10.1515/math-2022-0523), since regularity with commuting idempotents gives an inverse semigroup. Idempotents in a linearly ordered semilattice need not satisfy any descending chain condition here.

## Why comparability within each class does not suffice

On two disjoint copies of $\mathbb N_0=\{0,1,2,\ldots\}$ use the partial bijections that translate both rays by the same integer $t$, with respective domains starting at $i,j\ge\max(0,-t)$. This is an inverse monoid. Composition adds translations and intersects the required tails, and inversion negates the translation with thresholds $i+t,j+t$. The domain and range of each element are comparable. It is E-unitary because restricting to an idempotent on tails forces $t=0$.

Let $a$ translate by $1$ on the whole set and $e$ be the identity on tails starting at $(2,0)$. Then $r(a^2)\le e$ and $aea^{-1}\le e$. Every arrow starting at $e$ has range thresholds $(2+t,t)$ for some integer $t\ge0$. None lies in $[r(a),d(a)]$, which requires both thresholds in $\{0,1\}$. Thus (2) fails even in an E-unitary example with domain and range always comparable. In right-to-left composition the path is explicit. If $h$ is the identity on tails starting at $(1,0)$ then
$$
                      a=ha\ P\ ah=ea\ P\ ae .
$$
