# Two separation tests for arbitrary semigroups

Let $S$ be a nonempty semigroup, $M=S^1$. Write $L(a)=\{z\in M:za=0\}$ if there is a zero. Otherwise set $L(a)=\varnothing$. This notation is for a left annihilator. We allow $a=0$ in the test $L(a)=L(au)$.

A primary step interchanges $xy$ and $yx$ for $x,y\in M$. Its transitive closure is $\sim_p^*$. The relation $a\sim_c b$ asks for $u,v\in M$ with
$$
 au=ub,\qquad bv=va,\qquad L(a)=L(au),\qquad L(b)=L(bv).             \tag{1}
$$
For nonzero elements these are precisely the admissibility tests of [Araújo et al., §1](https://arxiv.org/pdf/1503.00915v2#page=3). Allowing all witnesses on the zero side does not alter the relation. If $a=0$ then $bv=va=0$ and $L(b)=L(bv)$ force $b=0$, and for the pair of zeros the identity works. Without zero these are the two Otto intertwinings. The relation is an equivalence. For instance admissible witnesses compose because $zau=zub$ is a left multiple of $b$.

We give multiplication tests for both identity intersections in [Problem 6.17](https://arxiv.org/pdf/1503.00915v2#page=33). The first test uses the commutator **subspace**, the second uses subgroup powers. For epigroups there is a further [reduction to individual corners](CORNERS.md).

## The sets used in the tests

Choose $u,v\in M$ and $s,t\in S$ subject to
$$
                         sv=ut,\qquad tu=vs.                       \tag{2}
$$
Define $B=B(u,v,s,t)$ to be the union of the following two solution sets.
$$
\begin{aligned}
 B_1&=\{x\in S:xu=s,\ vx=t,\ L(x)=L(sv)\},\\
 B_2&=\{y\in S:yv=t,\ uy=s,\ L(y)=L(tu)\}.
\end{aligned}                                                     \tag{3}
$$
The two parts may be empty or overlap. We call (2) **commuting** when all four products displayed there have a common value. In that case $(s,v)$ and $(u,t)$ are commuting factorizations of the same element.

**Lemma.** Every pair in a set $B$ is c-conjugate. Every c-conjugate pair occurs with one member in each part of some $B$.

Indeed (2) gives $xuv=uvx=sv$ for $x\in B_1$. Thus two members of $B_1$ satisfy (1) using $uv$ in both directions. Use $vu$ for $B_2$. Across the two parts use $u,v$ themselves. Indeed $L(x)\subseteq L(xu)\subseteq L(xuv)=L(x)$, and the analogous inclusions hold for $y$ and $v$. In the other direction start from (1) and set $s=au=ub,\ t=bv=va$. Then (2) holds. For any $z$, if $za\ne0$ then $zau=zub\ne0$, and applying the second admissibility test gives $zauv\ne0$. This proves $L(a)=L(auv)$ in the case with zero. Exchanging the sides proves the other equality. Thus $a\in B_1$ and $b\in B_2$.

## Primary closure on all of S

Take the ordinary rational semigroup algebra $A=\mathbb Q[S]$, **retaining** the basis vector $[0]$ if $S$ has a zero. Let $K$ be the vector subspace spanned by $PQ-QP$ for $P,Q\in A$. For $D\subseteq S$ write $\langle D\rangle$ for the span of its basis vectors.

**Theorem.** The intersection $\sim_c\cap\sim_p^*$ is equality if and only if the following two conditions hold.

1. Whenever (2) holds with
   $$
           L(sv)=L(svu),\qquad L(tu)=L(tuv),                       \tag{4}
   $$
   we have $sv=vs$.
2. For every **commuting** choice in (2), $K\cap\langle B\rangle=0$.

This separates a local obstruction of length one from a linear test on fibres of commuting factorizations. The first is just a four-factor condition and uses no chain search. The second subspace can be formed once from the multiplication table. For a finite table, equivalently delete all rows indexed by $B$ in the matrix with columns $[xy]-[yx]$ for $x,y\in S$. The rank must stay unchanged for each of the indicated sets.

To prove this, the quotient $A/K$ has a basis indexed by the primary components. Indeed the map sending every basis vector to the symbol of its component kills $K$ by bilinearity. Differences along a path telescope, and any finitely supported vector summing to zero on each component is a sum of such differences. A step using a newly adjoined identity changes nothing. This trace-space description applies without finiteness. See [Mesyan and Vaš, Definition 8, Lemma 10 and Theorem 11](https://arxiv.org/pdf/1502.03766#page=4) for the contracted semigroup ring. Adjoining a fresh external zero before contracting gives the ordinary algebra here, including when $S$ already has a zero. In particular $K\cap\langle D\rangle=0$ means that distinct members of $D$ have distinct images in this quotient.

Suppose first the intersection is equality. In (2) the elements $w=sv=ut$ and $w'=tu=vs$ are one primary step apart. Further $wu=uw'$ and $w'v=vw$, so (4) makes them c-conjugate. They agree, proving condition 1. The lemma and the description of $A/K$ give condition 2.

Conversely let $a\sim_c b$ with witnesses as in (1), and form (2) as in the lemma. Put $p=uv$ and $q=vu$. We have $ap=pa=sv$ and $bq=qb=tu$. Since $L(a)=L(ap)$, applying the test to $zp$ gives $L(ap)=L(ap^2)$. The inclusions $L(ap)\subseteq L(apu)\subseteq L(ap^2)$ now give $L(ap)=L(apu)$. The same reasoning gives $L(bq)=L(bqv)$. Thus (4) holds, and condition 1 forces the commuting case. Now both elements belong to $B$. If they are also primary-connected, their difference belongs to $K$. Condition 2 forces $a=b$.

## Trace on its full domain

Let $E=\operatorname{Epi}(S)$ be the set of elements with a positive power in a subgroup. Write $a^\omega$ for the identity of that subgroup and $a''=aa^\omega$ for the group part. Trace conjugacy $\sim_{tr}$ has domain $E$. In particular, if one requires equality with the diagonal of **all** of $S$, one must additionally require $E=S$.

**Theorem.** On $E$, the intersection $\sim_c\cap\sim_{tr}$ is equality if and only if

* whenever $u,v\in M$ satisfy $uvu=u$ and $vuv=v$, we have $uv=vu$,
* all maximal subgroups of $S$ are abelian,
* for every (2), the function $a\mapsto a''$ is injective on $B\cap E$.

Here the last test uses both commuting and noncommuting data. In particular no assumption on powers of the witnesses outside $E$ is needed.

For necessity the two idempotents $uv,vu$ in the first condition are one primary step apart and are c-conjugate by $u,v$, since multiplying back fixes each idempotent. They belong to $S$ unless both factors are a newly adjoined identity, when the conclusion is automatic. Likewise conjugate elements of any subgroup are a primary pair and are c-conjugate using the conjugating group element and its inverse. All these pairs are trace-conjugate by [Theorem 4.8](https://arxiv.org/pdf/1503.00915v2#page=16). The first two conditions follow. Equal group parts imply trace conjugacy by [Theorem 4.5](https://arxiv.org/pdf/1503.00915v2#page=14), so the lemma forces the third condition.

For sufficiency take trace-conjugate $a,b$. Use Theorem 4.5(4) to start with $aG=Gb$, $bH=Ha$, $GH=a^\omega$, $HG=b^\omega$. Replace $G,H$ by $g=GHG$, $h=HGH$. Then $gh=GH$ and $hg=HG$, and the intertwinings persist because the idempotents commute with their respective elements. Also $ghg=g$ and $hgh=h$. By the first condition $p=gh=hg=a^\omega=b^\omega$. Thus $g,h$ are inverse units of $pMp$. Now $a''g=gb''$ there and all three elements are units. By abelianness $a''=b''$. If also $a\sim_c b$, use the lemma and the third condition.

The first condition expresses that no two distinct idempotents are $\mathcal D$-related. Compare [Araújo et al., Proposition 2.13](https://arxiv.org/pdf/2301.04252v3#page=9) on the necessary obstruction from natural conjugacy. The tests above include the nongroup elements lying over each group part.
