# One intertwiner detects the whole primary component

Work in any inverse semigroup $S$, and use the inverse monoid $M=S^1$, adjoining a unit only if needed. Set
$$
                       r(x)=xx^{-1},\qquad d(x)=x^{-1}x .
$$
We use the order $e\le f$ on idempotents given by $ef=e$. Idempotents commute, inversion reverses products, and conjugation $e\mapsto x e x^{-1}$ gives an order isomorphism from the idempotents below $d(x)$ to those below $r(x)$, with inverse conjugation by $x^{-1}$. These identities also hold for the adjoined unit.

A primary step switches $uv$ and $vu$ for $u,v\in M$, keeping both vertices in $S$. Write $P$ for **one step** and $P^*$ for its transitive closure. The lag equations for shift equivalence are
$$
           ax=xb,\qquad by=ya,\qquad xy=a^m,\qquad yx=b^m .             \tag{1}
$$
Here $m\ge1$ and $x,y\in M$. Allowing the adjoined unit in (1) has no effect on existence. Given (1), replace $x,y$ by $ax,by$ to obtain witnesses in $S$ at lag $m+2$.

**Theorem.** The following are equivalent for $a,b\in S$.

1. $a\,P^* b$.
2. There is a solution to (1).
3. There exist a single $x\in M$ and $m\ge1$ with
   $$
                 ax=xb,\qquad r(a^m)\le r(x),\qquad d(b^m)\le d(x).
                                                                    \tag{2}
   $$

In (3) only the supports of powers are tested. A certificate (2) gives a path with at most $4m-2$ primary steps. There is no finiteness, subgroup-power or chain hypothesis.

## Proof

A step $a=xy$, $b=yx$ supplies (1) for $m=1$. The lag equations compose by concatenating the forward witnesses in path order and the reverse witnesses in reverse order. Indeed if $bu=uc$, $cv=vb$, $uv=b^k$, $vu=c^k$, then $(xu)(vy)=xb^k y=a^{m+k}$ and $(vy)(xu)=vb^m u=c^{m+k}$, with the two intertwinings immediate. And (1) implies (2), since the range of a product lies below that of its first factor and its domain below that of its last.

For the converse we need a trimming observation. For any idempotent $e$,
$$
                   ae\ P\ ea=a(a^{-1}ea).
$$
The equality uses commutation of $e$ with $aa^{-1}$. Iterating takes $ae$ in $m$ steps to $a((a^m)^{-1}e a^m)$. If $e\ge r(a^m)$, the latter is $a d(a^m)$, exactly the same endpoint obtained from $e=1$. The first step for $1$ is stationary. Hence from $a$ we reach $ea$ in at most $2m-2$ steps and $ae$ in at most $2m-1$. Reversing multiplication, if $f\ge d(b^m)$, we reach $bf$ from $b$ in at most $2m-2$ steps and $fb$ in at most $2m-1$.

Use $e=r(x)$ and $f=d(x)$ for a witness of (2). Between $ea$ and $fb$ we have the single swap
$$
                x(x^{-1}a)=ea,\qquad (x^{-1}a)x=x^{-1}xb=fb .
$$
This gives the bound $(2m-2)+1+(2m-1)=4m-2$ and proves the theorem.

## A classification by the order and restriction maps

For a positive integer $m$ let $H_m(a,b)$ be the set of $x$ satisfying (2). The sets increase with $m$. For an idempotent pair $f,e\in M$ take the fixed subset
$$
                 K_{f,e}=\{(fz,ze):z\in M\}\subseteq fM\times Me .
$$
This records which two one-sided restrictions can be prescribed together. The following two independent requirements classify the inverse semigroups with transitive primary conjugacy.

* **Power test.** If some $H_m(a,b)$ is nonempty then $H_1(a,b)$ is nonempty.
* **Restriction test.** Whenever $H_1(a,b)$ is nonempty, for at least one $x\in H_1(a,b)$ we have
  $$
              (x^{-1}a,bx^{-1})\in K_{d(x),r(x)}.                    \tag{3}
  $$

Both tests quantify over $a,b\in S$. They use one intertwining equation, the order on idempotents, and images of restriction maps. No transitive closure or comparison of two consecutive primary moves occurs in either test.

Indeed a primary step $a=xz,\ b=zx$ gives $x\in H_1(a,b)$ satisfying (3). Conversely with $f=d(x), e=r(x)$ and $fz=x^{-1}a,\ ze=bx^{-1}$ we recover $xz=xfz=ea=a$ and $zx=zex=bf=b$. Therefore the two tests together are sufficient by the theorem and both are necessary. In the power test one may have to replace the original intertwiner, and in the restriction test it is enough to find one completable choice.

## When the restriction test is automatic

Suppose $M$ admits joins of compatible pairs and multiplication distributes over them on both sides. Here $u,v$ are compatible if $u^{-1}v$ and $uv^{-1}$ are idempotents. For $x\in H_1(a,b)$ let $e=r(x), f=d(x), u=x^{-1}a,v=bx^{-1}$. Then
$$
                 fu=u,\qquad ve=v,\qquad ue=fv
$$
by intertwining. Thus $u^{-1}v=u^{-1}u e$ and $uv^{-1}=fvv^{-1}$ are idempotents. For $z=u\vee v$, distributivity gives $fz=u$ and $ze=v$, since $ue\le u$ and $fv\le v$ in the natural order. Hence every such $x$ works. This applies in particular to all partial bijections of a set, with joins given by unions.

## Independence

For the full symmetric inverse monoid on three points take $a$ to be a chain of two arrows and $b$ the empty map. Then $a^3=b=0$ and $x=0$ works at $m=3$. But $ax=0$ and $r(a)\le r(x)$ would give $a^2=ax x^{-1}a=0$. The restriction test holds and the power test fails.

Conversely let $S$ consist of $0$ and the four matrix units $e_{ij}$ on two indices, with the usual rule $e_{ij}e_{kl}=\delta_{jk} e_{il}$. Swaps connect the two diagonal units to each other and each off-diagonal unit to zero. These are the two components, since nonzero products in both orders must be diagonal when neither factor is an adjoined identity. For two off-diagonal units $a=e_{ij}$ and $b=e_{kl}$ use $x=e_{il}$, so $ax=xb=0$, $r(x)=r(a)$ and $d(x)=d(b)$. Every remaining pair in a component is already a primary step. By the theorem the power test holds. But there is no primary step between distinct off-diagonal units, so the restriction test fails.
